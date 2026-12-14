# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# What to do when running into errors:
# - If device is busy or seeing "rejected 'gdb' connection, no more connections allowed",
# cut the USB connection, e.g., sudo fuser /dev/ttyUSB0 and kill the PID
# - If the port is busy check sudo lsof -i :3333 and then kill the PID

from python.runfiles import Runfiles
from sw.host.penetrationtests.python.util import targets
from sw.host.penetrationtests.python.util.gdb_controller import GDBController
from sw.host.penetrationtests.python.util.dis_parser import DisParser
from sw.host.penetrationtests.python.util import utils
from collections import Counter
import argparse
import unittest
import sys
import os
import time
import signal
import serial

ignored_keys_set = set(["status"])
opentitantool_path = ""
log_dir = ""
rom_parser = None
target = None

# We set to only apply instruction skips in the first
# MAX_SKIPS_PER_LOOP iterations of a loop
MAX_SKIPS_PER_LOOP = 2

# Read in the extra arguments from the opentitan_test.
parser = argparse.ArgumentParser()
parser.add_argument("--bitstream", type=str)
parser.add_argument("--rom", type=str)
parser.add_argument("--otp", type=str)
parser.add_argument("--bootstrap", type=str)
parser.add_argument(
    "--force-trace",
    action="store_true",
    help="Force re-running PC tracing even if trace log exists",
)
parser.add_argument("--rom_ext", type=str)
utils.add_test_selection_args(parser)

args, config_args = parser.parse_known_args()

BITSTREAM = args.bitstream
ROM_VMEM = args.rom
OTP_VMEM = args.otp
BOOTSTRAP = args.bootstrap
ROM_EXT = args.rom_ext
ROM = args.rom

original_stdout = sys.stdout


class IterationTimeout:
    def __init__(self, seconds, error_message="Iteration timed out"):
        self.seconds = seconds
        self.error_message = error_message

    def handle_timeout(self, signum, frame):
        raise TimeoutError(self.error_message)

    def __enter__(self):
        signal.signal(signal.SIGALRM, self.handle_timeout)
        signal.alarm(self.seconds)

    def __exit__(self, type, value, traceback):
        signal.alarm(0)


def read_uart_output():
    return target.read_all(max_tries=200, stop_markers=("Running",))


def reset_target_and_gdb(gdb, jump_address, print_output=False):
    # Fast path: if GDB session is alive, reset target to halt state and set PC
    if (
        gdb
        and not getattr(gdb, "needs_restart", False)
        and getattr(gdb, "gdb_process", None)
        and gdb.gdb_process.poll() is None
    ):
        try:
            gdb.cleanup_skip()
            gdb.reset_target(halt=True)
            gdb.send_command(f"set $pc={jump_address}")
            if gdb.get_program_counter() is not None:
                target.flush_uart()
                return gdb
        except Exception as e:
            if "Iteration timed out" in str(e):
                raise

    if gdb:
        try:
            gdb.close_gdb()
        except Exception as e:
            if "Iteration timed out" in str(e):
                raise
    target.reset_target()
    time.sleep(0.05)
    target.start_openocd(startup_delay=1.0, print_output=False)
    gdb = GDBController(gdb_path=GDB_PATH, gdb_port=GDB_PORT, elf_file=rom_elf_path)
    gdb.reset_target(halt=True)
    gdb.send_command(f"set $pc={jump_address}")
    target.flush_uart()
    return gdb


class RomFiSim(unittest.TestCase):
    def test_rom_secure_boot(self):
        print("Starting the rom secure boot test")

        # Directory for the trace log files
        pc_trace_file_1 = os.path.join(log_dir, "rom_secure_boot_pc_trace_1.log")
        pc_trace_file_2 = os.path.join(log_dir, "rom_secure_boot_pc_trace_2.log")
        # Directory for the the log of the campaign
        campaign_file = os.path.join(log_dir, "rom_secure_boot_test_campaign.log")

        successful_faults = 0
        total_attacks = 0

        gdb = None
        started = False
        with open(campaign_file, "w", buffering=1) as campaign:
            print(f"Switching terminal output to {campaign_file}", flush=True)
            sys.stdout = campaign
            try:
                # Program the bitstream, flash the target, and set up OpenOCD
                target.initialize_target()

                # We set the RMA spin cycles to a long timeout to be able to halt before ROM starts.
                # Jump over the spin cycles
                jump_address = rom_parser.get_function_start_address("kRomStartRmaSpinSkip")

                # Connect to GDB
                gdb = GDBController(gdb_path=GDB_PATH, gdb_port=GDB_PORT, elf_file=rom_elf_path)

                # Reset the device and halt it immediately
                gdb.reset_target()
                gdb.send_command(f"set $pc={jump_address}")

                # Tracing in done in two steps to jump over sc_otbn_cmd_run which makes GDB hang

                # Functions where we can get GDB to jump over
                upsert_register_address = rom_parser.get_function_start_address("upsert_register")
                hmac_update_address = rom_parser.get_function_start_address(
                    "hmac_sha256_update"
                )
                skip_addrs = [a for a in [upsert_register_address, hmac_update_address] if a]

                # We start from sigverify_ecdsa_p256_key_id_get since we want to skip the
                # loading of the first app in OTBN for efficiency purposes
                trace_start_address = rom_parser.get_inlined_function_address(
                    "sigverify_ecdsa_p256_key_id_get"
                )

                # We stop tracing when we execute the p256 verify in the otbn
                trace_end_address = (
                    rom_parser.get_function_start_address("sc_otbn_cmd_run")
                    or rom_parser.get_function_start_address("sc_otbn_execute_finish")
                    or rom_parser.get_function_start_address("sc_otbn_cmd_finish")
                )

                print(
                    "Start and stop addresses for the rom for trace 1: ",
                    trace_start_address,
                    trace_end_address,
                    flush=True,
                )
                print("First trace data is logged in ", pc_trace_file_1, flush=True)

                # Start the tracing
                # We set a short timeout to detect whether GDB has connected properly
                # and a long timeout for the entire tracing
                initial_timeout = 20
                total_timeout = 60 * 60 * 5

                gdb.setup_pc_trace(
                    pc_trace_file_1,
                    trace_start_address,
                    trace_end_address,
                    skip_addrs=skip_addrs,
                )
                gdb.send_command("c", check_response=False)
                start_time = time.time()
                initial_timeout_stopped = False
                total_timeout_stopped = False

                # Run the tracing to get the trace log
                while time.time() - start_time < initial_timeout:
                    output = gdb.read_output()
                    if "breakpoint " in output.lower() or "PC trace complete" in output:
                        initial_timeout_stopped = True
                        if "PC trace complete" in output:
                            total_timeout_stopped = True
                        break
                if not initial_timeout_stopped:
                    print(
                        "Initial break point not hit on first attempt, retrying with reset...",
                        flush=True,
                    )
                    print("Target UART:", repr(read_uart_output()), flush=True)
                    gdb = reset_target_and_gdb(gdb, jump_address)
                    gdb.setup_pc_trace(
                        pc_trace_file_1,
                        trace_start_address,
                        trace_end_address,
                        skip_addrs=skip_addrs,
                    )
                    gdb.send_command("c", check_response=False)
                    start_time = time.time()
                    while time.time() - start_time < initial_timeout:
                        output = gdb.read_output()
                        if "breakpoint " in output.lower() or "PC trace complete" in output:
                            initial_timeout_stopped = True
                            if "PC trace complete" in output:
                                total_timeout_stopped = True
                            break
                if not initial_timeout_stopped:
                    print("No initial break point found, can be a misfire, try again", flush=True)
                    print("Target UART:", repr(read_uart_output()), flush=True)
                    if gdb:
                        gdb.interrupt(timeout=1.0)
                        print("GDB PC:", gdb.get_program_counter(), flush=True)
                        print("GDB Backtrace:", gdb.send_command("bt"), flush=True)
                    sys.exit(1)
                while not total_timeout_stopped and time.time() - start_time < total_timeout:
                    output = gdb.read_output()
                    if "PC trace complete" in output:
                        print("\nTrace complete")
                        total_timeout_stopped = True
                        break
                if not total_timeout_stopped:
                    print("Final tracing timeout reached")
                    sys.exit(1)

                # Reset the target, flush the output, and close gdb
                gdb = reset_target_and_gdb(gdb, jump_address)

                # We ready the second part of the trace

                # We start from sc_otbn_dmem_read which reads p256 verify's results from otbn
                trace_start_address = rom_parser.get_function_start_address("sc_otbn_dmem_read")

                # We expect with the test that we end up in shutdown_finalize
                trace_end_address = rom_parser.get_function_start_address("shutdown_finalize")

                print(
                    "Start and stop addresses for the rom for trace 2: ",
                    trace_start_address,
                    trace_end_address,
                    flush=True,
                )
                print("Second trace data is logged in ", pc_trace_file_2, flush=True)

                # Start the tracing
                # We set a short timeout to detect whether GDB has connected properly
                # and a long timeout for the entire tracing
                initial_timeout = 20
                total_timeout = 60 * 60 * 5

                gdb.setup_pc_trace(
                    pc_trace_file_2,
                    trace_start_address,
                    trace_end_address,
                    skip_addrs=skip_addrs,
                )
                gdb.send_command("c", check_response=False)
                start_time = time.time()
                initial_timeout_stopped = False
                total_timeout_stopped = False

                # Run the tracing to get the trace log
                while time.time() - start_time < initial_timeout:
                    output = gdb.read_output()
                    if "breakpoint " in output.lower() or "PC trace complete" in output:
                        initial_timeout_stopped = True
                        if "PC trace complete" in output:
                            total_timeout_stopped = True
                        break
                if not initial_timeout_stopped:
                    print(
                        "Initial break point not hit on first attempt, retrying with reset...",
                        flush=True,
                    )
                    print("Target UART:", repr(read_uart_output()), flush=True)
                    gdb = reset_target_and_gdb(gdb, jump_address)
                    gdb.setup_pc_trace(
                        pc_trace_file_2,
                        trace_start_address,
                        trace_end_address,
                        skip_addrs=skip_addrs,
                    )
                    gdb.send_command("c", check_response=False)
                    start_time = time.time()
                    while time.time() - start_time < initial_timeout:
                        output = gdb.read_output()
                        if "breakpoint " in output.lower() or "PC trace complete" in output:
                            initial_timeout_stopped = True
                            if "PC trace complete" in output:
                                total_timeout_stopped = True
                            break
                if not initial_timeout_stopped:
                    print("No initial break point found, can be a misfire, try again", flush=True)
                    print("Target UART:", repr(read_uart_output()), flush=True)
                    if gdb:
                        gdb.interrupt(timeout=1.0)
                        print("GDB PC:", gdb.get_program_counter(), flush=True)
                        print("GDB Backtrace:", gdb.send_command("bt"), flush=True)
                    sys.exit(1)
                while not total_timeout_stopped and time.time() - start_time < total_timeout:
                    output = gdb.read_output()
                    if "PC trace complete" in output:
                        print("\nTrace complete")
                        total_timeout_stopped = True
                        break
                if not total_timeout_stopped:
                    print("Final tracing timeout reached")
                    sys.exit(1)

                # Parse and truncate the trace log to get all PCs in a list
                pc_list = gdb.parse_pc_trace_file(pc_trace_file_1)
                pc_list.extend(gdb.parse_pc_trace_file(pc_trace_file_2))
                # Get the unique PCs and annotate their occurence count
                pc_count_dict = Counter(pc_list)
                if len(pc_count_dict) <= 0:
                    print("Found no tracing, stopping")
                    sys.exit(1)
                print("Tracing has a total of", len(pc_count_dict), "unique PCs", flush=True)

                # Reset the target, flush the output, and close gdb
                gdb = reset_target_and_gdb(gdb, jump_address)

                started = True
                for pc, count in pc_count_dict.items():
                    for i_count in range(min(MAX_SKIPS_PER_LOOP, count)):
                        print("-" * 80)
                        print("Applying instruction skip in ", pc, "occurence", i_count)
                        print("-" * 80)

                        try:
                            # If we have a timeout, we continue to the next iteration
                            with IterationTimeout(seconds=120):
                                gdb.apply_instruction_skip(
                                    pc, rom_parser.parse_next_instruction(pc), i_count
                                )
                                gdb.send_command("c", check_response=False)

                                gdb_response = gdb.wait_for_skip(timeout=3.0)
                                response = read_uart_output()
                                if "instruction skip applied" not in gdb_response:
                                    gdb_response += gdb.read_output()

                                if "instruction skip applied" in gdb_response:
                                    total_attacks += 1

                                    print("Output:", response, flush=True)

                                    if "Running" in response:
                                        successful_faults += 1
                                        print("-" * 80)
                                        print("Successful FI attack!")
                                        print("Location:", pc, "iteration", i_count)
                                        print(gdb_response)
                                        print("Response:", response)
                                        print("-" * 80)

                                        gdb = reset_target_and_gdb(gdb, jump_address)
                                    else:
                                        gdb = reset_target_and_gdb(gdb, jump_address)
                                else:
                                    print("No break point found, something went wrong", flush=True)
                                    gdb = reset_target_and_gdb(gdb, jump_address)

                        except (TimeoutError, serial.SerialException) as e:
                            print("Timeout error, retrying", flush=True)
                            print(e, flush=True)
                            signal.alarm(0)
                            gdb = reset_target_and_gdb(gdb, jump_address)

            finally:
                print("-" * 80)
                print(f"Total attacks {total_attacks}, successful attacks {successful_faults}")
                # Close the OpenOCD and GDB connection at the end
                if gdb:
                    gdb.close_gdb()
                target.close_openocd()
                sys.stdout = original_stdout
                self.assertEqual(successful_faults, 0)
                self.assertEqual(started, True)


if __name__ == "__main__":
    unittest_argv = utils.get_selected_test_argv(
        RomFiSim,
        requested_name=args.test,
        config_args=config_args,
        list_tests=args.list_tests,
    )

    r = Runfiles.Create()
    # Get the openocd path.
    openocd_path = r.Rlocation("lowrisc_opentitan/third_party/openocd/build_openocd/bin/openocd")
    # Get the openocd config files.
    # The config file for jtag
    CONFIG_FILE_CHIP = r.Rlocation("openocd/tcl/interface/cmsis-dap.cfg")
    # The config for the earlgrey design
    CONFIG_FILE_DESIGN = r.Rlocation("lowrisc_opentitan/util/openocd/target/lowrisc-earlgrey.cfg")
    # Get the opentitantool path.
    opentitantool_path = r.Rlocation("lowrisc_opentitan/sw/host/opentitantool/opentitantool")
    # The path for GDB and the default port (set up by OpenOCD)
    GDB_PATH = r.Rlocation("lowrisc_rv32imcb_toolchain/bin/riscv32-unknown-elf-gdb")
    GDB_PORT = 3333
    # Program the bitstream for FPGAs.
    bitstream_path = utils.resolve_runfile(r, BITSTREAM)
    # Load the ROM/OTP memories for FPGAs.
    rom_path = utils.resolve_runfile(r, ROM_VMEM)
    otp_path = utils.resolve_runfile(r, OTP_VMEM)
    # Get the test result path
    log_dir = os.environ.get("TEST_UNDECLARED_OUTPUTS_DIR") or "/tmp"
    # Get the firmware path.
    firmware_path = r.Rlocation("lowrisc_opentitan/" + BOOTSTRAP)
    # Get the rom path.
    rom_path = r.Rlocation("lowrisc_opentitan/" + ROM)
    # Get the disassembly path.
    rom_dis_path = rom_path.replace(".39.scr.vmem", ".dis").replace(".elf", ".dis")
    # And the path for the elf.
    rom_elf_path = rom_path.replace(".39.scr.vmem", ".elf")

    if "fpga" in BOOTSTRAP:
        target_type = "fpga"
    else:
        target_type = "chip"

    # Corrupt the signature in the ROM_EXT manifest.
    corrupt_firmware_path = os.path.join(log_dir, "corrupt_firmware.img")

    try:
        with open(firmware_path, "rb") as f:
            data = bytearray(f.read())
    except IOError as e:
        print(f"Error: Could not read source firmware: {e}")
        sys.exit(1)

    # Corrupt a byte inside manifest_t.ecdsa_signature (bytes 0..63).
    offset = 3
    data[offset] ^= 0xFF

    try:
        with open(corrupt_firmware_path, "wb") as f:
            f.write(data)
    except IOError as e:
        print(f"Error: Failed to write corrupt firmware: {e}")
        sys.exit(1)

    target_cfg = targets.TargetConfig(
        target_type=target_type,
        interface_type="hyperdebug",
        fw_bin=corrupt_firmware_path,
        opentitantool=opentitantool_path,
        bitstream=bitstream_path,
        rom_vmem=rom_path,
        otp_vmem=otp_path,
        tool_args=config_args,
        openocd=openocd_path,
        openocd_chip_config=CONFIG_FILE_CHIP,
        openocd_design_config=CONFIG_FILE_DESIGN,
    )

    target = targets.Target(target_cfg)
    rom_parser = DisParser(rom_dis_path)

    unittest.main(argv=unittest_argv)
