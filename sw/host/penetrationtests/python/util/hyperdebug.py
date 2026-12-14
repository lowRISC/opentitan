# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

import time
from subprocess import DEVNULL, Popen, run, PIPE, CalledProcessError, TimeoutExpired
import tempfile
import signal
import serial
import sys
import socket
from serial.tools.list_ports import comports


class HyperDebug:
    """Class for the FPGA or Chip connected via a hyperdebug.
    Initializes OpenTitan with the provided firmware & provides helper functions.
    """

    def __init__(
        self,
        opentitantool,
        fw_bin,
        bitstream,
        force_program_bitstream,
        rom_vmem,
        otp_vmem,
        tool_args,
        openocd,
        openocd_chip_config,
        openocd_design_config,
    ):
        self.opentitantool = opentitantool
        self.fw_bin = fw_bin
        self.bitstream = bitstream
        self.force_program_bitstream = force_program_bitstream
        self.rom_vmem = rom_vmem
        self.otp_vmem = otp_vmem
        self.tool_args = tool_args
        self.openocd = openocd
        self.openocd_chip_config = openocd_chip_config
        self.openocd_design_config = openocd_design_config
        self.openocd_process = None
        self._openocd_stderr_file = None
        self._openocd_stderr_pos = 0

    def initialize_target(self, print_output=True):
        # Programming the bitstream via the opentitantool seems to block
        # communication, programming it twice seems to solve the problem
        self.program_bitstream(
            self.bitstream, force=self.force_program_bitstream, print_output=print_output,
        )
        self.program_bitstream(self.bitstream, print_output=print_output)

        self.program_memories(
            self.rom_vmem,
            self.otp_vmem,
            self.openocd,
            self.openocd_chip_config,
            print_output=print_output,
        )

        self.flash_target(self.fw_bin, print_output=print_output)

        if self.openocd:
            self.start_openocd(print_output=print_output)

    def clear_bitstream(self, delay=2, print_output=True):
        command = (
            [self.opentitantool] +
            self.tool_args +
            ["--exec", "transport init", "--exec", "fpga clear-bitstream", "no-op"]
        )
        try:
            run(command, check=True, capture_output=True, text=True)
            time.sleep(delay)
            print("Info: FPGA cleared.")
        except CalledProcessError as e:
            print(f"Error: Failed to clear the bitstream.\nStderr: {e.stderr}", file=sys.stderr)
            raise

    def program_bitstream(
        self,
        bitstream: str | None = None,
        *,
        program_delay: float = 2.0,
        force: bool = False,
        print_output: bool = True,
    ) -> None:
        if not bitstream:
            return

        openocd_opt = f"--openocd={self.openocd} " if self.openocd else ""
        load_cmd = f"fpga load-bitstream {openocd_opt}{bitstream}"
        if force:
            load_cmd += " --force"
        adapter_cfg_opt = (
            [f"--openocd-adapter-config={self.openocd_chip_config}"]
            if self.openocd and self.openocd_chip_config
            else []
        )
        command = (
            [self.opentitantool]
            + self.tool_args
            + adapter_cfg_opt
            + ["--exec", "transport init", "--exec", load_cmd, "no-op"]
        )
        try:
            result = run(command, check=True, capture_output=True, text=True)
            if "Skip loading bitstream" not in result.stderr:
                time.sleep(program_delay)
            if print_output:
                print(f"Info: FPGA programmed with {bitstream}.")
        except CalledProcessError as e:
            print(f"Error: Failed to program the bitstream.\nStderr: {e.stderr}", file=sys.stderr)
            raise

    def program_memories(
        self,
        rom_vmem: str | None = None,
        otp_vmem: str | None = None,
        openocd_bin: str | None = None,
        openocd_cfg: str | None = None,
        *,
        program_delay: float | None = None,
        print_output: bool = True,
    ) -> None:
        if not rom_vmem and not otp_vmem:
            return
        if not openocd_bin:
            # We can use OpenTitanTool's default JTAG adapter cfg, but we need the
            # patched OpenOCD binary itself to be provided.
            raise RuntimeError("OpenOCD binary not provided for programming ROM/OTP to FPGA.")

        # List of FPGA target memories to clear for each test to make sure state does not persist.
        # Match rules/opentitan/fpga.bzl. Only clear RRDA when rewriting OTP so callers passing
        # rom_vmem alone do not wipe the OTP image previously loaded into RRDA.
        clear_targets = ["AON", "SRAM", "SRM2", "META", "RRIN"]
        if otp_vmem:
            clear_targets.append("RRDA")
        backdoor_writes = " ".join(f"--clear {target}=ALL" for target in clear_targets)
        if rom_vmem:
            backdoor_writes += f" --write ROM={rom_vmem} --check-memory-hash ROM"
        if otp_vmem:
            # There is no standalone "OTP" bkdr_loader target anymore: OTP lives inside the RRAM
            # data array, so it's written via the "RRDA" target.
            backdoor_writes += f" --write RRDA={otp_vmem}"
        openocd_opt = f"--openocd={openocd_bin}"
        adapter_cfg_opt = [f"--openocd-adapter-config={openocd_cfg}"] if openocd_cfg else []

        command = (
            [self.opentitantool]
            + self.tool_args
            + adapter_cfg_opt
            + [
                "--exec", "transport init",
                "--exec", "fpga backdoor enter",
                "--exec", f"fpga backdoor {openocd_opt} batch {backdoor_writes} --start",
                "no-op"
            ]
        )
        try:
            run(command, check=True, capture_output=True)
            if program_delay:
                time.sleep(program_delay)
            if print_output:
                if rom_vmem:
                    print(f"Info: FPGA programmed with ROM={rom_vmem}")
                if otp_vmem:
                    print(f"Info: FPGA programmed with OTP={otp_vmem}")
        except CalledProcessError as e:
            print(f"Error: Failed to program the bitstream.\nStderr: {e.stderr}", file=sys.stderr)
            raise

    def flash_target(self, firmware, boot_delay=2, print_output=True):
        command = (
            [self.opentitantool]
            + self.tool_args
            + ["--exec", "transport init", "--exec", f"bootstrap {firmware}", "no-op"]
        )
        try:
            run(command, check=True, capture_output=True)
            # Wait until chip finishes booting.
            time.sleep(boot_delay)
            if print_output:
                print(f"Info: Chip flashed with {firmware}.")
        except CalledProcessError as e:
            print(f"Error: Failed to flash chip.\nStderr: {e.stderr}", file=sys.stderr)
            raise

    def init_communication(self, port, baudrate):
        """Open the communication interface.

        Configure OpenTitan on CW FPGA or the discrete chip.
        """
        com_interface = None
        if not port:
            port = self.find_target_port()
        com_interface = serial.Serial(port)
        com_interface.baudrate = baudrate
        # Setting a fixed 1s timeout for the UART connection.
        com_interface.timeout = 1
        return com_interface

    def set_tap_straps(self):
        """Sets the tap straps on a RMA ROM."""
        tap_process = (
            [self.opentitantool]
            + self.tool_args
            + [
                "--exec",
                "gpio write TAP_STRAP0 false",
                "--exec",
                "gpio write TAP_STRAP1 true",
                "--exec",
                "gpio apply RMA_BOOTSTRAP",
                "--exec",
                "gpio write RESET true",
                "--exec",
                "no-op --delay 50ms",
                "--exec",
                "gpio remove RESET",
                "no-op",
            ]
        )
        try:
            run(tap_process, check=True, capture_output=True, text=True, timeout=60)
        except CalledProcessError:
            print("Error: Failed to set tap straps.")
            raise

    def start_openocd(self, startup_delay=4, print_output=True):
        self.close_openocd(timeout=startup_delay)
        # We set up OpenOCD with the following default ports
        # 6666 for tcl connections
        # 4444 for telnet connections
        # 3333 for gdb connections
        # You can adapt those ports, e.g., via adding the config: -c "telnet_port 4444"
        OPENOCD_COMMANDS = "adapter speed 500; transport select jtag; reset_config trst_only"

        self.set_tap_straps()

        command = [
            self.openocd,
            "-f",
            self.openocd_chip_config,
            "-c",
            OPENOCD_COMMANDS,
            "-f",
            self.openocd_design_config,
        ]

        if print_output:
            print("Starting OpenOCD", flush=True)

        # Write OpenOCD stderr to a temporary file rather than a PIPE so long-running
        # GDB campaigns cannot deadlock when OpenOCD output exceeds the 64 KiB pipe
        # buffer.
        self._openocd_stderr_file = tempfile.TemporaryFile()
        self._openocd_stderr_pos = 0
        self.openocd_process = Popen(
            command,
            stdin=PIPE,
            stdout=DEVNULL,
            stderr=self._openocd_stderr_file,
        )

        # Wait until openocd is set up (this process will remain in the background)
        time.sleep(startup_delay)
        data_after_wait = self.read_openocd()
        if data_after_wait:
            if print_output:
                print(data_after_wait, flush=True)
            if "Error:" in data_after_wait:
                print("Error detected in starting openocd")

    def close_openocd(self, timeout=10):
        if not self.openocd_process or self.openocd_process.poll() is not None:
            return

        self.openocd_process.send_signal(signal.SIGINT)
        try:
            self.openocd_process.communicate(timeout=timeout)
        except TimeoutExpired:
            self.openocd_process.kill()
            self.openocd_process.communicate()
        finally:
            self.openocd_process = None
            if self._openocd_stderr_file is not None:
                try:
                    self._openocd_stderr_file.close()
                except Exception:
                    pass
                self._openocd_stderr_file = None
                self._openocd_stderr_pos = 0

    def read_openocd(self):
        if self._openocd_stderr_file is not None:
            try:
                self._openocd_stderr_file.seek(self._openocd_stderr_pos)
                raw = self._openocd_stderr_file.read()
                self._openocd_stderr_pos = self._openocd_stderr_file.tell()
                if raw:
                    return raw.decode("utf-8", errors="ignore")
            except Exception:
                pass
        return None

    def send_openocd_command(self, command, timeout=1.0, port=6666):
        HOST = "127.0.0.1"

        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            s.settimeout(timeout)
            s.connect((HOST, port))
        except socket.error as e:
            print(f"Error connecting to OpenOCD on port {port}: {e}", flush=True)
            return f"ERROR: Connection failed: {e}"

        full_command = f"{command}\x1a"
        try:
            s.sendall(full_command.encode("utf-8"))

            response = b""
            while True:
                chunk = s.recv(4096)
                if not chunk:
                    break
                response += chunk
                if b"\x1a" in chunk:
                    break

        except socket.timeout:
            print(f"Warning: Command '{command}' timed out after {timeout}s.", flush=True)
        except socket.error as e:
            print(f"Error sending/receiving data: {e}", flush=True)
            s.close()
            return f"ERROR: Send/Receive failed: {e}"

        s.close()

        decoded_response = response.decode("utf-8", errors="ignore").strip()

        if decoded_response.startswith(command):
            decoded_response = decoded_response[len(command):].strip()

        return decoded_response.strip()

    def find_target_port(self):
        for port in comports():
            if "UART2" in port.description and "HyperDebug" in port.description:
                return port.device
        print("Target not found!")
        return None

    def reset_target(self, com_reset=False, reset_delay=0.005):
        """Resets the target."""
        reset_process = (
            [self.opentitantool]
            + self.tool_args
            + [
                "--exec",
                "transport init",
                "--exec",
                "gpio write RESET false",
                "--exec",
                "gpio write RESET true",
                "no-op",
            ]
        )
        try:
            run(reset_process, check=True, capture_output=True, text=True)
            time.sleep(reset_delay)
        except CalledProcessError:
            print("Error: Failed to reset chip.")
            raise
        if com_reset:
            self.com_interface = self.init_communication(None, 115200)
