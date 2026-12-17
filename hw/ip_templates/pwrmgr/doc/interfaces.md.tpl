# Hardware Interfaces

${"##"} Clocks and Resets

- `clk_i` and `rst_ni` clock and reset the register interface, the CSRs and the fast FSM.
- `clk_slow_i` and `rst_slow_ni` are the clock from the always-on source and the Aon `por` root, of the slow FSM.
- `rst_main_ni` is the Main `por` root, which resets the capture of `main_pok` on `clk_slow_i`.
- `clk_lc_i` and `rst_lc_ni` clock and reset `FAULT_STATUS`, the latched escalation requests and the alert sender.
- `clk_esc_i` and `rst_esc_ni` clock and reset the escalation receiver.

The crossings between these clocks use the following synchronization primitives:

- `prim_flop_2sync`
- `prim_pulse_sync`
- `prim_mubi4_sync`
- `prim_lc_sync`
- `prim_clock_timeout`, which checks from `clk_i` that the escalation clock runs.

<!-- BEGIN CMDGEN util/regtool.py --interfaces ./hw/top_${topname}/ip_autogen/pwrmgr/data/pwrmgr.hjson -->
<!-- END CMDGEN -->
