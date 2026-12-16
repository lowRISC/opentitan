# ROM\_EXT

The ROM\_EXT is the first (mutable) boot stage in the Secure Boot implementation,
and starts executing after a successful signature verification performed by
the ROM.

The ROM\_EXT is in charge of verifying the first Silicon Owner mutable code
partition, and locking down access to device critical assets before handing
over execution to the next secure boot stage.

## Main Clock

Early in its execution, the ROM\_EXT selects the frequency of the main clock and
locks it until the next reset:

* In **fast** mode, the main clock runs at the full frequency of its source.
* In **slow** mode, the clock manager divides the main clock by 2. The RRAM
  macro no longer divides its controller clock, which therefore keeps its
  frequency.

The mode is fixed when the ROM\_EXT is built. The default is fast mode. The
following flag selects slow mode:

```console
$ ./bazelisk.sh build --//sw/device/silicon_creator/rom_ext:main_clk_mode=slow \
    //sw/device/silicon_creator/rom_ext:rom_ext_dice_x509_slot_a
```

In both modes, the ROM\_EXT also sets matching thresholds for the frequency
measurement of the main clock in `clkmgr.MAIN_MEAS_CTRL_SHADOWED`. It neither
enables nor locks the measurement. The steps follow the
[supported sequence to halve the main clock](../../../../hw/top_earlgrey/ip_autogen/clkmgr/doc/theory_of_operation.md#supported-sequence-to-halve-the-main-clock).

**Effects on owner firmware:**

* Owner firmware decides whether to use the measurement. To use it with the
  thresholds of the ROM\_EXT, it only has to set `clkmgr.MAIN_MEAS_CTRL_EN`. It
  can then lock the measurements of all clocks with `clkmgr.MEASURE_CTRL_REGWEN`.
* Owner firmware cannot change the frequency of the main clock. Only a reset
  returns it to the full frequency.
* In slow mode, all code runs at half the speed. Delays and time-outs that are
  based on `kClockFreqCpuHz` take twice as long.

## Non-Maskable Interrupts (NMI)

The ROM enables the watchdog bark NMI (`WDOG_EN`) in `rv_core_ibex.NMI_ENABLE`
(leaving `ALERT_EN` disabled) and leaves `rv_core_ibex.NMI_ENABLE_REGWEN`
unlocked (see the
[Mask ROM Specification](../rom/doc/rom_overview_specification.md)).

The ROM\_EXT intentionally leaves `rv_core_ibex.NMI_ENABLE` unmodified and
`rv_core_ibex.NMI_ENABLE_REGWEN` **unlocked** when handing off execution to
Silicon Owner firmware:

* `WDOG_EN` and `ALERT_EN` share a single `NMI_ENABLE_REGWEN` lock bit, so
  locking it in ROM\_EXT would prevent owner firmware from selecting its own
  watchdog and alert NMI policy.
* Owner firmware that performs an RV32I+ePMP to CHERIoT transition may need to
  temporarily clear `NMI_ENABLE` during the switch and re-enable NMIs once
  `mtcc` is configured in CHERIoT mode.

**Owner responsibility:** Because `NMI_ENABLE` is writable while
`NMI_ENABLE_REGWEN` is set, enabled NMI sources are not truly non-maskable
until owner firmware configures its desired `NMI_ENABLE` mask (including
`ALERT_EN` if desired) and clears `NMI_ENABLE_REGWEN` to lock it until the next
reset.

## References

* [Manifest Format](doc/manifest.md)
* [ROM\_EXT for Silicon Validation](doc/si_val.md)
