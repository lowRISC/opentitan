# ROM\_EXT

The ROM\_EXT is the first (mutable) boot stage in the Secure Boot implementation,
and starts executing after a successful signature verification performed by
the ROM.

The ROM\_EXT is in charge of verifying the first Silicon Owner mutable code
partition, and locking down access to device critical assets before handing
over execution to the next secure boot stage.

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
