.. _security:

Security Features
=================

Ibex implements a set of extra features (when the SecureIbex parameter is set) to support security-critical applications.
All features are runtime configurable via bits in the **cpuctrl** custom CSR.

Outputs
-------

Ibex has three alert outputs for signalling security issues.
The internal major alert (**alert_major_internal_o**) indicates a critical security issue from which the core cannot recover which was detected internally in `ibex_top`.
The bus major alert (**alert_major_bus_o**) indicates a critical security issue from which the core cannot recover which was detected on incoming bus data.
The minor alert (**alert_minor_o**) indicates potential security issues which can be monitored over time by a system.

Data Independent Timing
-----------------------

When enabled (via the **data_ind_timing** control bit in the **cpuctrl** register), execution times and power consumption of all instructions shall be independent of input data.
This makes it more difficult for an external observer to infer secret data by observing power lines or exploiting timing side-channels.

In Ibex, most instructions already execute independent of their input operands.
When data-independent timing is enabled:

* Branches execute identically regardless of their taken/not-taken status
* Early completion of multiplication by zero/one is removed
* Early completion of divide by zero is removed

Note that data memory operations to unaligned addresses might result in multiple bus accesses being made.
This in turn could expose information about the address as a timing side-channel.
It is therefore recommended to stick to aligned memory accesses when using this feature for critical code regions.

When Ibex is configured to use an instruction cache, stalls on instruction fetch can see variable latency (depending on whether or not they hit in the cache).
Software that has need of data independent timing may wish to disable the instruction cache to avoid this or to carefully analyse execution to determine if variable latency introduced by the cache causes unacceptable leakage.
The instruction cache is controlled by the **icache_enable** bit in the **cpuctrl** register.
Precise details of fetch timing will depend upon the memory system Ibex is connected to.

If data independent timing is needed for branches, turn off the branch prediction feature as it is :ref:`experimental<branch-prediction>`.

.. _dummy-instruction-insertion:

Dummy Instruction Insertion
---------------------------

When enabled (via the **dummy_instr_en** control bit in the **cpuctrl** register), dummy instructions will be inserted at random intervals into the execution pipeline.
The dummy instructions have no functional impact on processor state, but add some difficult-to-predict timing and power disruption to executed code.
This disruption makes it more difficult for an attacker to infer what is being executed, and also makes it more difficult to execute precisely timed fault injection attacks.

Dummy instructions do not count as a single step and do not increment ``minstret`` or ``mhpmcounter10`` (compressed instructions retired).
They do take cycles, so they can show in ``mcycle`` and, where implemented and enabled, in the multiply and divide wait counters ``mhpmcounter11`` and ``mhpmcounter12``.
No dummy instruction is inserted directly before a Zcmp instruction or between its micro-ops.
Zcmp instructions do not count towards the intervals below, so a run of them lengthens the gap between dummy instructions.

The frequency of injected instructions can be tuned via the **dummy_instr_mask** bits in the **cpuctrl** register.

+----------------------+----------------------------------------------------------+
| **dummy_instr_mask** | Interval                                                 |
+----------------------+----------------------------------------------------------+
| 000                  | Dummy instruction every 0 - 4 real instructions          |
+----------------------+----------------------------------------------------------+
| 001                  | Dummy instruction every 0 - 8 real instructions          |
+----------------------+----------------------------------------------------------+
| 011                  | Dummy instruction every 0 - 16 real instructions         |
+----------------------+----------------------------------------------------------+
| 111                  | Dummy instruction every 0 - 32 real instructions         |
+----------------------+----------------------------------------------------------+

Other values of **dummy_instr_mask** are legal, but will have a less predictable impact.

The interval between instruction insertion is randomized in the core using an LFSR.
The initial seed and output permutation for this LFSR can be set using parameters from the top-level of Ibex.
Software can periodically re-seed this LFSR with true random numbers (if available) via the **secureseed** CSR.
This will make the insertion interval of dummy instructions much harder for an attacker to predict.

Note that the dummy instruction feature inserts multiply and divide instructions.
The core must be configured with a multiplier (`RV32M != ibex_pkg::RV32MNone`) or errors will occur using this feature.

.. _lockstep:

Dual core lockstep
------------------

This configuration option instantiates a second copy of the core logic, referred to as the shadow core.
With ``BaseIsa == BaseIsaRV32IorCHERIoT``, the core and its :ref:`TRVK filter<cheriot-trvk>` form one unit: the shadow core has its own TRVK, and the inputs and outputs below are the ones of this unit.
The shadow core executes using a delayed version of all inputs supplied to the main core.
The exception is the CHERIoT enable: with ``BaseIsa == BaseIsaRV32IorCHERIoT`` the shadow core has its own input ``cheriot_enable_shadow_i``, which the integrator drives one cycle after ``cheriot_enable_i`` and Ibex delays by ``LockstepOffset - 1`` more cycles.
The one-cycle offset counts cycles of the ungated clock, so the integrator must switch the mode while the core runs: a change while the core sleeps with its clock gated reaches the shadow core one core clock cycle early.
Once ``cheriot_enable_cmp_i``, delayed by ``LockstepOffset - 1`` cycles like the shadow enable, is not ``IbexMuBiOff``, ``cheriot_enable_i`` is compared against the delayed ``cheriot_enable_shadow_i``; a mismatch, or an enable that is not a valid ``ibex_mubi_t`` value, triggers an internal major alert.
The integrator turns the comparison on only after the last change of either enable, once both hold the same valid value.
All outputs of the shadow core are compared against a delayed version of the outputs of the main core.
Any mismatch between the two sets of outputs will trigger an internal major alert.
The alerts of the shadow core, including the revocation bitmap errors of its TRVK, are not compared but signalled like the ones of the main core.
The request tag of the data interface is compared encoded: each core encodes its own request tag and decodes its own copy of the response tag.
The shadow bus signals (``data_*_shadow_o``, ``instr_*_shadow_o`` and ``trvk_revbm_*_shadow_o``) are exposed at the ``ibex_top`` level so that users can conduct additional security checks on integration-specific bus protocol conversion modules (see :ref:`core-integration` for the full signal list).

Note that the register file and icache RAMs are not duplicated since these units are covered by other countermeasures.

.. _bus-integrity:

Bus integrity checking
----------------------

Extra signals are available alongside the instruction and data side memory channels to support bus integrity checking.
When the MemECC parameter is set, incoming data will be checked against the supplied checkbits.
An :ref:`internal interrupt<internal-interrupts>` will be generated and a bus major alert signalled if there is a mismatch.
Where load data has bad checkbits the write to the load's destination register will be suppressed.
The internal interrupt is an NMI, so it is only taken once ``mnstatus``.NMIE is set (see :ref:`resumable-nmi`).
Until then only the alert and the suppressed register write show the error, so boot code should set NMIE as soon as ``mtvec`` is valid.
Write data can be checked against the supplied checkbits at its destination to confirm integrity.

Register file ECC
-----------------

When Ibex is configured with the SecureIbex parameter, the data stored in the register file is not duplicated in the dual core lockstep to save area.
Instead, two instances of the register file are used.
The first instance is driven by the main core and holds the data itself.
The second instance is driven by the shadow core and holds the corresponding ECC.
ECC checking is conducted inside the shadow core.
This can be useful to detect fault injection attacks since the register file covers a reasonably large area.
In addition, the register file read addresses and write port (write address, write enable, and write data) of the main core are compared against the ones of the shadow core in the dual core lockstep.

A fault which affects only one of the two register file instances is not visible for the lockstep comparison.
In this case, data and check bits of different registers are combined and the ECC check in the shadow core detects the fault.
Faults which change up to three bits are always detected.
For larger changes, the fault is only detected if the faulty and the correct value have different check bits.
This is not the case for 1 out of 128 possible differences, including the bitwise inverse of a value.
No attempt is made to correct detected errors, but an internal major alert is signaled for the system to take action.

ICache ECC
----------

When Ibex is configured with the SecureIbex parameter, the data and tag banks are not duplicated in the dual core lockstep to save area.
Instead, ECC protection is added to the ICache.
When an ECC error is detected a minor alert is signaled.
See :ref:`icache-ecc` for more information.

.. _icache-tweak-infection:

ICache Tweak Infection
----------------------

In addition to the ICache ECC, SecureIbex also uses a tweak infection based countermeasure.
After computing the ECC and before writing to the data or tag banks, the ICache XORs a tweak to the data.
When reading back from those banks, the tweak is un-XORed before checking the ECC.
The tweak for the data bank consists of the data address without the `IC_LINE_W` LSBs.
For the tag tweak, the tag index is used.
This technique establishes a link in the bank memories between data and address.

Hardened PC
-----------

This adds a check that the PC driven from the IF stage has not been modified.
A check is asserted that the current IF stage PC equals the previous PC plus the correct increment.
The check is disabled after branches and after reset.
If a mismatch is detected, an internal major alert is signaled.

Clock gate check
----------------

When Ibex is configured with the SecureIbex parameter, the core clock gate is checked.
A fault on the clock enable logic or on the clock gate could stop the core clock while the core should be running.
As both cores of the dual core lockstep and the lockstep comparison are clocked by the gated clock, the lockstep cannot detect this.
To mitigate this threat, the clock enable is recomputed from an independent copy of the core busy register and the gated clock is observed using a toggle flop that is sampled in the ungated clock domain.
If the gated clock did not toggle although it was enabled, an internal major alert is signaled.

Shadow CSRs
-----------

Certain critical CSRs (`mstatus`, `mnstatus`, `mtvec`, `cpuctrl`, `pmpcfg` and `pmpaddr`) have extra glitch detection enabled.
This creates a second copy of the register which stores a complemented version of the main CSR data.
A constant check is made that the two copies are consistent, and an internal major alert is signalled if not.
Note that this feature is not currently used when the SecureIbex parameter is set due to overlap with dual core lockstep.
