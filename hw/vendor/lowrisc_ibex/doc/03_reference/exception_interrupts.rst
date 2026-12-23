.. _exceptions-interrupts:

Exceptions and Interrupts
=========================

Ibex implements trap handling for interrupts and exceptions according to the RISC-V Privileged Specification, version 1.11.
Non-maskable interrupts follow the Smrnmi extension for resumable non-maskable interrupts, version 1.0 (see :ref:`resumable-nmi`).

When entering an interrupt/exception handler, the core sets the ``mepc`` CSR to the current program counter and saves ``mstatus``.MIE to ``mstatus``.MPIE.
All exceptions cause the core to jump to the base address of the vector table in the ``mtvec`` CSR.
Interrupts are handled in vectored mode, i.e., the core jumps to the base address plus four times the interrupt ID.
Upon executing an MRET instruction, the core jumps to the program counter previously saved in the ``mepc`` CSR and restores ``mstatus``.MPIE to ``mstatus``.MIE.
An NMI leaves ``mepc`` and ``mstatus`` unchanged: it saves its state in ``mnepc`` and ``mnstatus`` and returns with MNRET (see :ref:`resumable-nmi`).

The base address of the vector table is initialized to the boot address (must be aligned to 256 bytes, i.e., its least significant byte must be 0x00) when the core is booting.
The base address can be changed after boot-up by writing to the ``mtvec`` CSR.
For more information, see the :ref:`cs-registers` documentation.

The core starts fetching at the address made by concatenating the most significant 3 bytes of the boot address and the reset value (0x80) as the least significant byte.
It is assumed that the boot address is supplied via a register to avoid long paths to the instruction fetch unit.

Privilege Modes
---------------

Ibex supports operation in Machine Mode (M-Mode) and User Mode (U-Mode).
The core resets into M-Mode and will jump to M-Mode on any interrupt or exception.
On execution of an MRET instruction, the core will return to the Privilege Mode stored in ``mstatus``.MPP.

Interrupts
----------

Ibex supports the following interrupts.

+-------------------------+-------+--------------------------------------------------+
| Interrupt Input Signal  | ID    | Description                                      |
+=========================+=======+==================================================+
| ``irq_nm_i``            | 31    | Non-maskable interrupt (NMI)                     |
+-------------------------+-------+--------------------------------------------------+
| ``irq_fast_i[14:0]``    | 30:16 | 15 fast, local interrupts                        |
+-------------------------+-------+--------------------------------------------------+
| ``irq_external_i``      | 11    | Connected to platform-level interrupt controller |
+-------------------------+-------+--------------------------------------------------+
| ``irq_timer_i``         | 7     | Connected to timer module                        |
+-------------------------+-------+--------------------------------------------------+
| ``irq_software_i``      | 3     | Connected to memory-mapped (inter-processor)     |
|                         |       | interrupt register                               |
+-------------------------+-------+--------------------------------------------------+

.. important::
   ``mnstatus``.NMIE resets to 0, which masks **all** interrupts, including the NMI.
   Software must set it once (``csrsi mnstatus, 8``) after it has set up ``mtvec``, otherwise no interrupt is ever taken.
   See :ref:`resumable-nmi`.

All interrupts except for the non-maskable interrupt (NMI) are controlled via the ``mstatus``, ``mie`` and ``mip`` CSRs.
After reset, all interrupts are disabled.
To enable interrupts, ``mnstatus``.NMIE, the global interrupt enable (MIE) bit in the ``mstatus`` CSR and the corresponding individual interrupt enable bit in the ``mie`` CSR need to be set.
For more information, see the :ref:`cs-registers` documentation.

If multiple interrupts are pending, they are handled in the priority order defined by the RISC-V Privileged Specification, version 1.11 (see Machine Interrupt Registers, Section 3.1.9).
The fast interrupts have a platform defined priority.
In Ibex they take priority over all other interrupts and between fast interrupts the highest priority is given to the interrupt with the lowest ID.

The NMI is enabled independent of the values in the ``mstatus`` and ``mie`` CSRs, and it is not visible through the ``mip`` CSR.
It has interrupt ID 31, i.e., it has the highest priority of all interrupts and, outside CHERIoT mode, the core jumps to the trap-handler base address (in ``mtvec``) plus 0x7C to handle the NMI.
It is taken as a resumable NMI, which has its own trap CSRs and return instruction (see :ref:`resumable-nmi`).
When handling the NMI, all interrupts including the NMI are ignored.
Nested NMIs are not supported.

All interrupt lines are level-sensitive.
It is assumed that the interrupt handler signals completion of the handling routine to the interrupt source, e.g., through a memory-mapped register, which then deasserts the corresponding interrupt line.

In Debug Mode and during a single step, all interrupts including the NMI are ignored independent of ``mnstatus``.NMIE, ``mstatus``.MIE and the content of the ``mie`` CSR.

WFI is not affected by ``mnstatus``.NMIE: a pending interrupt or NMI wakes the core while NMIE is 0, but it is only taken once NMIE is set.

.. _internal-interrupts:

Internal Interrupts
-------------------

Some events produce an 'internal interrupt'.
An internal interrupt produces an NMI (using the same vector as the external NMI) with ``mncause`` and ``mnval`` being set to indicate the cause of the internal interrupt.
The external NMI takes priority over all internal interrupts.
Entering the handler for an internal interrupt automatically clears the internal interrupt.
Internal interrupts are considered to be non-recoverable in general.
Specific details of how an internal interrupt relates to the event that triggers it are listed below.
Given these details it may be possible for software to recover from an internal interrupt under specific circumstances.

The possible ``mncause`` values of an NMI are listed below:

+-------------+-------------------------------------------------------------------------------------------------------------+
| ``mncause`` | Description                                                                                                 |
+-------------+-------------------------------------------------------------------------------------------------------------+
| 0xFFFFFFE0  | Data integrity error internal interrupt, raised by a load or store response with bad integrity.             |
|             | Only generated when SecureIbex == 1.                                                                        |
|             | ``mnval`` gives the faulting address (see :ref:`csr-mnval`).                                                |
|             | The two instructions after the faulting access may execute before the interrupt is taken.                   |
|             | In particular a load or store right after the faulting access may execute before the interrupt is taken.    |
|             | The interrupt stays pending while it is masked (``mnstatus``.NMIE is 0, Debug Mode or a single step).       |
|             | Further integrity errors are ignored while one is pending, so ``mnval`` gives the first address.            |
+-------------+-------------------------------------------------------------------------------------------------------------+
| 0x8000001F  | External NMI.                                                                                               |
|             | ``mnval`` is 0.                                                                                             |
+-------------+-------------------------------------------------------------------------------------------------------------+

.. _resumable-nmi:

Resumable Non-Maskable Interrupts
---------------------------------

Ibex implements NMIs according to the Smrnmi extension, version 1.0.
An NMI has its own trap CSRs (``mnscratch``, ``mnepc``, ``mncause`` and ``mnstatus``, see :ref:`cs-registers`) and returns with MNRET, so it does not destroy the state of a trap handler it interrupts.
Software can set ``mnstatus``.NMIE, but not clear it.

Smrnmi leaves the following to the implementation:

NMI handler address
  Trap-handler base address (in ``mtvec``) plus 0x7C, outside CHERIoT mode.

Exceptions while NMIE is 0
  A regular trap to the trap-handler base address, which leaves NMIE at 0.
  It overwrites ``mepc``, ``mcause``, ``mtval`` and ``mstatus``, so an NMI handler that resumes the interrupted code must save them before anything that can raise an exception.

``mncause`` and ``mnval``
  ``mncause`` is 0x8000001F for the external NMI and 0xFFFFFFE0 for an internal interrupt.
  The custom read-only CSR ``mnval`` holds the fault address of an internal interrupt and 0 for the external NMI.

Reset values
  All NMI CSRs reset to 0, i.e. NMIE is 0 and MNPP is U-Mode.

The following is specific to Ibex:

Debug
  The standard ``dcsr``.nmip bit also shows the internal interrupts and an NMI that is masked.

Crash dump
  From an NMI until MNRET or the next regular trap, ``crash_dump_o.exception_pc`` and ``crash_dump_o.exception_addr`` carry ``mnepc`` and ``mnval`` instead of ``mepc`` and ``mtval``.

CHERIoT mode
  An NMI enters at ``mtcc``, like any other trap in CHERIoT mode, and MNRET leaves PCC unchanged.
  The capability of the interrupted PCC is not saved, so resuming from an NMI is not supported in CHERIoT mode.

.. _nmi-migration:

Migrating from the previous NMI scheme
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~

Software written for the previous NMI scheme (NMI state in ``mepc`` and ``mcause``, return with MRET) must change:

* Boot code must set ``mnstatus``.NMIE (``csrsi mnstatus, 8``), ideally as soon as ``mtvec`` is valid.
  Until then no interrupt or NMI is taken and ``mstatus``.MPRV is ignored.
* The NMI handler must use ``mnepc``, ``mncause`` and ``mnval`` and return with MNRET.
  An MRET in the NMI handler does not trap but leaves NMIE at 0, so no further interrupt or NMI is taken.


Exceptions
----------

Ibex can trigger an exception due to the following exception causes:

+----------------+---------------------------------------------------------------+
| Exception Code | Description                                                   |
+----------------+---------------------------------------------------------------+
|              1 | Instruction access fault                                      |
+----------------+---------------------------------------------------------------+
|              2 | Illegal instruction                                           |
+----------------+---------------------------------------------------------------+
|              3 | Breakpoint                                                    |
+----------------+---------------------------------------------------------------+
|              5 | Load access fault                                             |
+----------------+---------------------------------------------------------------+
|              7 | Store access fault                                            |
+----------------+---------------------------------------------------------------+
|              8 | Environment call from U-Mode (ECALL)                          |
+----------------+---------------------------------------------------------------+
|             11 | Environment call from M-Mode (ECALL)                          |
+----------------+---------------------------------------------------------------+

The illegal instruction exception, instruction access fault, LSU error exceptions and ECALL instruction exceptions cannot be disabled and are always active.

Note that Ibex cannot generated an 'instruction address misaligned' exception as all configurations implement the 'C' extension.
Under the RISC-V architecture it is simply not possible to branch or otherwise start executing from a PC that isn't 16-bit aligned.
So with 'C' implemented all possible PCs are appropriately aligned.

Nested Interrupt/Exception Handling
-----------------------------------

Ibex does support nested interrupt/exception handling in software.
The hardware automatically disables interrupts upon entering an interrupt/exception handler.
Otherwise, interrupts/exceptions during the critical part of the handler, i.e. before software has saved the ``mepc`` and ``mstatus`` CSRs, would cause those CSRs to be overwritten.
If desired, software can explicitly enable interrupts by setting ``mstatus``.MIE to 1'b1 from within the handler.
However, software should only do this after saving ``mepc`` and ``mstatus``.
There is no limit on the maximum number of nested interrupts.
Note that, after enabling interrupts by setting ``mstatus``.MIE to 1'b1, the current handler will be interrupted also by lower priority interrupts.
To allow higher priority interrupts only, the handler must configure ``mie`` accordingly.

The following pseudo-code snippet visualizes how to perform nested interrupt handling in software.

.. code-block:: c
   :linenos:

   isr_handle_nested_interrupts(id) {
     // Save mpec and mstatus to stack
     mepc_bak = mepc;
     mstatus_bak = mstatus;

     // Save mie to stack (optional)
     mie_bak = mie;

     // Keep lower-priority interrupts disabled (optional)
     mie = ~((1 << (id + 1)) - 1);

     // Re-enable interrupts
     mstatus.MIE = 1;

     // Handle interrupt
     // This code block can be interrupted by other interrupts.
     // ...

     // Restore mstatus (this disables interrupts) and mepc
     mstatus = mstatus_bak;
     mepc = mepc_bak;

     // Restore mie (optional)
     mie = mie_bak;
   }

Nesting of interrupts/exceptions in hardware is not supported.
The only exception is the NMI, which has its own trap CSRs and can therefore interrupt a trap handler (see :ref:`resumable-nmi`).
While handling an NMI, all interrupts are ignored independent of ``mstatus``.MIE.
Nested NMIs are not supported.

.. _double-fault-detect:

Double Fault Detection
----------------------

Ibex has a mechanism to detect when a double fault has occurred.
A double fault is defined as a synchronous exception occurring whilst handling a previous synchronous exception.
The ``cpuctrl`` custom CSR has fields to provide software visibility and access to this mechanism.

When a synchronous exception occurs, Ibex sets ``cpuctrl``.sync_exception_seen.
Ibex clears ``cpuctrl``.sync_exception_seen when ``mret`` is executed.
If a synchronous exception occurs whilst ``cpuctrl``.sync_exception_seen is set, a double fault has been detected.
Taking an NMI and executing ``mnret`` do not change ``cpuctrl``.sync_exception_seen.

When a double fault is detected, the ``double_fault_seen_o`` output is asserted for one cycle and ``cpuctrl``.double_fault_seen is set.
Note that writing the ``cpuctrl``.double_fault_seen field has no effect on the ``double_fault_seen_o`` output.
