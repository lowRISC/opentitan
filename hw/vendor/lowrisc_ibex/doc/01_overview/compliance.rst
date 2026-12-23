Standards Compliance
====================

Ibex is a standards-compliant 32 bit RISC-V processor.
It follows these specifications:

* `RISC-V Instruction Set Manual, Volume I: User-Level ISA, document version 20190608-Base-Ratified (June 8, 2019) <https://github.com/riscv/riscv-isa-manual/releases/download/Ratified-IMFDQC-and-Priv-v1.11/riscv-spec-20190608.pdf>`_
* `RISC-V Instruction Set Manual, Volume II: Privileged Architecture, document version 20211203 (December 4, 2021) <https://github.com/riscv/riscv-isa-manual/releases/download/Priv-v1.12/riscv-privileged-20211203.pdf>`_.
  Ibex implements the Machine ISA version 1.12.
* `RISC-V External Debug Support, version 0.13.2 <https://content.riscv.org/wp-content/uploads/2019/03/riscv-debug-release.pdf>`_
* `RISC-V Bit-Manipulation Extension, version 1.0.0 <https://github.com/riscv/riscv-bitmanip/releases/download/1.0.0/bitmanip-1.0.0-38-g865e7a7.pdf>`_ (Zba, Zbb, Zbc, Zbs sub-extensions)
* `RISC-V Scalar Cryptography Extension, version 1.0.1 <https://github.com/riscv/riscv-crypto/releases/download/v1.0.1-scalar/riscv-crypto-spec-scalar-v1.0.1.pdf>`_ (Zbkb, Zbkx sub-extensions only)
* `PMP Enhancements for memory access and execution prevention on Machine mode (Smepmp) version 1.0 <https://github.com/riscv/riscv-tee/blob/191b563b08b31cc2974d604a3b670d8666a2e093/Smepmp/Smepmp.pdf>`_
* Resumable Non-Maskable Interrupts (Smrnmi), version 1.0, as ratified in the `RISC-V Instruction Set Manual, Volume II: Privileged Architecture <https://github.com/riscv/riscv-isa-manual/releases/tag/20250508>`_
* `CHERIoT Architecture specification - Version 1.0 <https://github.com/microsoft/cheriot-sail/releases/>`_

.. important::
   Resumable NMIs replace the custom NMI scheme of earlier Ibex versions, which breaks existing software.
   See :ref:`nmi-migration` for what software must change.

Many features in the RISC-V specification are optional, and Ibex can be parametrized to enable or disable some of them.

Ibex can be parametrized to support either of the following two instruction sets.

* The RV32I Base Integer Instruction Set, version 2.1
* The RV32E Base Integer Instruction Set, version 1.9 (draft from June 8, 2019)

When the ``BaseIsa`` parameter is set to ``BaseIsaRV32IorCHERIoT``, Ibex can additionally operate as a CHERIoT processor.
CHERIoT is a capability-based ISA extension providing hardware-enforced memory safety.
The active mode (RV32I or CHERIoT) is selected at runtime via the ``cheriot_enable_i`` signal.
This switch can be done exactly once. When CHERIoT mode is enabled it cannot be disabled again until reset.
See :ref:`cheriot` for details.

In addition, the following instruction set extensions are available.

.. list-table:: Ibex Instruction Set Extensions
   :header-rows: 1

   * - Extension
     - Version
     - Configurability

   * - **C**: Standard Extension for Compressed Instructions
     - 2.0
     - always enabled

   * - **M**: Standard Extension for Integer Multiplication and Division
     - 2.0
     - optional

   * - **B**: Standard Extension for Bit-Manipulation Instructions (Zba, Zbb, Zbs)
     - 1.0.0
     - optional

   * - **Zbc**: Carry-Less Multiplication Instructions
     - 1.0.0
     - optional

   * - **Zbkb, Zbkx**: Scalar Cryptography Bit-Manipulation Instructions
     - 1.0.1
     - optional

   * - **Zicsr**: Control and Status Register Instructions
     - 2.0
     - always enabled

   * - **"Zicntr" and "Zihpm"**: Extensions for Counters and Hardware Performance Counters in User mode
     - 2.0
     - always enabled

   * - **Zifencei**: Instruction-Fetch Fence
     - 2.0
     - always enabled

   * - **Zcb**: Simple Code-Size Saving Instructions
     - 1.0.0
     - optional

   * - **Zcmp**: Push/Pop/Move Code-Size Saving Instructions
     - 1.0.0
     - optional

   * - **Smepmp** - PMP Enhancements for memory access and execution prevention on Machine mode
     - 1.0
     - always enabled in configurations with PMP see :ref:`PMP Enhancements<pmp-enhancements>`

   * - **Smrnmi** - Resumable Non-Maskable Interrupts
     - 1.0
     - always enabled, see :ref:`Resumable Non-Maskable Interrupts<resumable-nmi>`.
       ``mnstatus``.NMIE resets to 0 and masks all interrupts until software sets it.

   * - **CHERIoT** - Capability Hardware Extension to RISC-V for Internet of Things
     - 1.0
     - optional. Enabled at runtime via ``cheriot_enable_i`` when ``BaseIsa == BaseIsaRV32IorCHERIoT``
       (see :ref:`cheriot`)

Ibex currently supports the following features according to the RISC-V Privileged Specification, version 1.12.

* M-Mode and U-Mode
* All CSRs listed in :ref:`cs-registers`
* Performance counters as described in :ref:`performance-counters`
* Vectorized trap handling as described at :ref:`exceptions-interrupts`
