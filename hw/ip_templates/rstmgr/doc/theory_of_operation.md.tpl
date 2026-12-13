## The block and control diagrams are drawn for Earl Grey and Darjeeling only. For other
## tops, the Block Diagram section says that there are currently none.
<% documented = topname in ("earlgrey", "darjeeling") %>\
<%text># Theory of Operation</%text>

The reset manager is closely related to the [power manager](../../pwrmgr/README.md), which controls its inputs, see its documentation.
<%
  sw_names = list(sw_rsts)
  # The trees whose roots are the parents of the software-controlled resets.
  sw_trees = [tree for src, tree in (('lc_src', 'rst_lc_n'), ('sys_src', 'rst_sys_n'))
              if any(rst.get('sw') and rst['parent'] == src for rst in output_rsts)]
  def code_list(names):
      names = [f'`{name}`' for name in names]
      return ' and '.join([', '.join(names[:-1]), names[-1]]) if len(names) > 1 else ''.join(names)
%>\

<%text>## System Overview</%text>

The resets are grouped into reset trees, which the figure below shows in top_${topname}:

- Its two partitions and the power domain of each.
- The reset trees that each partition drives.
- The consumers of each tree, with the leaf resets that each one takes.

## The figure is drawn from the top's configuration, one per top. Redraw it for each top after a
## change to the resets or their consumers.
![Reset manager system overview](rstmgr_system_overview_${topname}.svg)

Each reset tree is drawn as a frame around the consumers it resets: `por`, `lc` and `sys`, and `module` for the software-controlled resets.
A tree that resets consumers in both power domains is drawn in each, with the leaf resets its consumers there take.
The squares beside each consumer show the leaf resets it takes, in the colour of the clock that each is synchronized to.
Hatched resets and squares are the ones software can assert, through [`SW_RST_CTRL_N`](registers.md#sw_rst_ctrl_n).
An inner border marks the shadowed copy of a reset, and a dashed outline the Main variant of a reset that a consumer in Aon takes.

<%text>## Reset Topology</%text>

The topology can be summarized as follows:

- There are two reset domains:
  - Test Domain - Driven by `TRSTn`
  - Core Domain - Driven by internal [POR circuitry](../../../ip/ast/README.md).
- Test domain is comprised of the following components:
  - SOC TAP and related DFT circuits
  - RISC-V TAP (part of the `rv_dm` module)

The test domain does not have sub reset trees.
`TRSTn` is used directly by all components in the domain.

The Core domain consists of all remaining logic and contains 4 sub reset trees, see table below.

| Reset tree       | Description |
|------------------|-------------|
| `rst_por_n`      | POR reset tree. This reset is driven by the AST, stretched inside the reset manager, and resets all core domain logic in the design. |
| `rst_lc_n`       | Life cycle reset tree. This reset is derived from `rst_por_n` and resets all logic in the design except `rv_dm` and a small portion of `pinmux`. |
| `rst_sys_n`      | Debug reset tree. This reset is derived from `rst_por_n` and resets debug domain logic excluded in the life cycle reset tree. |
| `rst_{module}_n` | Module specific reset. This reset is derived from ${code_list(sw_trees)} and resets only the targeted module and nothing else. In top_${topname}, the targets are ${code_list(sw_names)}. |

The reset trees are cascaded upon one another in this order:

- `rst_por_n` -> `rst_lc_n`${' -> `rst_module_n`' if 'rst_lc_n' in sw_trees else ''}
- `rst_por_n` -> `rst_sys_n`${' -> `rst_module_n`' if 'rst_sys_n' in sw_trees else ''}

This means when a particular reset asserts, all downstream resets also assert.

The reset manager uses the following terms, where `<clk>` stands for the clock of a leaf reset:

| Term          | What it is | Example |
| ------------- | ---------- | ------- |
| Reset tree    | One of `rst_por_n`, `rst_lc_n` and `rst_sys_n`, or a module specific reset derived from ${code_list(sw_trees)}. | `rst_lc_n` |
| Root          | The source of a tree in one power domain, inside the reset manager: the `por` root, `rst_por_aon_n`, the `life cycle` root, `rst_lc_src_n`, or the `system` root, `rst_sys_src_n`. | The Main `life cycle` root |
| Leaf reset    | A tree synchronized to the clock of its consumers, output by the reset manager. The `por_aon` leaf reset is the `por` root itself. | `rst_lc_<clk>_n`, the `rst_lc_n` tree on `<clk>` |
| Variant       | The copy of a leaf reset for one power domain, with the root of that power domain as its parent. | The Main variant of `rst_lc_<clk>_n` |
| Shadowed copy | A second copy of a leaf reset, for the shadow storage of consumers with shadow registers. | `rst_lc_<clk>_shadowed_n` |

The primary difference between `rst_lc_n` and `rst_sys_n` is that the former controls the reset state of most logic in the system, while the latter controls the reset state only of the debug domain.
This separation is required because the debug domain may request the system to reset while retaining debug info and control.
This is particularly useful if one wanted to debug something early during the boot flow, and thus needed to set a break point after requesting a debug reset.

The reset topology also contains additional properties:

- Selective processor HART resets, such as `hartreset` in `dmcontrol`, are not implemented, as it causes a security policy inconsistency with the remaining system.
  - Specifically, these selective resets can cause the cascaded property shown above to not be obeyed.
- Modules do not implement local resets that wipe configuration registers, especially if there are configuration locks.
  - Modules are allowed to implement local soft resets that clear datapaths; but these are examined on a case by case basis for possible security side channels.
- In a production system, the Test Reset Input (`TRSTn`) should be explicitly asserted through system integration.
  - In a production system, `TRSTn` only needs to be released for RMA transitions and nothing else.

<%text>## Reset Manager</%text>

The reset manager handles the reset of the core domain, and also holds relevant reset information in CSR registers, such as:

- [`RESET_INFO`](registers.md#reset_info) indicates why the system was reset.
- [`ALERT_INFO`](registers.md#alert_info) contains the recorded alert status prior to system reset.
  - This is useful in case the reset was triggered by an alert escalation.
- [`CPU_INFO`](registers.md#cpu_info) contains recorded CPU state prior to system reset.
  - This is useful in case the reset was triggered by a watchdog where the host hung on a particular bus transaction.

Additionally, the reset manager, along with the power manager, accepts requests from the system and asserts resets for the appropriate clock trees.
These requests primarily come from the following sources:

- Peripherals capable of reset requests: such as [sysrst_ctrl](../../../../ip/sysrst_ctrl/README.md) and [always on timers ](../../../../ip/aon_timer/README.md).
- Debug modules such as `rv_dm`.
- Power manager request for low power entry and exit.
- Escalation reset requests such as those from `alert_handler` or `pwrmgr` itself.
- Direct software request for reset.

<%text>### Partitions</%text>

The reset manager is split into a primary and a secondary partition, which a top can place in different power domains.
The power domains, Aon and Main, are defined in [Supported Parameter Sets](../README.md#supported-parameter-sets).
The secondary partition is in Aon in every supported top.

The secondary partition:

- Generates the `por` root of each power domain from its POR, `por_n`, on the clock from the always-on source.
- Generates the `life cycle` and `system` roots of each power domain from its `por` root, at the power manager's reset requests, `pwr_i`, and returns them to it in `pwr_o`.
- Generates the Aon variants of the leaf resets.
- Keeps these registers, which are external to the register file, so a deep sleep does not reset them:
  - [`RESET_REQ`](registers.md#reset_req)
  - [`RESET_INFO`](registers.md#reset_info)
  - The record of [`ERR_CODE`](registers.md#err_code)
  - The crash dump controls [`ALERT_REGWEN`](registers.md#alert_regwen), [`ALERT_INFO_CTRL`](registers.md#alert_info_ctrl), [`CPU_REGWEN`](registers.md#cpu_regwen) and [`CPU_INFO_CTRL`](registers.md#cpu_info_ctrl)
- Decides when the crash dumps are captured.
- Sends the software reset request, `sw_rst_req`, to the power manager.

The primary partition:

- Generates the Main variants of the leaf resets, including the software-controlled resets.
- Contains the register file, which reads the registers that the secondary partition keeps and forwards the software writes to them.
- Stores the crash dumps.
- Contains the alert senders.
- Outputs the reset asserted indications of both partitions.

The two partitions are connected inside the reset manager by `intraip_s2p`, from the secondary to the primary, and `intraip_p2s`, from the primary to the secondary, see [Signals Between the Partitions](interfaces.md#signals-between-the-partitions).

<%text>### Power Domain Variants</%text>

Each reset has an Aon variant, a Main variant, or both, one for each power domain in which a module uses it.

- The Main variant also asserts while Main is powered down, so a deep sleep resets its modules, whatever the reset tree.
- The Aon variant does not.

The secondary partition generates the roots and the Aon variants, and the primary partition the Main variants of the leaf resets.
The partition that generates a variant outputs it.
Where a module that takes the variant is in a power domain that only the other partition is in, the variant crosses to that partition once, and that partition outputs it.

<%text>### Block Diagram</%text>

% if documented:
The following block diagram shows the reset paths through the reset manager in top_${topname}:

- The roots, including the `life cycle` and `system` roots that the power manager requests.
- The leaf resets that each partition generates, in the colour of the clock that each is synchronized to.
- The roots that cross to the primary partition, and the resets that cross back.

The system overview above shows the reset trees and their consumers.

![Reset Manager Block Diagram](rstmgr_block_diagram_${topname}.svg)

The following diagram shows the control of the reset manager in top_${topname}:

- The power manager's reset requests, `pwr_i`, and the `life cycle` and `system` roots that return to it, in `pwr_o`.
- The registers that each partition keeps, and the crash dumps.
- The reset consistency errors and the alerts.
- The signals that cross between the partitions, grouped by direction.
- The signals to and from the AST, the alert handler and the processor.

![Reset Manager Control Diagram](rstmgr_control_${topname}.svg)
% else:
There is currently no block diagram or control diagram for top_${topname}.
The system overview above shows the reset trees and their consumers.
% endif

<%text>### Shadow Resets</%text>

OpenTitan supports the shadow configuration registers.
These are registers stored in two constantly checking copies to ensure the values are not maliciously or accidentally disturbed.
For these components, the reset manager outputs a shadow reset dedicated to resetting only the shadow storage.
This reset separation ensures that a targetted attack on the reset line cannot easily defeat shadow registers.

<%text>### Reset Consistency Checks</%text>

The reset manager implements reset consistency checks to ensure that triggered resets are supposed to happen and not due to some fault in the system.
Every leaf reset in the system has an associated consistency checker, in the partition that generates the leaf.

The consistency check ensures that when a leaf reset asserts, either its parent reset must have asserted, or the software request, if available, has asserted.
While this sounds simple in principle, the check itself crosses up to 3 clock domains and must be carefully managed.

First, the parent and leaf resets are used to asynchronously assert a flag indication.
This flag indication is then synchronized into the reset manager's local clock domain.

The reset manager then checks as follows:

- If a leaf reset has asserted, check to see either its parent or software request (synchronous to the local domain) has asserted.
- If the condition is not true, it is possible the parent reset indication is still being synchronized, thus we wait for the parent indication.
- It is also possible the parent indication was seen first, but the leaf condition was not, in this case, we wait for the leaf indication.
- A timeout period corresponding to the maximum synchronization delay is used to cover both waits.
  - If the appropriate pairing is not seen in the given amount of time, signal an error, as the leaf reset asserted without cause.
- If all reset conditions are satisfied, wait for the reset release to gracefully complete the cycle.

The secondary partition keeps the record of [`ERR_CODE`](registers.md#err_code) in Aon, so a deep sleep does not clear it.
The record holds:

- The errors of both partitions.
- The integrity error of the register file.

The primary partition's alert senders and `ERR_CODE` read the record.

<%text>### Reset Indications</%text>

The reset manager outputs a 4bit MuBi signal for each variant of each output reset, which is True while the reset is asserted.
The primary partition outputs all of them, in `rst_en`.
The secondary partition sends the indications of the resets that it generates to the primary partition, in `intraip_s2p`.
% if with_alert_handler:

The alert handler needs to know the status of the various reset domains in the system to avoid false alert indications due to the ping mechanism, so it takes these indications.
For more information on this mechanism, see [alert handler documentation](../../alert_handler/doc/theory_of_operation.md#low-power-management-of-alert-channels).
% endif

<%text>## Design Details</%text>

The reset manager generates the resets required by the system by synchronizing reset tree components to appropriate output clocks.
As a result, a particular reset tree (for example `rst_lc_n`) may have multiple outputs depending on the clock domains of its consumers.

Each reset tree is discussed in detail below.

<%text>### POR Reset Tree</%text>

The POR reset tree, `rst_por_n`, is the root reset of the entire device.
If this reset ever asserts, everything in the design is reset.

The secondary partition generates the `por` root of each power domain from its bit of `por_n`, on the clock from the always-on source.

The Aon root is the Aon POR, filtered and stretched.
The stretch parameters are design time configurations.

- The filter acts as a synchronizer and is by default 3 stages.
- The count by default is 32.
  - The counter increments only when all stages of the filter are 1.
  - If any stage at any point becomes '0', the reset counter returns to 0 and downstream logic is driven to reset again.
- Both functions are expected to operate on slow, always available KHz clocks.

The Main root combines the Aon root and the Main POR, synchronized to the clock from the always-on source.
It does not release before the Aon root.

<%text>### Life Cycle Reset Tree</%text>

Life cycle reset, `rst_lc_n` asserts under the following conditions:

- Whenever the `por` root of its power domain asserts.
- Whenever a reset request is received:
  - A peripheral reset request, such as from the always on timer watchdog or `sysrst_ctrl`.
  - An alert handler escalation.
  - A direct software request.

The `rst_lc_n` tree has a variant for each power domain that uses it, see [Power Domain Variants](#power-domain-variants).

<%text>### System Reset Tree</%text>

System reset, `rst_sys_n`, assertion depends on the life cycle state:

- In PROD and PROD_END states, the debug module cannot issue `ndmreset_req`, so `rst_sys_n` asserts whenever `rst_lc_n` does.
- In TEST_UNLOCKED, DEV and RMA states, `rst_sys_n` also asserts whenever `rst_lc_n` does, except on `ndmreset_req`.

The debug module issues `ndmreset_req`, which is valid only in TEST_UNLOCKED, DEV and RMA states.
On `ndmreset_req`, only `rst_lc_n` asserts, so all logic except the debug module and its associated glue logic is reset.

The `rst_sys_n` tree has a variant for each power domain that uses it, see [Power Domain Variants](#power-domain-variants).

<%text>### Output Leaf Resets</%text>

The reset trees discussed above are not directly output to the system for consumption.
Instead, the output leaf resets are synchronized versions of the various root resets.
How many leaf resets there are and to which clock is decided by the system and templated through the reset manager module.
The secondary partition generates the Aon variants, and the primary partition the Main variants, see [Power Domain Variants](#power-domain-variants).

Assuming a leaf output has N power domains and M clock domains, it potentially means one reset tree may output NxM outputs to satisfy all the reset scenario combinations.

<%text>### Software Controlled Resets</%text>

Certain leaf resets can be directly controlled by software.
Due to security considerations, most leaf resets cannot be controlled, only a few blocks are given exceptions.
In top_${topname}, the blocks that software can reset are ${code_list(sw_names)}.
The primary partition generates these resets, and [`SW_RST_CTRL_N`](registers.md#sw_rst_ctrl_n) controls them.

The criteria for selecting which block is software reset controllable is meant to be overly restrictive.
Unless there is a clear need, the default option is to not provide reset control.

In general, the following rules apply:

- If a module has configuration register lockdown, it cannot be software resettable.
- If a module operates on secret data (keys), it cannot be software resettable.
  - Or a software reset should render the secret data unusable until some initialization routine is run to reduce the Hamming leakage of secret data.
- If a module can alter the software's perception of time or general control flow (timer or interrupt aggregator), it cannot be software resettable.
- If a module contains sensor functions for security, it cannot be software resettable.
- If a module controls life cycle or related function, it cannot be software resettable.

<%text>### Summary</%text>

The following table summarizes the different reset requests and which part of each reset tree, along with what power domain is affected.

Reset Request Type                | Example                                                       | POR Reset Tree | LC Reset Tree   | SYS Reset Tree  | Module Specific Reset
----------------------------------| --------------------------------------------------------------| ---------------| -------------   | --------------- | ----------------------
POR                               | VCC toggle, POR_N pad toggle                                  | all domains    | all domains     | all domains     | all domains
HW reset Request                  | `aon_timer` reset request, `alert_handler` escalation request |                | all domains     | all domains     | all domains
Directed SW system reset request  | `rstmgr` SW_RESET                                             |                | all domains     | all domains     | all domains
Ndm reset request (PROD/PROD_END) | `rv_dm` non-debug-module reset request in PROD                |                | all domains     | all domains     | all domains
Ndm reset request (Other states)  | `rv_dm` non-debug-module reset request in DEV                 |                | all domains     |                 | all domains
SW low power entry                | wait-for-interrupt deep sleep entry                           |                | non-aon domains | non-aon domains | non-aon domains
SW controlled reset request       | `rstmgr` SW_RST_CTRL_N                                        |                |                 |                 | all domains

<%text>## Reset Information</%text>

The reset information register is a reflection of the reset state from the perspective of the system.
In OpenTitan, since there is only 1 host, it is thus from the perspective of the processor.
This also suggests that if the design had multiple processors, there would need to be multiple such registers.

A reset reason is recorded only when the power manager requests a `life cycle` or `system` reset, which also resets the processor.
With the request, the power manager gives its cause, one of three mutually exclusive categories:

- No reset has been triggered by pwrmgr.
- Low power entry reset has been triggered by pwrmgr.
- Software or peripheral reset request has been triggered by pwrmgr.

The following are the currently defined reset reasons and their meaning:

Reset Cause      | Description
-----------------|---------------
`POR`            | Cold boot, the system was reset through POR circuitry.
`LOW_POWER_EXIT` | Warm boot, the system was reset through low power exit.
`SW_RESET`       | Warm boot, the system was reset through [`RESET_REQ`](registers.md#reset_req).
`HW_REQ`         | Warm boot, the system was reset through hardware requests, one bit for each, including the escalation, the main power glitch and the non-debug-module requests. There may be multiple such requests.

The reset info register is write 1 clear.
It is software responsibility to clear old reset reasons; the reset manager simply records based on the rules above.
Since a reset could be motivated by multiple reasons (a security escalation during low power transition for example), the reset information register records all the reasons until software clears them.

The secondary partition keeps `RESET_INFO` in Aon, and only the Aon POR resets it, which sets `POR`.
So a deep sleep does not clear it.
After a wake-up from a deep sleep, `RESET_INFO` has `LOW_POWER_EXIT` set.
It also holds any reason recorded before the deep sleep that software has not cleared.

Even though three reset causes are labeled as warm boot, their effects on the system are not identical:

| Reset cause                                                           | What is reset                                                      |
| --------------------------------------------------------------------- | ------------------------------------------------------------------ |
| `LOW_POWER_EXIT`                                                      | Only Main. Aon keeps its values from before the low power entry.  |
| The non-debug-module request of `HW_REQ`, in TEST_UNLOCKED, DEV and RMA states | Only the `rst_lc_n` tree, in both power domains. |
| The Main power glitch request of `HW_REQ`                             | The `rst_lc_n` and `rst_sys_n` trees, in both power domains, and the Main POR. |
| `HW_REQ` otherwise, or `SW_RESET`                                     | The `rst_lc_n` and `rst_sys_n` trees, in both power domains. Logic on `rst_por_n` keeps its values, for example the CSRs of the power manager, the root gates and dividers of the clock manager, `RESET_INFO` and the crash dumps. |

This behavioral difference may be important to software, as it implies the configuration of the system may need to be different.

<%text>## Crash Dump Information</%text>

The reset manager manages crash dump information for software debugging across unexpected resets and watchdogs.
When enabled, the latest alert information and latest CPU information are captured.

When the software resumes after the reset, it is then able to examine the last CPU state or the last set of alert information to understand why the system has reset.

The enable for such debug capture can be locked such that it never captures.

The crash dump function is split over the two partitions:

- The secondary partition keeps the controls and their locks, in Aon:
  - [`ALERT_INFO_CTRL`](registers.md#alert_info_ctrl) and its lock, [`ALERT_REGWEN`](registers.md#alert_regwen).
  - [`CPU_INFO_CTRL`](registers.md#cpu_info_ctrl) and its lock, [`CPU_REGWEN`](registers.md#cpu_regwen).
- While the dump is enabled, the secondary partition triggers a capture when the power manager requests a reset for a hardware or software reset request, or a low power entry.
- A hardware or software reset request also clears the enable, so no more information is captured until software enables the dump again.
- A low power entry does not clear the enable, and a deep sleep does not reset it.
  So after a wake-up the dump is still enabled, and a capture can be triggered before software is able to enable it again.
- The primary partition stores the dumps, on the POR clock and the Main POR.
  So an escalation's reset does not clear them, but a deep sleep and a Main power glitch do.

Software should therefore read the dumps before it enters a deep sleep, see the [programmer's guide](programmers_guide.md#deep-sleep).

<%text>### Alert Information</%text>

The alert information register contains the value of the alert crash dump prior to a triggered reset.
Since this information differs in length between system implementation, the alert information register only displays 32-bits at a time.
The [`ALERT_INFO_ATTR`](registers.md#alert_info_attr) register indicates how many 32-bit data segments must be read.

To enable alert crash dump capture, set [`ALERT_INFO_CTRL.EN`](registers.md#alert_info_ctrl) to 1.
Once the system has reset, check [`ALERT_INFO_ATTR.CNT_AVAIL`](registers.md#alert_info_attr) for how many reads need to be done.
Set [`ALERT_INFO_CTRL.INDEX`](registers.md#alert_info_ctrl) to the desired segment, and then read the output from [`ALERT_INFO`](registers.md#alert_info).
% if with_alert_handler:

For more on the alert dump, see [Crashdump Output](../../alert_handler/doc/theory_of_operation.md#crashdump-output).
% endif

<%text>### CPU Information</%text>

The CPU information register contains the value of the CPU state prior to a triggered reset.
Since this information differs in length between system implementation, the information register only displays 32-bits at a time.

For more on the CPU dump, see [Crash Dump Collection](../../rv_core_ibex/doc/theory_of_operation.md#crash-dump-collection).

The [`CPU_INFO_ATTR`](registers.md#cpu_info_attr) register indicates how many 32-bit data segments must be read.
Software then simply needs to write in [`CPU_INFO_CTRL.INDEX`](registers.md#cpu_info_ctrl) which segment it wishes and then read out the [`CPU_INFO`](registers.md#cpu_info) register.
