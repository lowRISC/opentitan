# Earl Grey ASIC Synthesis Constraints

This directory contains the synthesis configurations and the timing constraints of the Earl Grey ASIC (`chip_earlgrey_asic`).
This document explains how the constraints are organized and what a closed-source flow, i.e., one with a real silicon technology, has to provide or adapt.
For how to run synthesis with `dvsim`, see the [synthesis flow documentation](../../syn/README.md).

## Organization

`chip_earlgrey_asic.sdc` is the entry point.
It sets the default values of the parameters, locates the other files, and then sources the files in `sdc/` in the order below.

| File                               | Content |
|------------------------------------|---------|
| `sdc/earlgrey_asic_config.sdc`     | Instance paths, clock source pins, remaining parameters. Sources the generic helpers. |
| `sdc/earlgrey_asic_clocks.sdc`     | All clocks except those of SPI and I3C. Default I/O delays of the muxed pads, JTAG, USB and `sysrst_ctrl` timing. |
| `sdc/earlgrey_asic_spi.sdc`        | Clocks and I/O timing of the SPI device (including TPM and passthrough) and the SPI hosts. |
| `sdc/earlgrey_asic_i3c.sdc`        | Clocks and I/O timing of the I3C instances. |
| `sdc/earlgrey_asic_cdc.sdc`        | Asynchronous clock groups and false paths between clock domains. |
| `sdc/earlgrey_asic_io.sdc`         | Pad drivers and loads, pad attributes, size-only and don't-touch cells. |
| `sdc/earlgrey_asic_exceptions.sdc` | Case analysis and false paths for quasi-static signals. |

The order matters.
For example, the clock groups in `earlgrey_asic_cdc.sdc` can only refer to clocks that already exist.

The constraints also need two scripts from outside this directory:

- `hw/syn/util.tcl`: generic helpers that report lookups without a match
- `hw/ip/i3c/syn/i3c_constraints.tcl`: I3C constraint procedures (portable to an extent)

Other files in this directory:

- `chip_earlgrey_asic_check_only.sdc`: maximum delays of the clock domain crossings.
  These collide with the asynchronous clock groups, so they are not used for synthesis but to check the design after place and route.
- `ot.sdc_setup.tcl`: technology-independent parameter values, used by the CDC flow.
- `*_syn_cfg.hjson`: dvsim configurations.

## Parameters

Parameters (Tcl variables) must be set **before** `chip_earlgrey_asic.sdc` is read.
The latter only sets the ones that do not exist yet, so there is no need to edit the file to change a value.
The header of `sdc/earlgrey_asic_config.sdc` lists the parameters of the constraint set.
The most relevant ones are:

| Parameter | Default | Description |
|-----------|---------|-------------|
| `*_TCK_TARGET_PERIOD`                | see `chip_earlgrey_asic.sdc` | Target clock periods in ns, before overconstraining |
| `MAIN_TCK_FACTOR`, `CLK_PERIOD_FACTOR` | 0.85, 0.95 | Overconstraining factors of the main clock and of the USB, IO, AON, JTAG and AST external clocks |
| `SPI_DEV_*TCK`                       | see `chip_earlgrey_asic.sdc` | SPI device clock periods in ns. No factor is applied, the defaults are already overconstrained. |
| `SETUP_CLOCK_UNCERTAINTY`            | depends on the tool | Setup uncertainty in ns |
| `*_CLK_PIN` (`MAIN`, `IO`, `USB`, `AON`) | AST outputs | Clock source pins |
| `MAIN_GROUP_CLOCKS`                  | `MAIN_CLK` | `MAIN_CLK` and all clocks that are synchronous to it |
| `synopsys_program_name`              | set by Synopsys tools | Selects tool-specific commands. Other tools take the generic branches. |
| `IS_CDC_RUN`                         | 0 | Set to 1 to skip what CDC and RDC runs do not need |
| `CHIP_SDC_DIR`                       | located automatically | Directory of the files in `sdc/` |

## Using the Constraints in a Foundry Flow

Pass technology-specific information through the parameters above, or put it into (additional) constraint files of the closed-source flow.

### With the OpenTitan dvsim Flow

The dvsim flow for Design Compiler expects the closed-source files below `foundry_root` (`hw/foundry` by default):

1. `syn/dc/setup.tcl` is sourced first.
   It sets up the libraries and is the place to set the parameters.
1. `chip_earlgrey_asic.sdc` is sourced after elaboration.
1. `top_earlgrey/syn/foundry.constraints.sdc` is sourced last.
   It is the place for constraints that only add to the ones here, e.g. on hard macros.

### With a Custom Flow

Generally speaking, the same steps in the same order are required: Set the parameters, read `chip_earlgrey_asic.sdc`, read additional constraints.
Watch out for the following points:

- **File lookup:** If the files are used from within the repository and loaded with `source`, everything is found automatically.
  `read_sdc` does not tell a script its own location, so set `CHIP_SDC_DIR` to the directory of the `earlgrey_asic_*.sdc` files in this case.
  If the flow copies the constraints, e.g., into a run directory, copy `util.tcl` and `i3c_constraints.tcl` into the same directory as the `earlgrey_asic_*.sdc` files.
- **Additional clocks:** `earlgrey_asic_cdc.sdc` makes the clock groups asynchronous to each other, and a clock that is in none of them is timed against all clocks.
  A clock that a technology-specific macro derives from the main clock must therefore exist before this file is read, and must be listed in `MAIN_GROUP_CLOCKS`.
  As `chip_earlgrey_asic.sdc` reads all files in one go, a custom flow must read the files in `sdc/` itself, in the order above, and insert its own file(s) between `earlgrey_asic_clocks.sdc` and `earlgrey_asic_cdc.sdc`.
  The flow must also make sure to properly set all parameters that usually get their default in `chip_earlgrey_asic.sdc`.

### What to Provide

The following parameters depend on the technology:

| Parameter | Default | Description |
|-----------|---------|-------------|
| `BUF_CLK_PIN` | `CLK_PIN` if set, else `clk_o` | Output pin of the clock buffers (`prim_clock_buf`) on which the SPI device clocks are created |
| `pad_input_transition`, `pad_output_load` | 1.0, 10.0, unless the cells below are given | Input transition in ns and output load in pF of the chip ports. If set, they take precedence over the cells below. |
| `input_driving_cell`, `input_driving_pin` | `DRIVING_PAD`, `DRIVING_PAD_PIN` if set | Library cell and output pin that drive the chip inputs |
| `output_load_pin` | from `LOAD_PAD_LIB`, `LOAD_PAD`, `LOAD_PAD_PIN` if set | Input pin (`<library>/<cell>/<pin>`) that loads the chip outputs |
| `i3c_bus_load` | 50.0 | Load of the I3C pads in pF, replaces the load above for them |
| `PAD_MACRO_PATTERN` | `*.u_pad` | Name pattern of the pad cells, which must not be touched |
| `PAD_ATTR_DEFAULT` | fast slew rate, others free | Attributes of the muxed pads that `earlgrey_asic_io.sdc` does not pin individually. Attributes that are left free are timed in their slowest mode. |
| `USB_PAD_CONSTRAINTS` | 1 | Set to 0 to skip the USB pad constraints, which need a real pad library |
| `USB_PAD_OE_PINS`, `USB_PAD_OUT_PINS`, `USB_PAD_IN_PINS` | see `chip_earlgrey_asic.sdc` | Output enable, output data and input data pins of the `USB_P` and `USB_N` pad cells. To change them, set all three and `USB_PAD_CONSTRAINTS`, otherwise they are overwritten. |
| `USB_DIFF_RX_CONSTRAINTS` | 1 | Set to 0 if there is no real differential receiver behind `prim_usb_diff_rx` |

If the flow preserves the hierarchy, `BUF_CLK_PIN` can be the port of the primitive (`clk_o`) instead of a pin of a technology cell.

How the tool names objects in the netlist is configured with the entries of `::sdc_cfg`:

| Entry | Description |
|-------|-------------|
| `reg_q_pin` | Output pin of a CSR bit (`prim_subreg`) |
| `pad_attr_pin` | Output pin of the pad attribute registers in the pinmux |
| `flop_q_pin` | Output pin of inferred registers |

The defaults fit an elaborated netlist with preserved hierarchy.
For tools that work on a mapped netlist, `chip_earlgrey_asic.sdc` sets different defaults where needed.

The I3C procedures have their own configuration, `::i3c_cfg`, documented in `i3c_constraints.tcl`.
Set `::i3c_cfg(buf_in_pin)` if the input pin of the clock buffer cells is not called `A`, and `::i3c_cfg(prim_flop)` if the flops inside the flop primitives do not match the default pattern.

### What to Adapt

The constraint set is not fully parametrized, yet.
The following constraints refer to objects whose names depend on the technology primitives, or on how the tool names objects in the netlist.
Check them against the netlist of your flow:

- `earlgrey_asic_io.sdc`: name pattern of the size-only cells.
  The pad attributes (slew rate, drive strength, Schmitt trigger) are pinned at the inputs of `prim_pad_wrapper`, independent of the pad cells.
  Their values must select a mode of the pad cells that is fast enough for each interface.
- `chip_earlgrey_asic_check_only.sdc`: data pins of the synchronizer flops.

Some values depend on the package and the board instead of the technology.
Replace them once the actual numbers are known:

- `earlgrey_asic_i3c.sdc`: board delays (`::i3c_cfg(board_dly_max)` and `::i3c_cfg(board_dly_min)`).
- `earlgrey_asic_spi.sdc`: input and output delays of the SPI interfaces.

### Checking the Result

A constraint on an object that does not exist is usually dropped with no more than a warning.
After each change of the technology, the tool or the RTL hierarchy, check that:

- The tool did not reject any command.
- All clocks exist, including the generated ones.
- The summaries of the helpers in `util.tcl` (`<name>: all lookups matched`) do not list missing objects.
- There are no unclocked registers and no unconstrained endpoints other than the expected ones.
