# Hardware Interfaces

<!-- BEGIN CMDGEN util/regtool.py --interfaces ./hw/top_${topname}/ip_autogen/pinmux/data/pinmux.hjson -->
<!-- END CMDGEN -->

${"##"} Parameters

The following table lists the main parameters used throughout the `pinmux` design.
Note that the `pinmux` is generated based on the system configuration, and hence these parameters are placed into a package.
The pinout and `pinmux` mappings are listed under [Pinout and Pinmux Mapping](programmers_guide.md#pinout-and-pinmux-mapping) for specific top-level configurations.

Parameter       | Description
----------------|---------------
`NMioPeriphOut` | Number of muxed peripheral outputs.
`NMioPeriphIn`  | Number of muxed peripheral inputs.
`NMioPads`      | Number of muxed bidirectional pads.
`NDioPads`      | Number of dedicated pads.
