# Registers

<!-- BEGIN CMDGEN util/regtool.py -d ./hw/ip/rram_ctrl/data/rram_ctrl.hjson -->
## Summary

| Name                                                                             | Offset   |   Length | Description                                                                                                                                                    |
|:---------------------------------------------------------------------------------|:---------|---------:|:---------------------------------------------------------------------------------------------------------------------------------------------------------------|
| rram_ctrl.[`INTR_STATE`](#intr_state)                                            | 0x0      |        4 | Interrupt State Register                                                                                                                                       |
| rram_ctrl.[`INTR_ENABLE`](#intr_enable)                                          | 0x4      |        4 | Interrupt Enable Register                                                                                                                                      |
| rram_ctrl.[`INTR_TEST`](#intr_test)                                              | 0x8      |        4 | Interrupt Test Register                                                                                                                                        |
| rram_ctrl.[`ALERT_TEST`](#alert_test)                                            | 0xc      |        4 | Alert Test Register                                                                                                                                            |
| rram_ctrl.[`DIS`](#dis)                                                          | 0x10     |        4 | Disable RRAM functionality.                                                                                                                                    |
| rram_ctrl.[`EXEC`](#exec)                                                        | 0x14     |        4 | Controls whether instructions can be fetched through host_tl                                                                                                   |
| rram_ctrl.[`INIT`](#init)                                                        | 0x18     |        4 | Controller init register                                                                                                                                       |
| rram_ctrl.[`CTRL_REGWEN`](#ctrl_regwen)                                          | 0x1c     |        4 | Controls the configurability of the [`CONTROL`](#control) register.                                                                                            |
| rram_ctrl.[`CONTROL`](#control)                                                  | 0x20     |        4 | Control register                                                                                                                                               |
| rram_ctrl.[`ADDR`](#addr)                                                        | 0x24     |        4 | Address for RRAM operation                                                                                                                                     |
| rram_ctrl.[`REGION_CFG_REGWEN_0`](#region_cfg_regwen)                            | 0x28     |        4 | Memory region registers configuration enable.                                                                                                                  |
| rram_ctrl.[`REGION_CFG_REGWEN_1`](#region_cfg_regwen)                            | 0x2c     |        4 | Memory region registers configuration enable.                                                                                                                  |
| rram_ctrl.[`REGION_CFG_REGWEN_2`](#region_cfg_regwen)                            | 0x30     |        4 | Memory region registers configuration enable.                                                                                                                  |
| rram_ctrl.[`REGION_CFG_REGWEN_3`](#region_cfg_regwen)                            | 0x34     |        4 | Memory region registers configuration enable.                                                                                                                  |
| rram_ctrl.[`REGION_CFG_REGWEN_4`](#region_cfg_regwen)                            | 0x38     |        4 | Memory region registers configuration enable.                                                                                                                  |
| rram_ctrl.[`REGION_CFG_REGWEN_5`](#region_cfg_regwen)                            | 0x3c     |        4 | Memory region registers configuration enable.                                                                                                                  |
| rram_ctrl.[`REGION_CFG_REGWEN_6`](#region_cfg_regwen)                            | 0x40     |        4 | Memory region registers configuration enable.                                                                                                                  |
| rram_ctrl.[`REGION_CFG_REGWEN_7`](#region_cfg_regwen)                            | 0x44     |        4 | Memory region registers configuration enable.                                                                                                                  |
| rram_ctrl.[`REGION_CFG_REGWEN_8`](#region_cfg_regwen)                            | 0x48     |        4 | Memory region registers configuration enable.                                                                                                                  |
| rram_ctrl.[`REGION_CFG_REGWEN_9`](#region_cfg_regwen)                            | 0x4c     |        4 | Memory region registers configuration enable.                                                                                                                  |
| rram_ctrl.[`MP_REGION_CFG_0`](#mp_region_cfg)                                    | 0x50     |        4 | Memory property configuration for data partition.                                                                                                              |
| rram_ctrl.[`MP_REGION_CFG_1`](#mp_region_cfg)                                    | 0x54     |        4 | Memory property configuration for data partition.                                                                                                              |
| rram_ctrl.[`MP_REGION_CFG_2`](#mp_region_cfg)                                    | 0x58     |        4 | Memory property configuration for data partition.                                                                                                              |
| rram_ctrl.[`MP_REGION_CFG_3`](#mp_region_cfg)                                    | 0x5c     |        4 | Memory property configuration for data partition.                                                                                                              |
| rram_ctrl.[`MP_REGION_CFG_4`](#mp_region_cfg)                                    | 0x60     |        4 | Memory property configuration for data partition.                                                                                                              |
| rram_ctrl.[`MP_REGION_CFG_5`](#mp_region_cfg)                                    | 0x64     |        4 | Memory property configuration for data partition.                                                                                                              |
| rram_ctrl.[`MP_REGION_CFG_6`](#mp_region_cfg)                                    | 0x68     |        4 | Memory property configuration for data partition.                                                                                                              |
| rram_ctrl.[`MP_REGION_CFG_7`](#mp_region_cfg)                                    | 0x6c     |        4 | Memory property configuration for data partition.                                                                                                              |
| rram_ctrl.[`MP_REGION_CFG_8`](#mp_region_cfg)                                    | 0x70     |        4 | Memory property configuration for data partition.                                                                                                              |
| rram_ctrl.[`MP_REGION_CFG_9`](#mp_region_cfg)                                    | 0x74     |        4 | Memory property configuration for data partition.                                                                                                              |
| rram_ctrl.[`MP_REGION_0`](#mp_region)                                            | 0x78     |        4 | Memory base and size configuration for data partition                                                                                                          |
| rram_ctrl.[`MP_REGION_1`](#mp_region)                                            | 0x7c     |        4 | Memory base and size configuration for data partition                                                                                                          |
| rram_ctrl.[`MP_REGION_2`](#mp_region)                                            | 0x80     |        4 | Memory base and size configuration for data partition                                                                                                          |
| rram_ctrl.[`MP_REGION_3`](#mp_region)                                            | 0x84     |        4 | Memory base and size configuration for data partition                                                                                                          |
| rram_ctrl.[`MP_REGION_4`](#mp_region)                                            | 0x88     |        4 | Memory base and size configuration for data partition                                                                                                          |
| rram_ctrl.[`MP_REGION_5`](#mp_region)                                            | 0x8c     |        4 | Memory base and size configuration for data partition                                                                                                          |
| rram_ctrl.[`MP_REGION_6`](#mp_region)                                            | 0x90     |        4 | Memory base and size configuration for data partition                                                                                                          |
| rram_ctrl.[`MP_REGION_7`](#mp_region)                                            | 0x94     |        4 | Memory base and size configuration for data partition                                                                                                          |
| rram_ctrl.[`MP_REGION_8`](#mp_region)                                            | 0x98     |        4 | Memory base and size configuration for data partition                                                                                                          |
| rram_ctrl.[`MP_REGION_9`](#mp_region)                                            | 0x9c     |        4 | Memory base and size configuration for data partition                                                                                                          |
| rram_ctrl.[`DEFAULT_REGION`](#default_region)                                    | 0xa0     |        4 | Default region properties.                                                                                                                                     |
| rram_ctrl.[`INFO_REGWEN_0`](#info_regwen)                                        | 0xa4     |        4 | Memory region registers configuration enable.                                                                                                                  |
| rram_ctrl.[`INFO_REGWEN_1`](#info_regwen)                                        | 0xa8     |        4 | Memory region registers configuration enable.                                                                                                                  |
| rram_ctrl.[`INFO_REGWEN_2`](#info_regwen)                                        | 0xac     |        4 | Memory region registers configuration enable.                                                                                                                  |
| rram_ctrl.[`INFO_REGWEN_3`](#info_regwen)                                        | 0xb0     |        4 | Memory region registers configuration enable.                                                                                                                  |
| rram_ctrl.[`INFO_REGWEN_4`](#info_regwen)                                        | 0xb4     |        4 | Memory region registers configuration enable.                                                                                                                  |
| rram_ctrl.[`INFO_REGWEN_5`](#info_regwen)                                        | 0xb8     |        4 | Memory region registers configuration enable.                                                                                                                  |
| rram_ctrl.[`INFO_REGWEN_6`](#info_regwen)                                        | 0xbc     |        4 | Memory region registers configuration enable.                                                                                                                  |
| rram_ctrl.[`INFO_REGWEN_7`](#info_regwen)                                        | 0xc0     |        4 | Memory region registers configuration enable.                                                                                                                  |
| rram_ctrl.[`INFO_PAGE_CFG_0`](#info_page_cfg)                                    | 0xc4     |        4 | Memory property configuration for info partition.                                                                                                              |
| rram_ctrl.[`INFO_PAGE_CFG_1`](#info_page_cfg)                                    | 0xc8     |        4 | Memory property configuration for info partition.                                                                                                              |
| rram_ctrl.[`INFO_PAGE_CFG_2`](#info_page_cfg)                                    | 0xcc     |        4 | Memory property configuration for info partition.                                                                                                              |
| rram_ctrl.[`INFO_PAGE_CFG_3`](#info_page_cfg)                                    | 0xd0     |        4 | Memory property configuration for info partition.                                                                                                              |
| rram_ctrl.[`INFO_PAGE_CFG_4`](#info_page_cfg)                                    | 0xd4     |        4 | Memory property configuration for info partition.                                                                                                              |
| rram_ctrl.[`INFO_PAGE_CFG_5`](#info_page_cfg)                                    | 0xd8     |        4 | Memory property configuration for info partition.                                                                                                              |
| rram_ctrl.[`INFO_PAGE_CFG_6`](#info_page_cfg)                                    | 0xdc     |        4 | Memory property configuration for info partition.                                                                                                              |
| rram_ctrl.[`INFO_PAGE_CFG_7`](#info_page_cfg)                                    | 0xe0     |        4 | Memory property configuration for info partition.                                                                                                              |
| rram_ctrl.[`EMUL_INFO_REGWEN_0`](#emul_info_regwen)                              | 0xe4     |        4 | Emulated info region registers configuration enable.                                                                                                           |
| rram_ctrl.[`EMUL_INFO_REGWEN_1`](#emul_info_regwen)                              | 0xe8     |        4 | Emulated info region registers configuration enable.                                                                                                           |
| rram_ctrl.[`EMUL_INFO_REGION_0`](#emul_info_region)                              | 0xec     |        4 | Base and size configuration for an emulated info page region (window).                                                                                         |
| rram_ctrl.[`EMUL_INFO_REGION_1`](#emul_info_region)                              | 0xf0     |        4 | Base and size configuration for an emulated info page region (window).                                                                                         |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_0`](#emul_info_subregion_regwen)          | 0xf4     |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_1`](#emul_info_subregion_regwen)          | 0xf8     |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_2`](#emul_info_subregion_regwen)          | 0xfc     |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_3`](#emul_info_subregion_regwen)          | 0x100    |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_4`](#emul_info_subregion_regwen)          | 0x104    |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_5`](#emul_info_subregion_regwen)          | 0x108    |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_6`](#emul_info_subregion_regwen)          | 0x10c    |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_7`](#emul_info_subregion_regwen)          | 0x110    |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_8`](#emul_info_subregion_regwen)          | 0x114    |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_9`](#emul_info_subregion_regwen)          | 0x118    |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_10`](#emul_info_subregion_regwen)         | 0x11c    |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_11`](#emul_info_subregion_regwen)         | 0x120    |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_12`](#emul_info_subregion_regwen)         | 0x124    |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_13`](#emul_info_subregion_regwen)         | 0x128    |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_14`](#emul_info_subregion_regwen)         | 0x12c    |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_15`](#emul_info_subregion_regwen)         | 0x130    |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_16`](#emul_info_subregion_regwen)         | 0x134    |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_17`](#emul_info_subregion_regwen)         | 0x138    |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_18`](#emul_info_subregion_regwen)         | 0x13c    |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_19`](#emul_info_subregion_regwen)         | 0x140    |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_20`](#emul_info_subregion_regwen)         | 0x144    |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_21`](#emul_info_subregion_regwen)         | 0x148    |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_22`](#emul_info_subregion_regwen)         | 0x14c    |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_REGWEN_23`](#emul_info_subregion_regwen)         | 0x150    |        4 | Emulated info subregion size registers configuration enable.                                                                                                   |
| rram_ctrl.[`EMUL_INFO_SUBREGION_0`](#emul_info_subregion)                        | 0x154    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_1`](#emul_info_subregion)                        | 0x158    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_2`](#emul_info_subregion)                        | 0x15c    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_3`](#emul_info_subregion)                        | 0x160    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_4`](#emul_info_subregion)                        | 0x164    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_5`](#emul_info_subregion)                        | 0x168    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_6`](#emul_info_subregion)                        | 0x16c    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_7`](#emul_info_subregion)                        | 0x170    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_8`](#emul_info_subregion)                        | 0x174    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_9`](#emul_info_subregion)                        | 0x178    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_10`](#emul_info_subregion)                       | 0x17c    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_11`](#emul_info_subregion)                       | 0x180    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_12`](#emul_info_subregion)                       | 0x184    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_13`](#emul_info_subregion)                       | 0x188    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_14`](#emul_info_subregion)                       | 0x18c    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_15`](#emul_info_subregion)                       | 0x190    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_16`](#emul_info_subregion)                       | 0x194    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_17`](#emul_info_subregion)                       | 0x198    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_18`](#emul_info_subregion)                       | 0x19c    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_19`](#emul_info_subregion)                       | 0x1a0    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_20`](#emul_info_subregion)                       | 0x1a4    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_21`](#emul_info_subregion)                       | 0x1a8    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_22`](#emul_info_subregion)                       | 0x1ac    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_23`](#emul_info_subregion)                       | 0x1b0    |        4 | Subregions are configured with TOR (top of range) addressing, but relative to the window's base.                                                               |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_0`](#emul_info_subregion_cfg_regwen)  | 0x1b4    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_1`](#emul_info_subregion_cfg_regwen)  | 0x1b8    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_2`](#emul_info_subregion_cfg_regwen)  | 0x1bc    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_3`](#emul_info_subregion_cfg_regwen)  | 0x1c0    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_4`](#emul_info_subregion_cfg_regwen)  | 0x1c4    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_5`](#emul_info_subregion_cfg_regwen)  | 0x1c8    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_6`](#emul_info_subregion_cfg_regwen)  | 0x1cc    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_7`](#emul_info_subregion_cfg_regwen)  | 0x1d0    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_8`](#emul_info_subregion_cfg_regwen)  | 0x1d4    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_9`](#emul_info_subregion_cfg_regwen)  | 0x1d8    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_10`](#emul_info_subregion_cfg_regwen) | 0x1dc    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_11`](#emul_info_subregion_cfg_regwen) | 0x1e0    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_12`](#emul_info_subregion_cfg_regwen) | 0x1e4    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_13`](#emul_info_subregion_cfg_regwen) | 0x1e8    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_14`](#emul_info_subregion_cfg_regwen) | 0x1ec    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_15`](#emul_info_subregion_cfg_regwen) | 0x1f0    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_16`](#emul_info_subregion_cfg_regwen) | 0x1f4    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_17`](#emul_info_subregion_cfg_regwen) | 0x1f8    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_18`](#emul_info_subregion_cfg_regwen) | 0x1fc    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_19`](#emul_info_subregion_cfg_regwen) | 0x200    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_20`](#emul_info_subregion_cfg_regwen) | 0x204    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_21`](#emul_info_subregion_cfg_regwen) | 0x208    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_22`](#emul_info_subregion_cfg_regwen) | 0x20c    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_REGWEN_23`](#emul_info_subregion_cfg_regwen) | 0x210    |        4 | Emulated info subregion permission registers configuration enable.                                                                                             |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_0`](#emul_info_subregion_cfg)                | 0x214    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_1`](#emul_info_subregion_cfg)                | 0x218    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_2`](#emul_info_subregion_cfg)                | 0x21c    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_3`](#emul_info_subregion_cfg)                | 0x220    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_4`](#emul_info_subregion_cfg)                | 0x224    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_5`](#emul_info_subregion_cfg)                | 0x228    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_6`](#emul_info_subregion_cfg)                | 0x22c    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_7`](#emul_info_subregion_cfg)                | 0x230    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_8`](#emul_info_subregion_cfg)                | 0x234    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_9`](#emul_info_subregion_cfg)                | 0x238    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_10`](#emul_info_subregion_cfg)               | 0x23c    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_11`](#emul_info_subregion_cfg)               | 0x240    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_12`](#emul_info_subregion_cfg)               | 0x244    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_13`](#emul_info_subregion_cfg)               | 0x248    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_14`](#emul_info_subregion_cfg)               | 0x24c    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_15`](#emul_info_subregion_cfg)               | 0x250    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_16`](#emul_info_subregion_cfg)               | 0x254    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_17`](#emul_info_subregion_cfg)               | 0x258    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_18`](#emul_info_subregion_cfg)               | 0x25c    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_19`](#emul_info_subregion_cfg)               | 0x260    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_20`](#emul_info_subregion_cfg)               | 0x264    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_21`](#emul_info_subregion_cfg)               | 0x268    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_22`](#emul_info_subregion_cfg)               | 0x26c    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`EMUL_INFO_SUBREGION_CFG_23`](#emul_info_subregion_cfg)               | 0x270    |        4 | Memory property configuration for an emulated info subregion.                                                                                                  |
| rram_ctrl.[`HW_INFO_CFG_OVERRIDE`](#hw_info_cfg_override)                        | 0x274    |        4 | HW interface info configuration rule overrides.                                                                                                                |
| rram_ctrl.[`OP_STATUS`](#op_status)                                              | 0x278    |        4 | RRAM Operation Status                                                                                                                                          |
| rram_ctrl.[`STATUS`](#status)                                                    | 0x27c    |        4 | RRAM Controller Status                                                                                                                                         |
| rram_ctrl.[`ERR_CODE`](#err_code)                                                | 0x280    |        4 | RRAM error code register.                                                                                                                                      |
| rram_ctrl.[`STD_FAULT_STATUS`](#std_fault_status)                                | 0x284    |        4 | This register tabulates standard fault status of the RRAM.                                                                                                     |
| rram_ctrl.[`FAULT_STATUS`](#fault_status)                                        | 0x288    |        4 | This register tabulates customized fault status of the RRAM.                                                                                                   |
| rram_ctrl.[`ERR_ADDR`](#err_addr)                                                | 0x28c    |        4 | This register is set whenever a software operation ends with [`ERR_CODE.MP_ERR`](#err_code), [`ERR_CODE.RD_ERR`](#err_code) or [`ERR_CODE.WR_ERR.`](#err_code) |
| rram_ctrl.[`CORR1_ERR_CNT`](#corr1_err_cnt)                                      | 0x290    |        4 | Count of correctable single-bit ECC errors                                                                                                                     |
| rram_ctrl.[`CORR2_ERR_CNT`](#corr2_err_cnt)                                      | 0x294    |        4 | Count of correctable double-bit ECC errors                                                                                                                     |
| rram_ctrl.[`CORR1_ERR_LOC`](#corr1_err_loc)                                      | 0x298    |        4 | Last address that was corrected by the ECC decoder with a single-bit error                                                                                     |
| rram_ctrl.[`CORR2_ERR_LOC`](#corr2_err_loc)                                      | 0x29c    |        4 | Last address that was corrected by the ECC decoder with a double-bit error                                                                                     |
| rram_ctrl.[`PHY_STATUS`](#phy_status)                                            | 0x2a0    |        4 | RRAM Phy Status                                                                                                                                                |
| rram_ctrl.[`SCRATCH`](#scratch)                                                  | 0x2a4    |        4 | RRAM controller scratch register.                                                                                                                              |
| rram_ctrl.[`FIFO_LVL`](#fifo_lvl)                                                | 0x2a8    |        4 | Programmable depth where FIFOs should generate interrupts                                                                                                      |
| rram_ctrl.[`FIFO_CLR`](#fifo_clr)                                                | 0x2ac    |        4 | Clears RRAM controller FIFOs                                                                                                                                   |
| rram_ctrl.[`CURR_FIFO_LVL`](#curr_fifo_lvl)                                      | 0x2b0    |        4 | Current write and read fifo level                                                                                                                              |
| rram_ctrl.[`wr_fifo`](#wr_fifo)                                                  | 0x2b4    |        4 | RRAM write FIFO.                                                                                                                                               |
| rram_ctrl.[`rd_fifo`](#rd_fifo)                                                  | 0x2b8    |        4 | RRAM read FIFO.                                                                                                                                                |

## INTR_STATE
Interrupt State Register
- Offset: `0x0`
- Reset default: `0x3`
- Reset mask: `0x7f`

### Fields

```wavejson
{"reg": [{"name": "wr_empty", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "wr_lvl", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "rd_full", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "rd_lvl", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "op_done", "bits": 1, "attr": ["rw1c"], "rotate": -90}, {"name": "corr1_err", "bits": 1, "attr": ["rw1c"], "rotate": -90}, {"name": "corr2_err", "bits": 1, "attr": ["rw1c"], "rotate": -90}, {"bits": 25}], "config": {"lanes": 1, "fontsize": 10, "vspace": 110}}
```

|  Bits  |  Type  |  Reset  | Name      | Description                              |
|:------:|:------:|:-------:|:----------|:-----------------------------------------|
|  31:7  |        |         |           | Reserved                                 |
|   6    |  rw1c  |   0x0   | corr2_err | Correctable double-bit error encountered |
|   5    |  rw1c  |   0x0   | corr1_err | Correctable single-bit error encountered |
|   4    |  rw1c  |   0x0   | op_done   | Operation complete                       |
|   3    |   ro   |   0x0   | rd_lvl    | Read FIFO filled to level                |
|   2    |   ro   |   0x0   | rd_full   | Read FIFO full                           |
|   1    |   ro   |   0x1   | wr_lvl    | Write FIFO drained to level              |
|   0    |   ro   |   0x1   | wr_empty  | Write FIFO empty                         |

## INTR_ENABLE
Interrupt Enable Register
- Offset: `0x4`
- Reset default: `0x0`
- Reset mask: `0x7f`

### Fields

```wavejson
{"reg": [{"name": "wr_empty", "bits": 1, "attr": ["rw"], "rotate": -90}, {"name": "wr_lvl", "bits": 1, "attr": ["rw"], "rotate": -90}, {"name": "rd_full", "bits": 1, "attr": ["rw"], "rotate": -90}, {"name": "rd_lvl", "bits": 1, "attr": ["rw"], "rotate": -90}, {"name": "op_done", "bits": 1, "attr": ["rw"], "rotate": -90}, {"name": "corr1_err", "bits": 1, "attr": ["rw"], "rotate": -90}, {"name": "corr2_err", "bits": 1, "attr": ["rw"], "rotate": -90}, {"bits": 25}], "config": {"lanes": 1, "fontsize": 10, "vspace": 110}}
```

|  Bits  |  Type  |  Reset  | Name      | Description                                                         |
|:------:|:------:|:-------:|:----------|:--------------------------------------------------------------------|
|  31:7  |        |         |           | Reserved                                                            |
|   6    |   rw   |   0x0   | corr2_err | Enable interrupt when [`INTR_STATE.corr2_err`](#intr_state) is set. |
|   5    |   rw   |   0x0   | corr1_err | Enable interrupt when [`INTR_STATE.corr1_err`](#intr_state) is set. |
|   4    |   rw   |   0x0   | op_done   | Enable interrupt when [`INTR_STATE.op_done`](#intr_state) is set.   |
|   3    |   rw   |   0x0   | rd_lvl    | Enable interrupt when [`INTR_STATE.rd_lvl`](#intr_state) is set.    |
|   2    |   rw   |   0x0   | rd_full   | Enable interrupt when [`INTR_STATE.rd_full`](#intr_state) is set.   |
|   1    |   rw   |   0x0   | wr_lvl    | Enable interrupt when [`INTR_STATE.wr_lvl`](#intr_state) is set.    |
|   0    |   rw   |   0x0   | wr_empty  | Enable interrupt when [`INTR_STATE.wr_empty`](#intr_state) is set.  |

## INTR_TEST
Interrupt Test Register
- Offset: `0x8`
- Reset default: `0x0`
- Reset mask: `0x7f`

### Fields

```wavejson
{"reg": [{"name": "wr_empty", "bits": 1, "attr": ["wo"], "rotate": -90}, {"name": "wr_lvl", "bits": 1, "attr": ["wo"], "rotate": -90}, {"name": "rd_full", "bits": 1, "attr": ["wo"], "rotate": -90}, {"name": "rd_lvl", "bits": 1, "attr": ["wo"], "rotate": -90}, {"name": "op_done", "bits": 1, "attr": ["wo"], "rotate": -90}, {"name": "corr1_err", "bits": 1, "attr": ["wo"], "rotate": -90}, {"name": "corr2_err", "bits": 1, "attr": ["wo"], "rotate": -90}, {"bits": 25}], "config": {"lanes": 1, "fontsize": 10, "vspace": 110}}
```

|  Bits  |  Type  |  Reset  | Name      | Description                                                  |
|:------:|:------:|:-------:|:----------|:-------------------------------------------------------------|
|  31:7  |        |         |           | Reserved                                                     |
|   6    |   wo   |   0x0   | corr2_err | Write 1 to force [`INTR_STATE.corr2_err`](#intr_state) to 1. |
|   5    |   wo   |   0x0   | corr1_err | Write 1 to force [`INTR_STATE.corr1_err`](#intr_state) to 1. |
|   4    |   wo   |   0x0   | op_done   | Write 1 to force [`INTR_STATE.op_done`](#intr_state) to 1.   |
|   3    |   wo   |   0x0   | rd_lvl    | Write 1 to force [`INTR_STATE.rd_lvl`](#intr_state) to 1.    |
|   2    |   wo   |   0x0   | rd_full   | Write 1 to force [`INTR_STATE.rd_full`](#intr_state) to 1.   |
|   1    |   wo   |   0x0   | wr_lvl    | Write 1 to force [`INTR_STATE.wr_lvl`](#intr_state) to 1.    |
|   0    |   wo   |   0x0   | wr_empty  | Write 1 to force [`INTR_STATE.wr_empty`](#intr_state) to 1.  |

## ALERT_TEST
Alert Test Register
- Offset: `0xc`
- Reset default: `0x80000000`
- Reset mask: `0x8000001f`

### Fields

```wavejson
{"reg": [{"name": "recov_err", "bits": 1, "attr": ["wo"], "rotate": -90}, {"name": "fatal_std_err", "bits": 1, "attr": ["wo"], "rotate": -90}, {"name": "fatal_err", "bits": 1, "attr": ["wo"], "rotate": -90}, {"name": "fatal_macro_err", "bits": 1, "attr": ["wo"], "rotate": -90}, {"name": "recov_macro_err", "bits": 1, "attr": ["wo"], "rotate": -90}, {"bits": 26}, {"name": "regwen", "bits": 1, "attr": ["rw0c"], "rotate": -90}], "config": {"lanes": 1, "fontsize": 10, "vspace": 170}}
```

|  Bits  |  Type  |  Reset  | Name            | Description                                            |
|:------:|:------:|:-------:|:----------------|:-------------------------------------------------------|
|   31   |  rw0c  |   0x1   | regwen          | Write 0 to disable alert testing until the next reset. |
|  30:5  |        |         |                 | Reserved                                               |
|   4    |   wo   |   0x0   | recov_macro_err | Write 1 to trigger one alert event of this kind.       |
|   3    |   wo   |   0x0   | fatal_macro_err | Write 1 to trigger one alert event of this kind.       |
|   2    |   wo   |   0x0   | fatal_err       | Write 1 to trigger one alert event of this kind.       |
|   1    |   wo   |   0x0   | fatal_std_err   | Write 1 to trigger one alert event of this kind.       |
|   0    |   wo   |   0x0   | recov_err       | Write 1 to trigger one alert event of this kind.       |

## DIS
Disable RRAM functionality.
Note: Each write access to this register affects all fields.
To leave a field unchanged, write MuBi4False to it.
Writing any other value to a field that is still MuBi4False sets it, e.g. writing 0 results in an invalid mubi value, which is treated as set.
- Offset: `0x10`
- Reset default: `0x99999`
- Reset mask: `0xfffff`

### Fields

```wavejson
{"reg": [{"name": "SW_DIS", "bits": 4, "attr": ["rw1s"], "rotate": 0}, {"name": "LOCAL_ESC_RELBL_ERR", "bits": 4, "attr": ["rw1s"], "rotate": -90}, {"name": "DIS_ALL_REWRITE", "bits": 4, "attr": ["rw1s"], "rotate": -90}, {"name": "DIS_OTP_REWRITE", "bits": 4, "attr": ["rw1s"], "rotate": -90}, {"name": "DIS_INFO_REWRITE", "bits": 4, "attr": ["rw1s"], "rotate": -90}, {"bits": 12}], "config": {"lanes": 1, "fontsize": 10, "vspace": 210}}
```

|  Bits  |  Type  |  Reset  | Name                                             |
|:------:|:------:|:-------:|:-------------------------------------------------|
| 31:20  |        |         | Reserved                                         |
| 19:16  |  rw1s  |   0x9   | [DIS_INFO_REWRITE](#dis--dis_info_rewrite)       |
| 15:12  |  rw1s  |   0x9   | [DIS_OTP_REWRITE](#dis--dis_otp_rewrite)         |
|  11:8  |  rw1s  |   0x9   | [DIS_ALL_REWRITE](#dis--dis_all_rewrite)         |
|  7:4   |  rw1s  |   0x9   | [LOCAL_ESC_RELBL_ERR](#dis--local_esc_relbl_err) |
|  3:0   |  rw1s  |   0x9   | [SW_DIS](#dis--sw_dis)                           |

### DIS . DIS_INFO_REWRITE
Disables Rewrite operations ([`CONTROL.OP`](#control) = Rewrite) to the info partition.
Once this field is set to any value other than MuBi4False, every Rewrite operation targeting the info partition is rejected by the memory protection.
Emulated info pages reside in the data partition and are therefore not covered by this field.
Only [`DIS.DIS_ALL_REWRITE`](#dis) rejects Rewrites to them.
A rejected Rewrite does not modify the RRAM and completes with [`ERR_CODE.MP_ERR`](#err_code) set.
Since this register is rw1s instead of rw, this configuration cannot be reverted once set.

### DIS . DIS_OTP_REWRITE
Disables Rewrite operations ([`CONTROL.OP`](#control) = Rewrite) to the OTP region of the data partition, i.e. the last NumOtpPages pages including the OTP integrity page.
Once this field is set to any value other than MuBi4False, every Rewrite operation targeting the OTP region is rejected by the memory protection.
A rejected Rewrite does not modify the RRAM and completes with [`ERR_CODE.MP_ERR`](#err_code) set.
Since this register is rw1s instead of rw, this configuration cannot be reverted once set.

### DIS . DIS_ALL_REWRITE
Disables all Rewrite operations ([`CONTROL.OP`](#control) = Rewrite).
Once this field is set to any value other than MuBi4False, every Rewrite operation is rejected by the memory protection, regardless of the target partition and address.
A rejected Rewrite does not modify the RRAM and completes with [`ERR_CODE.MP_ERR`](#err_code) set.
Rewrite bypasses the configurable memory protection regions, so trusted firmware should set this field before handing over control to less trusted firmware.
Since this register is rw1s instead of rw, this configuration cannot be reverted once set.

### DIS . LOCAL_ESC_RELBL_ERR
Enables local escalation for reliability errors.
Once this config bit is set to any value other than MuBi4False, [`FAULT_STATUS.PHY_RELBL_ERR`](#fault_status) will disable the RRAM until the next reset.
Otherwise [`FAULT_STATUS.PHY_RELBL_ERR`](#fault_status) is excluded from the local escalation, to deal with firmware selection during the boot process.
The fatal_err alert is raised regardless of this setting.
Since this register is rw1s instead of rw, this configuration cannot be reverted.

### DIS . SW_DIS
Disables RRAM functionality completely.
This is a shortcut mechanism used by the software to completely kill RRAM in case of emergency.
Since this register is rw1s instead of rw, to disable, write the value MuBi4True to the register to disable the RRAM.
Once disabled, RRAM functionality cannot be re-enabled until the next reset.

## EXEC
Controls whether instructions can be fetched through host_tl
- Offset: `0x14`
- Reset default: `0x0`
- Reset mask: `0xffffffff`

### Fields

```wavejson
{"reg": [{"name": "EN", "bits": 32, "attr": ["rw"], "rotate": 0}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name   | Description                                                                                                                                                |
|:------:|:------:|:-------:|:-------|:-----------------------------------------------------------------------------------------------------------------------------------------------------------|
|  31:0  |   rw   |   0x0   | EN     | A value of 0xa26a38f7 allows instruction fetches through host_tl. Any other value blocks instruction fetches. Data reads through host_tl are not affected. |

## INIT
Controller init register
- Offset: `0x18`
- Reset default: `0x0`
- Reset mask: `0x1`

### Fields

```wavejson
{"reg": [{"name": "VAL", "bits": 1, "attr": ["rw1s"], "rotate": -90}, {"bits": 31}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name   | Description                                                                                                                                                                                                                                       |
|:------:|:------:|:-------:|:-------|:--------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
|  31:1  |        |         |        | Reserved                                                                                                                                                                                                                                          |
|   0    |  rw1s  |   0x0   | VAL    | Write a '1' to initialize the RRAM controller. During the initialization process, the RRAM controller requests the address and data scramble keys and reads out the root seeds stored in RRAM before allowing other usage of the RRAM controller. |

## CTRL_REGWEN
Controls the configurability of the [`CONTROL`](#control) register.
This register ensures the contents of [`CONTROL`](#control) cannot be changed by software once a RRAM operation has begun.
It unlocks whenever the existing RRAM operation completes, regardless of success or error.
- Offset: `0x1c`
- Reset default: `0x1`
- Reset mask: `0x1`

### Fields

```wavejson
{"reg": [{"name": "EN", "bits": 1, "attr": ["ro"], "rotate": -90}, {"bits": 31}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name   | Description                                                                                                                                                                                                                                      |
|:------:|:------:|:-------:|:-------|:-------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
|  31:1  |        |         |        | Reserved                                                                                                                                                                                                                                         |
|   0    |   ro   |   0x1   | EN     | Configuration enable. This bit defaults to 1 and is set to 0 by hardware when RRAM operation is initiated. When the controller completes the RRAM operation, this bit is set back to 1 to allow software configuration of [`CONTROL.`](#control) |

## CONTROL
Control register
- Offset: `0x20`
- Reset default: `0x0`
- Reset mask: `0x3ff0131`
- Register enable: [`CTRL_REGWEN`](#ctrl_regwen)

### Fields

```wavejson
{"reg": [{"name": "START", "bits": 1, "attr": ["rw"], "rotate": -90}, {"bits": 3}, {"name": "OP", "bits": 2, "attr": ["rw"], "rotate": 0}, {"bits": 2}, {"name": "PARTITION", "bits": 1, "attr": ["rw"], "rotate": -90}, {"bits": 7}, {"name": "NUM", "bits": 10, "attr": ["rw"], "rotate": 0}, {"bits": 6}], "config": {"lanes": 1, "fontsize": 10, "vspace": 110}}
```

|  Bits  |  Type  |  Reset  | Name                             |
|:------:|:------:|:-------:|:---------------------------------|
| 31:26  |        |         | Reserved                         |
| 25:16  |   rw   |   0x0   | [NUM](#control--num)             |
|  15:9  |        |         | Reserved                         |
|   8    |   rw   |   0x0   | [PARTITION](#control--partition) |
|  7:6   |        |         | Reserved                         |
|  5:4   |   rw   |   0x0   | [OP](#control--op)               |
|  3:1   |        |         | Reserved                         |
|   0    |   rw   |   0x0   | [START](#control--start)         |

### CONTROL . NUM
One less than the number of bus words the RRAM operation should read or write.
For write operations, the number of bus words must be a multiple of 4.
Otherwise the write is rejected without accessing the RRAM.
[`OP_STATUS.ERR`](#op_status) and [`ERR_CODE.OP_ERR`](#err_code) are set when the write completes.
For example, to read 10 words, software should program this field with the value 9.
To write 16 words, the software should program this field to 15.

### CONTROL . PARTITION
When doing a read or write operation, selects either info or data partition for operation.
When 0, select data partition - this is the portion of RRAM that is accessible both by the host and by the controller.
When 1, select info partition - this is the portion of RRAM that is only accessible by the controller.

### CONTROL . OP
RRAM operation selection

| Value   | Name    | Description                                                                                                                                   |
|:--------|:--------|:----------------------------------------------------------------------------------------------------------------------------------------------|
| 0x0     | Read    | RRAM Read. Read desired number of RRAM words.                                                                                                 |
| 0x1     | Write   | RRAM write. Write desired number of RRAM words.                                                                                               |
| 0x2     | Rewrite | This operation reads a specific location and writes it back to the RRAM with the intention to fix errors that occurred in the RRAM over time. |

Other values are reserved.

### CONTROL . START
Start RRAM transaction.
This bit shall only be set at the same time or after the other fields of the [`CONTROL`](#control) register and [`ADDR`](#addr) have been programmed.

## ADDR
Address for RRAM operation
- Offset: `0x24`
- Reset default: `0x0`
- Reset mask: `0x1fffff`
- Register enable: [`CTRL_REGWEN`](#ctrl_regwen)

### Fields

```wavejson
{"reg": [{"name": "START", "bits": 21, "attr": ["rw"], "rotate": 0}, {"bits": 11}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name                  |
|:------:|:------:|:-------:|:----------------------|
| 31:21  |        |         | Reserved              |
|  20:0  |   rw   |   0x0   | [START](#addr--start) |

### ADDR . START
Start address of a RRAM transaction.
This is a byte address relative to the RRAM only.
I.e., an address of 0 will access address 0 of the requested partition.

For read operations, the RRAM controller will truncate to the closest, lower word aligned address.
For example, if 0x13 is supplied, the controller will perform a read at address 0x10.

For write and Rewrite operations, the address must be aligned to an RRAM word (128b).
Otherwise the operation is rejected without accessing the RRAM.
[`OP_STATUS.ERR`](#op_status) and [`ERR_CODE.OP_ERR`](#err_code) are set when the operation completes.

## REGION_CFG_REGWEN
Memory region registers configuration enable.
- Reset default: `0x1`
- Reset mask: `0x1`

### Instances

| Name                | Offset   |
|:--------------------|:---------|
| REGION_CFG_REGWEN_0 | 0x28     |
| REGION_CFG_REGWEN_1 | 0x2c     |
| REGION_CFG_REGWEN_2 | 0x30     |
| REGION_CFG_REGWEN_3 | 0x34     |
| REGION_CFG_REGWEN_4 | 0x38     |
| REGION_CFG_REGWEN_5 | 0x3c     |
| REGION_CFG_REGWEN_6 | 0x40     |
| REGION_CFG_REGWEN_7 | 0x44     |
| REGION_CFG_REGWEN_8 | 0x48     |
| REGION_CFG_REGWEN_9 | 0x4c     |


### Fields

```wavejson
{"reg": [{"name": "REGION", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"bits": 31}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name                                 |
|:------:|:------:|:-------:|:-------------------------------------|
|  31:1  |        |         | Reserved                             |
|   0    |  rw0c  |   0x1   | [REGION](#region_cfg_regwen--region) |

### REGION_CFG_REGWEN . REGION
Region register write enable.
[`REGION_CFG_REGWEN`](#region_cfg_regwen)[i] locks [`MP_REGION_CFG`](#mp_region_cfg)[i] and [`MP_REGION`](#mp_region)[i].
Once set to 0, it can no longer be configured to 1.

| Value   | Name           | Description                                          |
|:--------|:---------------|:-----------------------------------------------------|
| 0x0     | Region locked  | Region can no longer be configured until next reset. |
| 0x1     | Region enabled | Region can be configured.                            |


## MP_REGION_CFG
Memory property configuration for data partition.
All fields are MuBi4 values.
- Reset default: `0x99999`
- Reset mask: `0xfffff`
- Register enable: [`REGION_CFG_REGWEN`](#region_cfg_regwen)

### Instances

| Name            | Offset   |
|:----------------|:---------|
| MP_REGION_CFG_0 | 0x50     |
| MP_REGION_CFG_1 | 0x54     |
| MP_REGION_CFG_2 | 0x58     |
| MP_REGION_CFG_3 | 0x5c     |
| MP_REGION_CFG_4 | 0x60     |
| MP_REGION_CFG_5 | 0x64     |
| MP_REGION_CFG_6 | 0x68     |
| MP_REGION_CFG_7 | 0x6c     |
| MP_REGION_CFG_8 | 0x70     |
| MP_REGION_CFG_9 | 0x74     |


### Fields

```wavejson
{"reg": [{"name": "EN", "bits": 4, "attr": ["rw"], "rotate": 0}, {"name": "RD_EN", "bits": 4, "attr": ["rw"], "rotate": 0}, {"name": "WR_EN", "bits": 4, "attr": ["rw"], "rotate": 0}, {"name": "SCRAMBLE_EN", "bits": 4, "attr": ["rw"], "rotate": -90}, {"name": "ECC_EN", "bits": 4, "attr": ["rw"], "rotate": 0}, {"bits": 12}], "config": {"lanes": 1, "fontsize": 10, "vspace": 130}}
```

|  Bits  |  Type  |  Reset  | Name                                       |
|:------:|:------:|:-------:|:-------------------------------------------|
| 31:20  |        |         | Reserved                                   |
| 19:16  |   rw   |   0x9   | [ECC_EN](#mp_region_cfg--ecc_en)           |
| 15:12  |   rw   |   0x9   | [SCRAMBLE_EN](#mp_region_cfg--scramble_en) |
|  11:8  |   rw   |   0x9   | [WR_EN](#mp_region_cfg--wr_en)             |
|  7:4   |   rw   |   0x9   | [RD_EN](#mp_region_cfg--rd_en)             |
|  3:0   |   rw   |   0x9   | [EN](#mp_region_cfg--en)                   |

### MP_REGION_CFG . ECC_EN
Region is integrity checked and reliability ECC enabled.

### MP_REGION_CFG . SCRAMBLE_EN
Data in the region is scrambled.
See [RRAM Scrambling](theory_of_operation.md#rram-scrambling).

### MP_REGION_CFG . WR_EN
Region can be written.

### MP_REGION_CFG . RD_EN
Region can be read.

### MP_REGION_CFG . EN
Write MuBi4True to enable the region.
While the region is enabled, the permissions and attributes in the other fields of this register apply to accesses within it.
With any other value, the region is disabled and not matched against any incoming transaction.

## MP_REGION
Memory base and size configuration for data partition
- Reset default: `0x0`
- Reset mask: `0xffffff`
- Register enable: [`REGION_CFG_REGWEN`](#region_cfg_regwen)

### Instances

| Name        | Offset   |
|:------------|:---------|
| MP_REGION_0 | 0x78     |
| MP_REGION_1 | 0x7c     |
| MP_REGION_2 | 0x80     |
| MP_REGION_3 | 0x84     |
| MP_REGION_4 | 0x88     |
| MP_REGION_5 | 0x8c     |
| MP_REGION_6 | 0x90     |
| MP_REGION_7 | 0x94     |
| MP_REGION_8 | 0x98     |
| MP_REGION_9 | 0x9c     |


### Fields

```wavejson
{"reg": [{"name": "BASE", "bits": 12, "attr": ["rw"], "rotate": 0}, {"name": "SIZE", "bits": 12, "attr": ["rw"], "rotate": 0}, {"bits": 8}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name   | Description                                                                                                                                                                                            |
|:------:|:------:|:-------:|:-------|:-------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| 31:24  |        |         |        | Reserved                                                                                                                                                                                               |
| 23:12  |   rw   |   0x0   | SIZE   | Region size, encoded as (number of pages - 1). For example, if base is 0 and size is 0, then the region is defined by page 0. If base is 0 and size is 1, then the region is defined by pages 0 and 1. |
|  11:0  |   rw   |   0x0   | BASE   | Region base page. Note the granularity is page, not byte or word.                                                                                                                                      |

## DEFAULT_REGION
Default region properties.
All fields are MuBi4 values.
- Offset: `0xa0`
- Reset default: `0x9999`
- Reset mask: `0xffff`

### Fields

```wavejson
{"reg": [{"name": "RD_EN", "bits": 4, "attr": ["rw"], "rotate": 0}, {"name": "WR_EN", "bits": 4, "attr": ["rw"], "rotate": 0}, {"name": "SCRAMBLE_EN", "bits": 4, "attr": ["rw"], "rotate": -90}, {"name": "ECC_EN", "bits": 4, "attr": ["rw"], "rotate": 0}, {"bits": 16}], "config": {"lanes": 1, "fontsize": 10, "vspace": 130}}
```

|  Bits  |  Type  |  Reset  | Name        | Description                                                                                     |
|:------:|:------:|:-------:|:------------|:------------------------------------------------------------------------------------------------|
| 31:16  |        |         |             | Reserved                                                                                        |
| 15:12  |   rw   |   0x9   | ECC_EN      | Region is ECC enabled (both integrity and reliability ECC).                                     |
|  11:8  |   rw   |   0x9   | SCRAMBLE_EN | Data in the region is scrambled. See [RRAM Scrambling](theory_of_operation.md#rram-scrambling). |
|  7:4   |   rw   |   0x9   | WR_EN       | Region can be written                                                                           |
|  3:0   |   rw   |   0x9   | RD_EN       | Region can be read                                                                              |

## INFO_REGWEN
Memory region registers configuration enable.
- Reset default: `0x1`
- Reset mask: `0x1`

### Instances

| Name          | Offset   |
|:--------------|:---------|
| INFO_REGWEN_0 | 0xa4     |
| INFO_REGWEN_1 | 0xa8     |
| INFO_REGWEN_2 | 0xac     |
| INFO_REGWEN_3 | 0xb0     |
| INFO_REGWEN_4 | 0xb4     |
| INFO_REGWEN_5 | 0xb8     |
| INFO_REGWEN_6 | 0xbc     |
| INFO_REGWEN_7 | 0xc0     |


### Fields

```wavejson
{"reg": [{"name": "REGION", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"bits": 31}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name                           |
|:------:|:------:|:-------:|:-------------------------------|
|  31:1  |        |         | Reserved                       |
|   0    |  rw0c  |   0x1   | [REGION](#info_regwen--region) |

### INFO_REGWEN . REGION
Info page configuration write enable.
[`INFO_REGWEN`](#info_regwen)[i] locks [`INFO_PAGE_CFG`](#info_page_cfg)[i].
Once set to 0, it can no longer be configured to 1.

| Value   | Name         | Description                                          |
|:--------|:-------------|:-----------------------------------------------------|
| 0x0     | Page locked  | Region can no longer be configured until next reset. |
| 0x1     | Page enabled | Region can be configured.                            |


## INFO_PAGE_CFG
Memory property configuration for info partition.
Unlike data partition, each page is individually configured.
All fields are MuBi4 values.
- Reset default: `0x99999`
- Reset mask: `0xfffff`
- Register enable: [`INFO_REGWEN`](#info_regwen)

### Instances

| Name            | Offset   |
|:----------------|:---------|
| INFO_PAGE_CFG_0 | 0xc4     |
| INFO_PAGE_CFG_1 | 0xc8     |
| INFO_PAGE_CFG_2 | 0xcc     |
| INFO_PAGE_CFG_3 | 0xd0     |
| INFO_PAGE_CFG_4 | 0xd4     |
| INFO_PAGE_CFG_5 | 0xd8     |
| INFO_PAGE_CFG_6 | 0xdc     |
| INFO_PAGE_CFG_7 | 0xe0     |


### Fields

```wavejson
{"reg": [{"name": "EN", "bits": 4, "attr": ["rw"], "rotate": 0}, {"name": "RD_EN", "bits": 4, "attr": ["rw"], "rotate": 0}, {"name": "WR_EN", "bits": 4, "attr": ["rw"], "rotate": 0}, {"name": "SCRAMBLE_EN", "bits": 4, "attr": ["rw"], "rotate": -90}, {"name": "ECC_EN", "bits": 4, "attr": ["rw"], "rotate": 0}, {"bits": 12}], "config": {"lanes": 1, "fontsize": 10, "vspace": 130}}
```

|  Bits  |  Type  |  Reset  | Name        | Description                                                                                                                                                                                                                                              |
|:------:|:------:|:-------:|:------------|:---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| 31:20  |        |         |             | Reserved                                                                                                                                                                                                                                                 |
| 19:16  |   rw   |   0x9   | ECC_EN      | Region is ECC enabled (both integrity and reliability ECC).                                                                                                                                                                                              |
| 15:12  |   rw   |   0x9   | SCRAMBLE_EN | Data in the info page is scrambled. See [RRAM Scrambling](theory_of_operation.md#rram-scrambling).                                                                                                                                                       |
|  11:8  |   rw   |   0x9   | WR_EN       | Region can be written.                                                                                                                                                                                                                                   |
|  7:4   |   rw   |   0x9   | RD_EN       | Region can be read.                                                                                                                                                                                                                                      |
|  3:0   |   rw   |   0x9   | EN          | Write MuBi4True to enable the info page. While the info page is enabled, the permissions and attributes in the other fields of this register apply to accesses to it. With any other value, the info page is disabled and all accesses to it are denied. |

## EMUL_INFO_REGWEN
Emulated info region registers configuration enable.
Subregions within a window are only considered once this is locked, see [`EMUL_INFO_SUBREGION.`](#emul_info_subregion)
- Reset default: `0x1`
- Reset mask: `0x1`

### Instances

| Name               | Offset   |
|:-------------------|:---------|
| EMUL_INFO_REGWEN_0 | 0xe4     |
| EMUL_INFO_REGWEN_1 | 0xe8     |


### Fields

```wavejson
{"reg": [{"name": "REGION", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"bits": 31}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name                                |
|:------:|:------:|:-------:|:------------------------------------|
|  31:1  |        |         | Reserved                            |
|   0    |  rw0c  |   0x1   | [REGION](#emul_info_regwen--region) |

### EMUL_INFO_REGWEN . REGION
Region register write enable. Once set to 0, it can no longer be configured to 1.

| Value   | Name           | Description                                          |
|:--------|:---------------|:-----------------------------------------------------|
| 0x0     | Region locked  | Region can no longer be configured until next reset. |
| 0x1     | Region enabled | Region can be configured.                            |


## EMUL_INFO_REGION
Base and size configuration for an emulated info page region (window).
Unlike [`MP_REGION`](#mp_region), this register carries no access permissions of its own.
See [`EMUL_INFO_SUBREGION_CFG`](#emul_info_subregion_cfg) for per-subregion permissions.
Once EN is set, host access to this window through host_tl is always blocked in hardware.
Software can access it through the controller (core_tl and the FIFOs) if allowed by the subregion configuration.
Once EN is set, any access to the window that is not covered by an enabled subregion is denied.
Enabling this and locking it via [`EMUL_INFO_REGWEN`](#emul_info_regwen) is a precondition for using any subregions configured through [`EMUL_INFO_SUBREGION`](#emul_info_subregion) and [`EMUL_INFO_SUBREGION_CFG`](#emul_info_subregion_cfg) within this window.
- Reset default: `0x9000000`
- Reset mask: `0xfffffff`
- Register enable: [`EMUL_INFO_REGWEN`](#emul_info_regwen)

### Instances

| Name               | Offset   |
|:-------------------|:---------|
| EMUL_INFO_REGION_0 | 0xec     |
| EMUL_INFO_REGION_1 | 0xf0     |


### Fields

```wavejson
{"reg": [{"name": "BASE", "bits": 12, "attr": ["rw"], "rotate": 0}, {"name": "SIZE", "bits": 12, "attr": ["rw"], "rotate": 0}, {"name": "EN", "bits": 4, "attr": ["rw"], "rotate": 0}, {"bits": 4}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name                            |
|:------:|:------:|:-------:|:--------------------------------|
| 31:28  |        |         | Reserved                        |
| 27:24  |   rw   |   0x9   | [EN](#emul_info_region--en)     |
| 23:12  |   rw   |   0x0   | [SIZE](#emul_info_region--size) |
|  11:0  |   rw   |   0x0   | [BASE](#emul_info_region--base) |

### EMUL_INFO_REGION . EN
Window enabled.
If enabled, accesses to the window that are not covered by an enabled subregion are denied.
If two enabled windows overlap, the subregions of both windows are disabled and both windows are denied entirely.
If disabled, neither the window nor any of its subregions is matched against any incoming transaction.

### EMUL_INFO_REGION . SIZE
Region size, encoded as (number of pages - 1).

### EMUL_INFO_REGION . BASE
Region base page. Note the granularity is page, not byte or word.

## EMUL_INFO_SUBREGION_REGWEN
Emulated info subregion size registers configuration enable.
Independent from [`EMUL_INFO_SUBREGION_CFG_REGWEN.`](#emul_info_subregion_cfg_regwen)
A subregion's placement and its permissions can be locked separately.
A subregion is only considered once its placement is locked.
- Reset default: `0x1`
- Reset mask: `0x1`

### Instances

| Name                          | Offset   |
|:------------------------------|:---------|
| EMUL_INFO_SUBREGION_REGWEN_0  | 0xf4     |
| EMUL_INFO_SUBREGION_REGWEN_1  | 0xf8     |
| EMUL_INFO_SUBREGION_REGWEN_2  | 0xfc     |
| EMUL_INFO_SUBREGION_REGWEN_3  | 0x100    |
| EMUL_INFO_SUBREGION_REGWEN_4  | 0x104    |
| EMUL_INFO_SUBREGION_REGWEN_5  | 0x108    |
| EMUL_INFO_SUBREGION_REGWEN_6  | 0x10c    |
| EMUL_INFO_SUBREGION_REGWEN_7  | 0x110    |
| EMUL_INFO_SUBREGION_REGWEN_8  | 0x114    |
| EMUL_INFO_SUBREGION_REGWEN_9  | 0x118    |
| EMUL_INFO_SUBREGION_REGWEN_10 | 0x11c    |
| EMUL_INFO_SUBREGION_REGWEN_11 | 0x120    |
| EMUL_INFO_SUBREGION_REGWEN_12 | 0x124    |
| EMUL_INFO_SUBREGION_REGWEN_13 | 0x128    |
| EMUL_INFO_SUBREGION_REGWEN_14 | 0x12c    |
| EMUL_INFO_SUBREGION_REGWEN_15 | 0x130    |
| EMUL_INFO_SUBREGION_REGWEN_16 | 0x134    |
| EMUL_INFO_SUBREGION_REGWEN_17 | 0x138    |
| EMUL_INFO_SUBREGION_REGWEN_18 | 0x13c    |
| EMUL_INFO_SUBREGION_REGWEN_19 | 0x140    |
| EMUL_INFO_SUBREGION_REGWEN_20 | 0x144    |
| EMUL_INFO_SUBREGION_REGWEN_21 | 0x148    |
| EMUL_INFO_SUBREGION_REGWEN_22 | 0x14c    |
| EMUL_INFO_SUBREGION_REGWEN_23 | 0x150    |


### Fields

```wavejson
{"reg": [{"name": "REGION", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"bits": 31}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name                                          |
|:------:|:------:|:-------:|:----------------------------------------------|
|  31:1  |        |         | Reserved                                      |
|   0    |  rw0c  |   0x1   | [REGION](#emul_info_subregion_regwen--region) |

### EMUL_INFO_SUBREGION_REGWEN . REGION
Subregion write enable. Once set to 0, it can no longer be configured to 1.

| Value   | Name              | Description                                                                                                                                                                                                       |
|:--------|:------------------|:------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| 0x0     | Subregion locked  | Subregion size can no longer be configured until next reset. Locking this is one of the conditions for the subregion to become active. See [`EMUL_INFO_SUBREGION`](#emul_info_subregion) for the full conditions. |
| 0x1     | Subregion enabled | Subregion size can be configured.                                                                                                                                                                                 |


## EMUL_INFO_SUBREGION
Subregions are configured with TOR (top of range) addressing, but relative to the window's base.
A subregion's range runs from the prior subregion's TOP plus one up to its own TOP.
Configure subregions in increasing TOP order, locking each starting from the first subregion of its window.
A subregion is enabled once all of the following hold.
Its window is enabled via [`EMUL_INFO_REGION.EN`](#emul_info_region) and locked via [`EMUL_INFO_REGWEN.`](#emul_info_regwen)
Its own placement and that of every lower-indexed subregion of its window are locked via [`EMUL_INFO_SUBREGION_REGWEN`](#emul_info_subregion_regwen), i.e., the whole lock chain back to the first subregion of its window.
Its TOP does not exceed its window's SIZE.
Its window does not overlap any other enabled window.
- Reset default: `0x0`
- Reset mask: `0xff`
- Register enable: [`EMUL_INFO_SUBREGION_REGWEN`](#emul_info_subregion_regwen)

### Instances

| Name                   | Offset   |
|:-----------------------|:---------|
| EMUL_INFO_SUBREGION_0  | 0x154    |
| EMUL_INFO_SUBREGION_1  | 0x158    |
| EMUL_INFO_SUBREGION_2  | 0x15c    |
| EMUL_INFO_SUBREGION_3  | 0x160    |
| EMUL_INFO_SUBREGION_4  | 0x164    |
| EMUL_INFO_SUBREGION_5  | 0x168    |
| EMUL_INFO_SUBREGION_6  | 0x16c    |
| EMUL_INFO_SUBREGION_7  | 0x170    |
| EMUL_INFO_SUBREGION_8  | 0x174    |
| EMUL_INFO_SUBREGION_9  | 0x178    |
| EMUL_INFO_SUBREGION_10 | 0x17c    |
| EMUL_INFO_SUBREGION_11 | 0x180    |
| EMUL_INFO_SUBREGION_12 | 0x184    |
| EMUL_INFO_SUBREGION_13 | 0x188    |
| EMUL_INFO_SUBREGION_14 | 0x18c    |
| EMUL_INFO_SUBREGION_15 | 0x190    |
| EMUL_INFO_SUBREGION_16 | 0x194    |
| EMUL_INFO_SUBREGION_17 | 0x198    |
| EMUL_INFO_SUBREGION_18 | 0x19c    |
| EMUL_INFO_SUBREGION_19 | 0x1a0    |
| EMUL_INFO_SUBREGION_20 | 0x1a4    |
| EMUL_INFO_SUBREGION_21 | 0x1a8    |
| EMUL_INFO_SUBREGION_22 | 0x1ac    |
| EMUL_INFO_SUBREGION_23 | 0x1b0    |


### Fields

```wavejson
{"reg": [{"name": "TOP", "bits": 8, "attr": ["rw"], "rotate": 0}, {"bits": 24}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name   | Description                                                               |
|:------:|:------:|:-------:|:-------|:--------------------------------------------------------------------------|
|  31:8  |        |         |        | Reserved                                                                  |
|  7:0   |   rw   |   0x0   | TOP    | Subregion's last page, as an offset in pages from its window's base page. |

## EMUL_INFO_SUBREGION_CFG_REGWEN
Emulated info subregion permission registers configuration enable.
Independent from [`EMUL_INFO_SUBREGION_REGWEN.`](#emul_info_subregion_regwen)
A subregion's permissions and its placement can be locked separately.
- Reset default: `0x1`
- Reset mask: `0x1`

### Instances

| Name                              | Offset   |
|:----------------------------------|:---------|
| EMUL_INFO_SUBREGION_CFG_REGWEN_0  | 0x1b4    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_1  | 0x1b8    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_2  | 0x1bc    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_3  | 0x1c0    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_4  | 0x1c4    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_5  | 0x1c8    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_6  | 0x1cc    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_7  | 0x1d0    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_8  | 0x1d4    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_9  | 0x1d8    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_10 | 0x1dc    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_11 | 0x1e0    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_12 | 0x1e4    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_13 | 0x1e8    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_14 | 0x1ec    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_15 | 0x1f0    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_16 | 0x1f4    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_17 | 0x1f8    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_18 | 0x1fc    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_19 | 0x200    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_20 | 0x204    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_21 | 0x208    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_22 | 0x20c    |
| EMUL_INFO_SUBREGION_CFG_REGWEN_23 | 0x210    |


### Fields

```wavejson
{"reg": [{"name": "REGION", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"bits": 31}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name                                              |
|:------:|:------:|:-------:|:--------------------------------------------------|
|  31:1  |        |         | Reserved                                          |
|   0    |  rw0c  |   0x1   | [REGION](#emul_info_subregion_cfg_regwen--region) |

### EMUL_INFO_SUBREGION_CFG_REGWEN . REGION
Subregion write enable. Once set to 0, it can no longer be configured to 1.

| Value   | Name              | Description                                                         |
|:--------|:------------------|:--------------------------------------------------------------------|
| 0x0     | Subregion locked  | Subregion permissions can no longer be configured until next reset. |
| 0x1     | Subregion enabled | Subregion permissions can be configured.                            |


## EMUL_INFO_SUBREGION_CFG
Memory property configuration for an emulated info subregion.
There is no separate EN field.
Bits 3:0 are reserved, so RD_EN, WR_EN, SCRAMBLE_EN, and ECC_EN sit at the same bit positions as in [`MP_REGION_CFG`](#mp_region_cfg) and [`INFO_PAGE_CFG.`](#info_page_cfg)
See [`EMUL_INFO_SUBREGION`](#emul_info_subregion) for the full conditions under which a subregion is enabled.
All fields are MuBi4 values.
- Reset default: `0x99990`
- Reset mask: `0xffff0`
- Register enable: [`EMUL_INFO_SUBREGION_CFG_REGWEN`](#emul_info_subregion_cfg_regwen)

### Instances

| Name                       | Offset   |
|:---------------------------|:---------|
| EMUL_INFO_SUBREGION_CFG_0  | 0x214    |
| EMUL_INFO_SUBREGION_CFG_1  | 0x218    |
| EMUL_INFO_SUBREGION_CFG_2  | 0x21c    |
| EMUL_INFO_SUBREGION_CFG_3  | 0x220    |
| EMUL_INFO_SUBREGION_CFG_4  | 0x224    |
| EMUL_INFO_SUBREGION_CFG_5  | 0x228    |
| EMUL_INFO_SUBREGION_CFG_6  | 0x22c    |
| EMUL_INFO_SUBREGION_CFG_7  | 0x230    |
| EMUL_INFO_SUBREGION_CFG_8  | 0x234    |
| EMUL_INFO_SUBREGION_CFG_9  | 0x238    |
| EMUL_INFO_SUBREGION_CFG_10 | 0x23c    |
| EMUL_INFO_SUBREGION_CFG_11 | 0x240    |
| EMUL_INFO_SUBREGION_CFG_12 | 0x244    |
| EMUL_INFO_SUBREGION_CFG_13 | 0x248    |
| EMUL_INFO_SUBREGION_CFG_14 | 0x24c    |
| EMUL_INFO_SUBREGION_CFG_15 | 0x250    |
| EMUL_INFO_SUBREGION_CFG_16 | 0x254    |
| EMUL_INFO_SUBREGION_CFG_17 | 0x258    |
| EMUL_INFO_SUBREGION_CFG_18 | 0x25c    |
| EMUL_INFO_SUBREGION_CFG_19 | 0x260    |
| EMUL_INFO_SUBREGION_CFG_20 | 0x264    |
| EMUL_INFO_SUBREGION_CFG_21 | 0x268    |
| EMUL_INFO_SUBREGION_CFG_22 | 0x26c    |
| EMUL_INFO_SUBREGION_CFG_23 | 0x270    |


### Fields

```wavejson
{"reg": [{"bits": 4}, {"name": "RD_EN", "bits": 4, "attr": ["rw"], "rotate": 0}, {"name": "WR_EN", "bits": 4, "attr": ["rw"], "rotate": 0}, {"name": "SCRAMBLE_EN", "bits": 4, "attr": ["rw"], "rotate": -90}, {"name": "ECC_EN", "bits": 4, "attr": ["rw"], "rotate": 0}, {"bits": 12}], "config": {"lanes": 1, "fontsize": 10, "vspace": 130}}
```

|  Bits  |  Type  |  Reset  | Name        | Description                                                                                        |
|:------:|:------:|:-------:|:------------|:---------------------------------------------------------------------------------------------------|
| 31:20  |        |         |             | Reserved                                                                                           |
| 19:16  |   rw   |   0x9   | ECC_EN      | Subregion is ECC enabled (both integrity and reliability ECC).                                     |
| 15:12  |   rw   |   0x9   | SCRAMBLE_EN | Data in the subregion is scrambled. See [RRAM Scrambling](theory_of_operation.md#rram-scrambling). |
|  11:8  |   rw   |   0x9   | WR_EN       | Subregion can be written.                                                                          |
|  7:4   |   rw   |   0x9   | RD_EN       | Subregion can be read.                                                                             |
|  3:0   |        |         |             | Reserved                                                                                           |

## HW_INFO_CFG_OVERRIDE
HW interface info configuration rule overrides.
The hardwired rules apply to the info page accesses of the life cycle manager: the creator and owner seed reads during initialization and the RMA wipe of the creator, owner and isolated pages.
All fields are MuBi4 values.
- Offset: `0x274`
- Reset default: `0x99`
- Reset mask: `0xff`

### Fields

```wavejson
{"reg": [{"name": "SCRAMBLE_DIS", "bits": 4, "attr": ["rw"], "rotate": -90}, {"name": "ECC_DIS", "bits": 4, "attr": ["rw"], "rotate": -90}, {"bits": 24}], "config": {"lanes": 1, "fontsize": 10, "vspace": 140}}
```

|  Bits  |  Type  |  Reset  | Name                                                |
|:------:|:------:|:-------:|:----------------------------------------------------|
|  31:8  |        |         | Reserved                                            |
|  7:4   |   rw   |   0x9   | [ECC_DIS](#hw_info_cfg_override--ecc_dis)           |
|  3:0   |   rw   |   0x9   | [SCRAMBLE_DIS](#hw_info_cfg_override--scramble_dis) |

### HW_INFO_CFG_OVERRIDE . ECC_DIS
If this field is MuBi4True, ECC calculation and checks are disabled for the lcmgr info page.
If this field is MuBi4False, the use of ECC is controlled by the hardwired hardware info configuration rules.
This allows software to disable ECC checks if needed.

The behaviour is not specified when this field is not a valid MuBi4 value.

By default this field is MuBi4False.

### HW_INFO_CFG_OVERRIDE . SCRAMBLE_DIS
If this field is MuBi4True, scrambling is disabled for the lcmgr info page.
If this field is MuBi4False, scrambling is controlled by the hardwired hardware info configuration rules.
This allows software to disable scrambling if needed.

The behaviour is not specified when this field is not a valid MuBi4 value.

By default this field is MuBi4False.

## OP_STATUS
RRAM Operation Status
- Offset: `0x278`
- Reset default: `0x0`
- Reset mask: `0x3`

### Fields

```wavejson
{"reg": [{"name": "done", "bits": 1, "attr": ["rw"], "rotate": -90}, {"name": "err", "bits": 1, "attr": ["rw"], "rotate": -90}, {"bits": 30}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name   | Description                                                                                   |
|:------:|:------:|:-------:|:-------|:----------------------------------------------------------------------------------------------|
|  31:2  |        |         |        | Reserved                                                                                      |
|   1    |   rw   |   0x0   | err    | RRAM operation error. Set by HW, cleared by SW. See [`ERR_CODE`](#err_code) for more details. |
|   0    |   rw   |   0x0   | done   | RRAM operation done. Set by HW, cleared by SW                                                 |

## STATUS
RRAM Controller Status
- Offset: `0x27c`
- Reset default: `0xa`
- Reset mask: `0x3f`

### Fields

```wavejson
{"reg": [{"name": "rd_full", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "rd_empty", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "wr_full", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "wr_empty", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "init_done", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "keys_valid", "bits": 1, "attr": ["ro"], "rotate": -90}, {"bits": 26}], "config": {"lanes": 1, "fontsize": 10, "vspace": 120}}
```

|  Bits  |  Type  |  Reset  | Name       | Description                                       |
|:------:|:------:|:-------:|:-----------|:--------------------------------------------------|
|  31:6  |        |         |            | Reserved                                          |
|   5    |   ro   |   0x0   | keys_valid | RRAM controller scrambling keys are loaded        |
|   4    |   ro   |   0x0   | init_done  | RRAM controller is initilized                     |
|   3    |   ro   |   0x1   | wr_empty   | RRAM write FIFO empty, software must provide data |
|   2    |   ro   |   0x0   | wr_full    | RRAM write FIFO full                              |
|   1    |   ro   |   0x1   | rd_empty   | RRAM read FIFO empty                              |
|   0    |   ro   |   0x0   | rd_full    | RRAM read FIFO full, software must consume data   |

## ERR_CODE
RRAM error code register.
This register tabulates detailed error status of the RRAM.
This is separate from [`OP_STATUS`](#op_status), which is used to indicate the current state of the software initiated RRAM operation.

Note, all errors in this register are considered recoverable errors, i.e., errors that could have been generated by software.
- Offset: `0x280`
- Reset default: `0x0`
- Reset mask: `0xf`

### Fields

```wavejson
{"reg": [{"name": "op_err", "bits": 1, "attr": ["rw1c"], "rotate": -90}, {"name": "mp_err", "bits": 1, "attr": ["rw1c"], "rotate": -90}, {"name": "rd_err", "bits": 1, "attr": ["rw1c"], "rotate": -90}, {"name": "wr_err", "bits": 1, "attr": ["rw1c"], "rotate": -90}, {"bits": 28}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name                        |
|:------:|:------:|:-------:|:----------------------------|
|  31:4  |        |         | Reserved                    |
|   3    |  rw1c  |   0x0   | [wr_err](#err_code--wr_err) |
|   2    |  rw1c  |   0x0   | [rd_err](#err_code--rd_err) |
|   1    |  rw1c  |   0x0   | [mp_err](#err_code--mp_err) |
|   0    |  rw1c  |   0x0   | [op_err](#err_code--op_err) |

### ERR_CODE . wr_err
An RRAM write had an error.
This could be a write integrity error, see [`STD_FAULT_STATUS.`](#std_fault_status)
It could also be a failed store buffer or array write reported by the RRAM.
Such an error is only reported once the RRAM has written the store buffer to the array.
[`ERR_ADDR`](#err_addr) then points to the last word written to the store buffer.
This and [`OP_STATUS.ERR`](#op_status) are set when the software operation causing the error completes.

### ERR_CODE . rd_err
An RRAM read had an error.
This could be a reliability ECC error or integrity error encountered during a software issued controller read, see [`STD_FAULT_STATUS.`](#std_fault_status)
See [`ERR_ADDR`](#err_addr) for exact address.
This and [`OP_STATUS.ERR`](#op_status) are set when the software operation causing the error completes.

### ERR_CODE . mp_err
RRAM access has encountered an access permission error.
Please see [`ERR_ADDR`](#err_addr) for exact address.
This and [`OP_STATUS.ERR`](#op_status) are set when the software operation causing the error completes.

### ERR_CODE . op_err
Software has supplied an undefined operation.
See [`CONTROL.OP`](#control) for list of valid operations.
This error is also set if a software operation is started before the initialization has completed, see [`STATUS.INIT_DONE`](#status) and [`STATUS.KEYS_VALID`](#status), or while software access is disabled from the start of the RMA entry process.
It is also set for a write or Rewrite whose start address in [`ADDR`](#addr) is not aligned to an RRAM word, and for a write whose number of bus words ([`CONTROL.NUM`](#control) + 1) is not a multiple of 4.

## STD_FAULT_STATUS
This register tabulates standard fault status of the RRAM.

These represent errors that occur in the standard structures of the design.
For example fsm integrity, counter integrity and tlul integrity.
- Offset: `0x284`
- Reset default: `0x0`
- Reset mask: `0x1fff`

### Fields

```wavejson
{"reg": [{"name": "reg_intg_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "lcmgr_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "lcmgr_intg_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "otp_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "otp_intg_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "phy_wr_intg_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "phy_fifo_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "phy_fsm_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "phy_cnt_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "phy_arb_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "ctrl_fsm_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "ctrl_cnt_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "ctrl_fifo_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"bits": 19}], "config": {"lanes": 1, "fontsize": 10, "vspace": 170}}
```

|  Bits  |  Type  |  Reset  | Name            | Description                                                                                                                                                                              |
|:------:|:------:|:-------:|:----------------|:-----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| 31:13  |        |         |                 | Reserved                                                                                                                                                                                 |
|   12   |   ro   |   0x0   | ctrl_fifo_err   | RRAM controller write fifo has encountered an error.                                                                                                                                     |
|   11   |   ro   |   0x0   | ctrl_cnt_err    | RRAM controller read/write has encountered a count error.                                                                                                                                |
|   10   |   ro   |   0x0   | ctrl_fsm_err    | Any of the arbiter or rd/wr control FSMs have encountered a sparse encoding error.                                                                                                       |
|   9    |   ro   |   0x0   | phy_arb_err     | A RRAM phy arbiter has encountered an error.                                                                                                                                             |
|   8    |   ro   |   0x0   | phy_cnt_err     | A RRAM phy wr/read has encountered a count error.                                                                                                                                        |
|   7    |   ro   |   0x0   | phy_fsm_err     | A RRAM phy fsm has encountered a sparse encoding error.                                                                                                                                  |
|   6    |   ro   |   0x0   | phy_fifo_err    | A RRAM phy fifo has encountered a count error.                                                                                                                                           |
|   5    |   ro   |   0x0   | phy_wr_intg_err | The RRAM phy encountered a write data transmission integrity error.                                                                                                                      |
|   4    |   ro   |   0x0   | otp_intg_err    | The otp interface has encountered a transmission integrity error. This is an integrity error on the generated integrity during an OTP read.                                              |
|   3    |   ro   |   0x0   | otp_err         | The otp interface has encountered a fatal error. The error is either an FSM sparse encoding error or a count error.                                                                      |
|   2    |   ro   |   0x0   | lcmgr_intg_err  | The life cycle management interface has encountered a transmission integrity error. This is an integrity error on the generated integrity during a life cycle management interface read. |
|   1    |   ro   |   0x0   | lcmgr_err       | The life cycle management interface has encountered a fatal error. The error is either an FSM sparse encoding error or a count error.                                                    |
|   0    |   ro   |   0x0   | reg_intg_err    | The RRAM controller encountered a register integrity error.                                                                                                                              |

## FAULT_STATUS
This register tabulates customized fault status of the RRAM.

These are errors that are impossible to have been caused by software or unrecoverable in nature.

All errors except for multi-bit ECC errors ([`FAULT_STATUS.PHY_RELBL_ERR`](#fault_status)).
Once set, they remain set until reset.
- Offset: `0x288`
- Reset default: `0x0`
- Reset mask: `0x3fff`

### Fields

```wavejson
{"reg": [{"name": "lcmgr_op_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "lcmgr_mp_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "lcmgr_rd_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "lcmgr_wr_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "otp_op_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "otp_mp_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "otp_rd_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "otp_wr_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "seed_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "phy_relbl_err", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"name": "phy_rd_intg_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "phy_rd_ctrl_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "spurious_done", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "host_gnt_err", "bits": 1, "attr": ["ro"], "rotate": -90}, {"bits": 18}], "config": {"lanes": 1, "fontsize": 10, "vspace": 170}}
```

|  Bits  |  Type  |  Reset  | Name                                              |
|:------:|:------:|:-------:|:--------------------------------------------------|
| 31:14  |        |         | Reserved                                          |
|   13   |   ro   |   0x0   | [host_gnt_err](#fault_status--host_gnt_err)       |
|   12   |   ro   |   0x0   | [spurious_done](#fault_status--spurious_done)     |
|   11   |   ro   |   0x0   | [phy_rd_ctrl_err](#fault_status--phy_rd_ctrl_err) |
|   10   |   ro   |   0x0   | [phy_rd_intg_err](#fault_status--phy_rd_intg_err) |
|   9    |  rw0c  |   0x0   | [phy_relbl_err](#fault_status--phy_relbl_err)     |
|   8    |   ro   |   0x0   | [seed_err](#fault_status--seed_err)               |
|   7    |   ro   |   0x0   | [otp_wr_err](#fault_status--otp_wr_err)           |
|   6    |   ro   |   0x0   | [otp_rd_err](#fault_status--otp_rd_err)           |
|   5    |   ro   |   0x0   | [otp_mp_err](#fault_status--otp_mp_err)           |
|   4    |   ro   |   0x0   | [otp_op_err](#fault_status--otp_op_err)           |
|   3    |   ro   |   0x0   | [lcmgr_wr_err](#fault_status--lcmgr_wr_err)       |
|   2    |   ro   |   0x0   | [lcmgr_rd_err](#fault_status--lcmgr_rd_err)       |
|   1    |   ro   |   0x0   | [lcmgr_mp_err](#fault_status--lcmgr_mp_err)       |
|   0    |   ro   |   0x0   | [lcmgr_op_err](#fault_status--lcmgr_op_err)       |

### FAULT_STATUS . host_gnt_err
A host transaction was granted with illegal properties.

### FAULT_STATUS . spurious_done
The RRAM emitted an unexpected acknowledgement.

### FAULT_STATUS . phy_rd_ctrl_err
The RRAM phy detected one of the following errors:
- a mismatch of command request integrity and command response integrity.
- a spurious valid.
- a spurious rram read request.
- a read-buffer update, verify or hit in an illegal read-buffer state.
- an invalid encoding of a read-buffer state.

### FAULT_STATUS . phy_rd_intg_err
The RRAM phy encountered an integrity error. The shadow response was not identical to the original response.

### FAULT_STATUS . phy_relbl_err
The RRAM macro encountered a reliability ECC error that cannot be corrected.

Note that this error bit can be cleared to allow firmware to deal with multi-bit ECC errors during firmware selection and verification.
After passing this stage, it is recommended that firmware classifies the corresponding alert as fatal on the receiver end, i.e, inside the alert handler.
Clearing this bit does not revoke a local escalation it has already caused while [`DIS.LOCAL_ESC_RELBL_ERR`](#dis) was set.

### FAULT_STATUS . seed_err
The seed reading process encountered an unexpected error.

### FAULT_STATUS . otp_wr_err
The RRAM OTP interface encountered a write error.
This could be a write integrity error, see [`STD_FAULT_STATUS`](#std_fault_status) for more details.
It could also be a failed store buffer or array write reported by the RRAM.

### FAULT_STATUS . otp_rd_err
The RRAM OTP interface encountered a read error.
This could be a reliability ECC error or an integrity ECC error encountered during a read, see [`STD_FAULT_STATUS`](#std_fault_status) for more details.

### FAULT_STATUS . otp_mp_err
The RRAM OTP interface encountered a memory permission error.

### FAULT_STATUS . otp_op_err
The RRAM OTP interface has supplied an undefined operation.
See [`CONTROL.OP`](#control) for list of valid operations.

### FAULT_STATUS . lcmgr_wr_err
The RRAM life cycle management interface encountered a write error.
This could be a write integrity error, see [`STD_FAULT_STATUS`](#std_fault_status) for more details.
It could also be a failed store buffer or array write reported by the RRAM.

### FAULT_STATUS . lcmgr_rd_err
The RRAM life cycle management interface encountered a read error.
This could be a reliability ECC error or an integrity ECC error encountered during a read, see [`STD_FAULT_STATUS`](#std_fault_status) for more details.

### FAULT_STATUS . lcmgr_mp_err
The RRAM life cycle management interface encountered a memory permission error.

### FAULT_STATUS . lcmgr_op_err
The RRAM life cycle management interface has supplied an undefined operation.
See [`CONTROL.OP`](#control) for list of valid operations.

## ERR_ADDR
This register is set whenever a software operation ends with [`ERR_CODE.MP_ERR`](#err_code), [`ERR_CODE.RD_ERR`](#err_code) or [`ERR_CODE.WR_ERR.`](#err_code)
It contains the address of the first word to cause an error for the operation.
- Offset: `0x28c`
- Reset default: `0x0`
- Reset mask: `0x1fffff`

### Fields

```wavejson
{"reg": [{"name": "ERR_ADDR", "bits": 21, "attr": ["ro"], "rotate": 0}, {"bits": 11}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name     | Description   |
|:------:|:------:|:-------:|:---------|:--------------|
| 31:21  |        |         |          | Reserved      |
|  20:0  |   ro   |   0x0   | ERR_ADDR |               |

## CORR1_ERR_CNT
Count of correctable single-bit ECC errors
- Offset: `0x290`
- Reset default: `0x0`
- Reset mask: `0xff`

### Fields

```wavejson
{"reg": [{"name": "val", "bits": 8, "attr": ["rw"], "rotate": 0}, {"bits": 24}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name   | Description                             |
|:------:|:------:|:-------:|:-------|:----------------------------------------|
|  31:8  |        |         |        | Reserved                                |
|  7:0   |   rw   |   0x0   | val    | This count will not wrap when saturated |

## CORR2_ERR_CNT
Count of correctable double-bit ECC errors
- Offset: `0x294`
- Reset default: `0x0`
- Reset mask: `0xff`

### Fields

```wavejson
{"reg": [{"name": "val", "bits": 8, "attr": ["rw"], "rotate": 0}, {"bits": 24}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name   | Description                             |
|:------:|:------:|:-------:|:-------|:----------------------------------------|
|  31:8  |        |         |        | Reserved                                |
|  7:0   |   rw   |   0x0   | val    | This count will not wrap when saturated |

## CORR1_ERR_LOC
Last address that was corrected by the ECC decoder with a single-bit error
- Offset: `0x298`
- Reset default: `0x0`
- Reset mask: `0x11fffff`

### Fields

```wavejson
{"reg": [{"name": "addr", "bits": 21, "attr": ["ro"], "rotate": 0}, {"bits": 3}, {"name": "part", "bits": 1, "attr": ["ro"], "rotate": -90}, {"bits": 7}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name   | Description              |
|:------:|:------:|:-------:|:-------|:-------------------------|
| 31:25  |        |         |        | Reserved                 |
|   24   |   ro   |   0x0   | part   | Last corrected partition |
| 23:21  |        |         |        | Reserved                 |
|  20:0  |   ro   |   0x0   | addr   | Last corrected address   |

## CORR2_ERR_LOC
Last address that was corrected by the ECC decoder with a double-bit error
- Offset: `0x29c`
- Reset default: `0x0`
- Reset mask: `0x11fffff`

### Fields

```wavejson
{"reg": [{"name": "addr", "bits": 21, "attr": ["ro"], "rotate": 0}, {"bits": 3}, {"name": "part", "bits": 1, "attr": ["ro"], "rotate": -90}, {"bits": 7}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name   | Description              |
|:------:|:------:|:-------:|:-------|:-------------------------|
| 31:25  |        |         |        | Reserved                 |
|   24   |   ro   |   0x0   | part   | Last corrected partition |
| 23:21  |        |         |        | Reserved                 |
|  20:0  |   ro   |   0x0   | addr   | Last corrected address   |

## PHY_STATUS
RRAM Phy Status
- Offset: `0x2a0`
- Reset default: `0x0`
- Reset mask: `0x3`

### Fields

```wavejson
{"reg": [{"name": "wr_busy", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "init_done", "bits": 1, "attr": ["ro"], "rotate": -90}, {"bits": 30}], "config": {"lanes": 1, "fontsize": 10, "vspace": 110}}
```

|  Bits  |  Type  |  Reset  | Name      | Description                              |
|:------:|:------:|:-------:|:----------|:-----------------------------------------|
|  31:2  |        |         |           | Reserved                                 |
|   1    |   ro   |   0x0   | init_done | RRAM phy is initialized (including RRAM) |
|   0    |   ro   |   0x0   | wr_busy   | RRAM phy is currently writing to RRAM    |

## SCRATCH
RRAM controller scratch register.
It has no hardware function and can be used by software, e.g. for a basic register access check.
- Offset: `0x2a4`
- Reset default: `0x0`
- Reset mask: `0xffffffff`

### Fields

```wavejson
{"reg": [{"name": "data", "bits": 32, "attr": ["rw"], "rotate": 0}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name   | Description                      |
|:------:|:------:|:-------:|:-------|:---------------------------------|
|  31:0  |   rw   |   0x0   | data   | RRAM controller scratch register |

## FIFO_LVL
Programmable depth where FIFOs should generate interrupts
- Offset: `0x2a8`
- Reset default: `0xf0f`
- Reset mask: `0x1f1f`

### Fields

```wavejson
{"reg": [{"name": "WR", "bits": 5, "attr": ["rw"], "rotate": 0}, {"bits": 3}, {"name": "RD", "bits": 5, "attr": ["rw"], "rotate": 0}, {"bits": 19}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name                |
|:------:|:------:|:-------:|:--------------------|
| 31:13  |        |         | Reserved            |
|  12:8  |   rw   |   0xf   | [RD](#fifo_lvl--rd) |
|  7:5   |        |         | Reserved            |
|  4:0   |   rw   |   0xf   | [WR](#fifo_lvl--wr) |

### FIFO_LVL . RD
When the read FIFO fills to this level, trigger an interrupt.
Default value is set such that interrupt does not trigger at reset.

### FIFO_LVL . WR
When the write FIFO drains to this level, trigger an interrupt.
The wr_lvl interrupt is a status interrupt that stays asserted while the write FIFO level is at or below this value.
Since the write FIFO is empty after reset, [`INTR_STATE.WR_LVL`](#intr_state) is set from reset for any value of this field.
The interrupt only reaches the processor if it is enabled in [`INTR_ENABLE.`](#intr_enable)

## FIFO_CLR
Clears RRAM controller FIFOs
- Offset: `0x2ac`
- Reset default: `0x0`
- Reset mask: `0x3`

### Fields

```wavejson
{"reg": [{"name": "WR", "bits": 1, "attr": ["wo"], "rotate": -90}, {"name": "RD", "bits": 1, "attr": ["wo"], "rotate": -90}, {"bits": 30}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name   | Description                                                                         |
|:------:|:------:|:-------:|:-------|:------------------------------------------------------------------------------------|
|  31:2  |        |         |        | Reserved                                                                            |
|   1    |   wo   |   0x0   | RD     | Writing 1 clears the content of the controller read FIFO. Writing 0 has no effect.  |
|   0    |   wo   |   0x0   | WR     | Writing 1 clears the content of the controller write FIFO. Writing 0 has no effect. |

## CURR_FIFO_LVL
Current write and read fifo level
- Offset: `0x2b0`
- Reset default: `0x0`
- Reset mask: `0x1f1f`

### Fields

```wavejson
{"reg": [{"name": "WR", "bits": 5, "attr": ["ro"], "rotate": 0}, {"bits": 3}, {"name": "RD", "bits": 5, "attr": ["ro"], "rotate": 0}, {"bits": 19}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name   | Description               |
|:------:|:------:|:-------:|:-------|:--------------------------|
| 31:13  |        |         |        | Reserved                  |
|  12:8  |   ro   |   0x0   | RD     | Current read fifo level.  |
|  7:5   |        |         |        | Reserved                  |
|  4:0   |   ro   |   0x0   | WR     | Current write fifo level. |

## wr_fifo
RRAM write FIFO.

The FIFO is 4 entries of 4B words. This FIFO can only be programmed by software after a write operation has been initiated via the [`CONTROL`](#control) register.
Writes while no software operation is in progress complete without an error response and the data is discarded.
This ensures accidental programming of the write FIFO cannot lock up the system.

- Word Aligned Offset Range: `0x2b4`to`0x2b4`
- Size (words): `1`
- Access: `wo`
- Byte writes are *not* supported.

## rd_fifo
RRAM read FIFO.

The FIFO is 16 entries of 4B words.

- Word Aligned Offset Range: `0x2b8`to`0x2b8`
- Size (words): `1`
- Access: `ro`
- Byte writes are *not* supported.


<!-- END CMDGEN -->
