# Programmer's Guide

Each available alert has a corresponding fatality configuration.
If an alert event is set to 1 in [`FATAL_ALERT_EN`](registers.md#fatal_alert_en), `sensor control` treats it as a fatal event instead of a recoverable event.
Fatal events are not acknowledged, and continuously send alert events in the system until some kind of escalation is seen.

## Temperature warnings

The interrupt `ast_status_change` reports that a temperature warning or the init status of the `analog sensor top` has changed, but not which one or in which direction.
The interrupt handler must first clear the interrupt and then read the present levels from [`STATUS`](registers.md#status).
In this order, a change that happens after the read raises the interrupt again.
The handler can compare the levels with the ones it has read before to find out what has changed.

The `analog sensor top` finishes its initialization after reset, which raises this interrupt as well.
Software should therefore clear the interrupt before it enables it, and then read [`STATUS`](registers.md#status) once, since a warning can already be active at this point.

The interrupt is raised once per change and not for as long as a warning is active.
If a warning still changes too often, software can disable the interrupt for some time and read [`STATUS`](registers.md#status) again when it enables it.

## Device Interface Functions (DIFs)

- [Device Interface Functions](../../../../../sw/device/lib/dif/dif_sensor_ctrl.h)
