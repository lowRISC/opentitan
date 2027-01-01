# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Generate reports for the merged coverage in HTML and text format.
#
# This file is passed to IMC using the -exec switch. Ensure that the merged coverage database, the
# exclusion script and the coverage refinement files are passed to the IMC invocation using the
# -load, -init and -load_refinement switches respectively (whichever ones are applicable).

# Generate "detachable" reports that work despite browser Cross-Origin Request Security protection.
# They have the downside that you have to select the .report file yourself in-browser.
config reports.detachable_report_data -set true

# Set the output directory for the reports database using the env var 'cov_report_dir'.
# The supplied env var may have quotes or spaces that needs to be trimmed.
set cov_report_dir [string trim $::env(cov_report_dir) " \"'"]

# Set the input merged coverage database directory using the env var 'cov_merge_db_dir'.
# The supplied env var may have quotes or spaces that needs to be trimmed.
set cov_merge_db_dir [string trim $::env(cov_merge_db_dir) " \"'"]

# Set the DUT name.
set dut [string trim $::env(DUT_TOP)]
set dut_uc [string toupper $dut]

# Generate the text report (summary is sufficient).
report -summary \
  -inst uvm_pkg $dut \
  -metrics all \
  -all \
  -cumulative on \
  -local off \
  -grading covered \
  -out $cov_report_dir/cov_report.txt

# Generate a detailed exclusion report
#
# This is the only place the attribution appears. The HTML report below passes -exclComments as
# well, but the exported report_data carries the rule kind and nothing else, so the report here is
# what makes the attribution available. The comment is what tells a UNR exclusion apart from a hand
# written one, since IMC records both as ordinary refinement rules.
# This information is useful to better understand what the tool or the user has excluded and the
# reasons.
report -detail \
  -inst $dut \
  -metrics all \
  -excludes \
  -exclComments \
  -out $cov_report_dir/cov_excl_report.txt

# Generate the functional coverage report for tracking.
report -summary \
  -type \
  -all \
  -metrics covergroup \
  -source off \
  -out $cov_report_dir/cov_report_cg.txt

# The text report counts the covergroup instances found in the uvm_pkg and DUT instance trees, each
# on its own. The other covergroups, such as those that do not set option.per_instance, only have
# type coverage. Add a row to the text report for each covergroup type with no instance in these
# trees, matching the two detail reports below on the line that declares the covergroup.
set cg_inst_report $cov_report_dir/cov_report_cg_inst.txt
set cg_type_report $cov_report_dir/cov_report_cg_type.txt

report -detail \
  -inst uvm_pkg... $dut... \
  -all \
  -metrics covergroup \
  -source off \
  -out $cg_inst_report

report -detail \
  -type \
  -all \
  -metrics covergroup \
  -source off \
  -out $cg_type_report

proc read_lines {path} {
  set fd [open $path r]
  set lines [split [read -nonewline $fd] "\n"]
  close $fd
  return $lines
}

# Return the covergroups of a detail report as a list of {key type name covered}, where key is the
# declaring line and file, and covered is empty when no bin is left. IMC writes no report when there
# are no covergroups.
proc read_covergroups {path} {
  set cgs {}
  if {![file exists $path]} {
    return $cgs
  }
  set type ""
  set file ""
  set in_table 0
  foreach line [read_lines $path] {
    if {[regexp {^(Instance|Type) name: } $line]} {
      regexp {^Type name: (\S+)} $line -> type
      set in_table 0
    } elseif {[regexp {^File name: (.*)$} $line -> file_path]} {
      set file [file tail [string trim $file_path]]
    } elseif {[regexp {^-+$} $line]} {
      set in_table 1
    } elseif {$in_table && [regexp {^([^|\s]\S*)\s.*\s([0-9]+)( \(([^()]+)\))?\s*$} $line -> \
                              name decl_line -> decl_file]} {
      if {$decl_file eq ""} {
        set decl_file $file
      }
      set covered ""
      regexp {%,\s+([0-9.]+%\s+\([0-9]+/[0-9]+\))} $line -> covered
      lappend cgs [list "$decl_line $decl_file" $type $name $covered]
    }
  }
  return $cgs
}

foreach cg [read_covergroups $cg_inst_report] {
  set has_inst([lindex $cg 0]) 1
}

set num_metrics 0
foreach line [read_lines $cov_report_dir/cov_report.txt] {
  if {[regexp {^name\s} $line]} {
    set num_metrics [regexp -all {Covered} $line]
  }
}

set rows ""
foreach cg [read_covergroups $cg_type_report] {
  foreach {key type name covered} $cg break
  if {$covered ne "" && ![info exists has_inst($key)]} {
    append rows [format "%-40s " ${type}::$name]
    for {set i 1} {$i < $num_metrics} {incr i} {
      append rows [format "%-20s " n/a]
    }
    append rows $covered "\n"
  }
}

# The puts command of IMC prints to the console whatever the channel, so write with cat.
if {$rows ne ""} {
  exec cat << $rows >> $cov_report_dir/cov_report.txt
}
file delete $cg_inst_report $cg_type_report

# Generate the HTML reports.
report_metrics \
  -out $cov_report_dir \
  -overwrite \
  -title $dut_uc \
  -detail \
  -metrics all \
  -kind aggregate \
  -source on \
  -exclComments \
  -assertionStatus \
  -allAssertionCounters \
  -all

# rank the test runs
rank -runfile $cov_merge_db_dir/runs.txt -html -out_html $cov_report_dir/grading -overwrite
