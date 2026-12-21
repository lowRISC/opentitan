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
  -inst $dut \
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

# Generate the functional coverage report for tracking. Reporting by type counts each covergroup
# once, whether or not it sets option.per_instance.
report -summary \
  -type \
  -all \
  -metrics covergroup \
  -source off \
  -out $cov_report_dir/cov_report_cg.txt

# Take the covergroup coverage of the text report from the functional coverage report, as VCS does
# for its GROUP score. An instance report only sees the covergroups that set option.per_instance.
# Clear the last column (CoverGroup) of the DUT row, whose covergroups have a type row too, then
# add one row per covergroup type with the same columns.
proc read_lines {path} {
  set fd [open $path r]
  set lines [split [read -nonewline $fd] "\n"]
  close $fd
  return $lines
}

set text ""
set num_metrics 0
foreach line [read_lines $cov_report_dir/cov_report.txt] {
  if {[regexp {^name\s} $line]} {
    set num_metrics [regexp -all {Covered} $line]
  } elseif {$num_metrics > 0 && ![regexp {^-*$} $line]} {
    regsub {\S+%\s+\(\S+\)\s*$} $line {n/a} line
  }
  append text $line "\n"
}
foreach line [read_lines $cov_report_dir/cov_report_cg.txt] {
  if {[regexp {^(.*?)[0-9.]+%\s+([0-9.]+%\s+\([0-9]+/[0-9]+\))\s*$} $line -> name covered]} {
    append text [format "%-40s " [string trim $name]]
    for {set i 1} {$i < $num_metrics} {incr i} {
      append text [format "%-20s " n/a]
    }
    append text $covered "\n"
  }
}

# The puts command of IMC prints to the console whatever the channel, so write with cat.
exec cat << $text > $cov_report_dir/cov_report.txt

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
