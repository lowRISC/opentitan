#!/bin/bash
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Runs a Bazel build of a bitstream and prints the progress of its Vivado runs meanwhile.
# Bazel only prints the output of an action once the action has finished.
# Vivado writes its run logs into the Bazel sandbox, so this script reads them from there.
# Every two minutes it prints the steps that finished, with their elapsed times and the router's timing summaries.
# The elapsed times count from the start of each Vivado command, such as place_design.
# It also copies the logs out of the sandbox, which Bazel deletes when the build is stopped.
# Each batch starts with a line on the host load and the CPU and memory use of the runner.

set -u

usage_string="
Usage: vivado-progress.sh <log-dir> <command>...

    log-dir  A directory to copy the Vivado run logs to.
    command  The Bazel build command, such as ./bazelisk.sh build <target>.
"

if [ $# -lt 2 ]; then
  echo >&2 "ERROR: Unexpected number of arguments"
  echo >&2 "${usage_string}"
  exit 1
fi

log_dir="$1"
shift

# Vivado prints the time of a phase on the line after its checksum.
read -r -d '' progress_awk <<'EOF'
/^(Finished [A-Z].*|[a-z_]+_design): Time/ {
  step = $0
  sub(/ ?: Time.*/, "", step)
  match($0, /elapsed = [0-9:]+/)
  printf "%-55s %s\n", step, substr($0, RSTART + 10, RLENGTH - 10)
  next
}
/^Phase [0-9]+ [A-Z].*\| Checksum/ {
  phase = $0
  sub(/ \| Checksum.*/, "", phase)
  next
}
/^Time \(s\):.*elapsed/ && phase != "" {
  match($0, /elapsed = [0-9:]+/)
  printf "  %-53s %s\n", phase, substr($0, RSTART + 10, RLENGTH - 10)
  phase = ""
  next
}
/WNS=/ {
  summary = $0
  sub(/.*\| WNS/, "WNS", summary)
  printf "    %s\n", summary
}
EOF

output_base="$(./bazelisk.sh info output_base)" || exit
shopt -s nullglob
declare -A printed

print_progress() {
  for log in "${output_base}"/sandbox/*/*/execroot/_main/bazel-out/*/bin/hw/bitstream/vivado/build.*/*/synth-vivado/*.runs/*/runme.log; do
    run="$(basename "$(dirname "${log}")")"
    mkdir -p "${log_dir}/${run}"
    cp "${log}" "${log_dir}/${run}/runme.log" || continue
    # The whole log is filtered each time, so a phase and its time are never split.
    mapfile -t lines < <(awk "${progress_awk}" "${log_dir}/${run}/runme.log")
    for line in "${lines[@]:${printed[${run}]:-0}}"; do
      echo "[$(date -u +%H:%M:%S) ${run}] ${line}"
    done
    printed[${run}]=${#lines[@]}
  done
}

# The CI runners are containers, so the CPU and memory limits come from their cgroup.
# The load average is that of the whole host, which shows other jobs that share it.
cgroup=/sys/fs/cgroup
throttled_last=""

print_system() {
  local load1 load5 load15 cpus quota period used total throttled pressure resource
  read -r load1 load5 load15 _ < /proc/loadavg
  cpus="$(nproc) CPUs"
  if read -r quota period 2>/dev/null < "${cgroup}/cpu.max" && [ "${quota}" != max ]; then
    cpus="$(awk -v q="${quota}" -v p="${period}" 'BEGIN { printf "%.1f", q / p }') CPUs"
  fi
  used="$(awk '/^MemTotal:/ { t = $2 } /^MemAvailable:/ { a = $2 } END { print (t - a) * 1024 }' /proc/meminfo)"
  total="$(awk '/^MemTotal:/ { print $2 * 1024 }' /proc/meminfo)"
  if [ -r "${cgroup}/memory.current" ]; then
    used="$(< "${cgroup}/memory.current")"
    if [ "$(< "${cgroup}/memory.max")" != max ]; then
      total="$(< "${cgroup}/memory.max")"
    fi
  fi
  # The CPU limit is enforced per period of cpu.max, so this counts the periods in which the runner was throttled.
  # throttled_usec adds up the throttled time of every CPU, so it can exceed the wall-clock time.
  throttled="$(awk '/^nr_periods / { p = $2 } /^nr_throttled / { print p, $2 }' \
    "${cgroup}/cpu.stat" 2>/dev/null)"
  # The share of the last minute in which some tasks waited for the resource.
  pressure=""
  for resource in cpu memory io; do
    if [ -r "${cgroup}/${resource}.pressure" ]; then
      pressure+=" ${resource} $(awk '/^some/ { sub(/avg10=.* avg60=/, ""); print $2 "%" }' "${cgroup}/${resource}.pressure")"
    fi
  done
  echo -n "[$(date -u +%H:%M:%S) system] host load ${load1} ${load5} ${load15}, ${cpus}"
  awk -v u="${used}" -v t="${total}" 'BEGIN { printf ", memory %.1f of %.1f GiB", u / 2^30, t / 2^30 }'
  if [ -n "${throttled}" ] && [ -n "${throttled_last}" ]; then
    awk -v n="${throttled}" -v l="${throttled_last}" 'BEGIN {
      split(n, a, " "); split(l, b, " ")
      if (a[1] > b[1]) printf ", throttled %.0f%% of periods", 100 * (a[2] - b[2]) / (a[1] - b[1])
    }'
  fi
  if [ -n "${pressure}" ]; then
    echo -n ", pressure${pressure}"
  fi
  echo
  throttled_last="${throttled}"
}

"$@" &
build_pid=$!
SECONDS=0
while kill -0 "${build_pid}" 2>/dev/null; do
  sleep 10
  if [ "${SECONDS}" -ge 120 ]; then
    print_system
    print_progress
    SECONDS=0
  fi
done
wait "${build_pid}"
