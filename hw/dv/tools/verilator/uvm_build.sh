#!/usr/bin/env bash
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# Verilator build of a UVM bench for dvsim (see dvsim/verilator.hjson); C sources are compiled as C.
# Own options: --flist, --out, --uvm and --top (once per top, bound into --top-module). All others
# go to Verilator.
set -euo pipefail

this_dir=$(cd "$(dirname "$0")" && pwd)
flist="" out="" uvm="" tops=() vargs=() cflags=() tb="" jobs=1
while [ $# -gt 0 ]; do
  case $1 in
    --flist) flist=$2; shift 2 ;;
    --out) out=$2; shift 2 ;;
    --uvm) uvm=$2; shift 2 ;;
    --top) tops+=("$2"); shift 2 ;;
    --build-jobs) jobs=$2; vargs+=(--output-groups "$2"); shift 2 ;;
    --top-module) tb=$2; vargs+=("$1" "$2"); shift 2 ;;
    -CFLAGS) [[ $2 == -std=* ]] || cflags+=("$2"); vargs+=("$1" "$2"); shift 2 ;;
    -LDFLAGS) vargs+=("$1" "$2"); shift 2 ;;
    # Xcelium-style C and link options of shared build modes.
    -I*) cflags+=("$1"); vargs+=(-CFLAGS "$1"); shift ;;
    -L/*|-l[a-z]*) [ "$1" = -lint-only ] && vargs+=("$1") || vargs+=(-LDFLAGS "$1"); shift ;;
    -Wld,*) w=${1#-Wld,}; vargs+=(-LDFLAGS "-Wl,${w//-Xlinker,/}"); shift ;;
    *) vargs+=("$1"); shift ;;
  esac
done
[ -n "$flist" ] && [ -n "$out" ] && [ -n "$uvm" ] && [ -n "$tb" ] || {
  echo "uvm_build.sh: --flist, --out, --uvm and --top-module are required" >&2; exit 1; }

root=$(verilator --getenv VERILATOR_ROOT)
mkdir -p "$out/cobj"
# FuseSoC lists paths relative to their own directory.
fdir=$(cd "$(dirname "$flist")" && pwd)
sed -E "s#^(\+incdir\+)?([^-+/])#\1$fdir/\2#" "$flist" > "$out/all.f"
incs=()
while read -r d; do incs+=("-I$d"); done < <(sed -n "s/^+incdir+//p" "$out/all.f")
objs=()
while read -r f; do
  o="$out/cobj/${#objs[@]}_$(basename "${f%.c}").o"
  gcc -O2 -fPIC -I"$root/include" -I"$root/include/vltstd" "${incs[@]}" "${cflags[@]}" \
    -c "$f" -o "$o"
  objs+=("$o")
done < <(grep -E "\.c$" "$out/all.f")
# A bind applies under Verilator even when its module is not elaborated. So a file that only holds a
# bind module, named like the file, is left out unless that module is a top.
only_module() {  # file, module: the file holds only this module, comments and macros
  local text
  text=$(sed -E -e '/^ *`define\>/{' -e ':a' -e '/\\$/{N;ba' -e '}' -e 'd' -e '}' \
    -e 's#//.*##' "$1" | tr "\n" " ")
  [ "$(grep -ow module <<< "$text" | wc -l)" = 1 ] &&
    [[ $(sed -E "s/^ *module +$2\>.*\<endmodule( *: *$2)? *$//" <<< "$text") != *[^\ ]* ]]
}
grep -vE "\.c$" "$out/all.f" | while read -r l; do
  m=$(basename -- "$l" .sv)
  if [[ $m == *_bind && " ${tops[*]} " != *" $m "* ]] && only_module "$l" "$m"; then
    echo "uvm_build.sh: not bound, $m is not a top" >&2
  else
    echo "$l"
  fi
done > "$out/verilator.f"

for t in "${tops[@]}"; do
  [ "$t" = "$tb" ] || echo "bind $tb $t u_$t();"
done > "$out/binds.sv"

# uvm_hdl_* needs public design signals. --public-flat-rw would also cover class members, and a
# member such as clone then clashes with a method that Verilator generates.
{
  echo "\`verilator_config"
  name='^ *(module|interface) +((automatic|static) +)?([A-Za-z_][A-Za-z0-9_]*).*'
  grep -v "^[+-]" "$out/verilator.f" |
    xargs sed -nE "s/$name/public_flat_rw -module \"\4\" -var \"*\"/p" | sort -u
} > "$out/public.vlt"

# DT_RPATH keeps the linked runtime libraries ahead of LD_LIBRARY_PATH in a dvsim tool environment.
verilator --main --exe --timing --Mdir "$out" -o "V$tb" \
  +incdir+"$uvm/src" "$this_dir/uvm_compat.svh" "$uvm/src/uvm_pkg.sv" \
  "$out/public.vlt" -f "$out/verilator.f" "$out/binds.sv" "${vargs[@]}" "${objs[@]}" \
  "$this_dir/uvm_dpi_verilator.cc" -CFLAGS "${incs[*]} -I$uvm/src/dpi -I$this_dir" \
  -LDFLAGS -Wl,--disable-new-dtags

# Verilator has exited before the C++ compile. VERILATOR_UVM_CXX picks a compiler, such as clang++
# for large benches.
mk=()
[ -n "${VERILATOR_UVM_CXX:-}" ] &&
  mk=(CXX="$VERILATOR_UVM_CXX" LINK="$VERILATOR_UVM_CXX"
      CFG_CXXFLAGS_STD=-std=c++20 CFG_CXXFLAGS_COROUTINES=)
exec make -C "$out" -f "V$tb.mk" -j "$jobs" "${mk[@]}" "V$tb"
