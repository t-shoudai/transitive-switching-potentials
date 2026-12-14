#!/bin/sh
# Run every check of the verification (verify/) and of the second implementations (crosscheck/).
# Each check writes its output or skip reason to OUTDIR (default: output/ next to this script).
# Usage: DRAT_TRIM=/path/to/drat-trim [CAKE_LPR=/path/to/cake_lpr] sh run_all.sh [--strict] [--] [OUTDIR]
set -u
export PYTHONDONTWRITEBYTECODE=1
# Several checks use Python assertions.
unset PYTHONOPTIMIZE

fail() {
  printf '%s\n' "$1" >&2
  exit 1
}

usage='Usage: sh run_all.sh [--strict] [--] [OUTDIR]'
strict=0
if [ "${1-}" = --strict ]; then
  strict=1
  shift
fi
case "${1-}" in
  --) shift ;;
  -*) fail "$usage" ;;
esac
[ "$#" -le 1 ] || fail "$usage"

if [ "${CAKE_LPR+x}" = x ]; then
  if [ ! -f "$CAKE_LPR" ] || [ ! -x "$CAKE_LPR" ]; then
    printf 'CAKE_LPR must name an executable file: "%s"\n' "$CAKE_LPR" >&2
    exit 1
  fi
else
  CAKE_LPR=$(command -v cake_lpr || true)
fi
case "$CAKE_LPR" in
  ''|/*) ;;
  *) CAKE_LPR="$PWD/$CAKE_LPR" ;;
esac
if [ "${DRAT_TRIM+x}" = x ]; then
  [ -f "$DRAT_TRIM" ] && [ -x "$DRAT_TRIM" ] || fail "DRAT_TRIM must name an executable file: $DRAT_TRIM"
  case "$DRAT_TRIM" in
    /*) ;;
    *) DRAT_TRIM="$PWD/$DRAT_TRIM" ;;
  esac
  export DRAT_TRIM
fi
HERE=$(CDPATH= cd "$(dirname "$0")" && pwd) || fail 'Cannot locate the directory containing run_all.sh'
OUT=${1:-"$HERE/output"}
case "$OUT" in
  /*) ;;
  *) OUT="$PWD/$OUT" ;;
esac
mkdir -p "$OUT" || fail "Cannot create output directory: $OUT"

status=0
passed=0
skipped=0
run() {
  label=$1; shift
  start=$(date +%s) || fail 'Cannot read the start time'
  if "$@" > "$OUT/$label.txt" 2>&1; then
    res=PASSED
    passed=$((passed + 1))
  else
    res=FAILED
    status=1
  fi
  end=$(date +%s) || fail 'Cannot read the end time'
  printf '%-34s %s  (%s s)\n' "$label" "$res" "$((end - start))"
}
skip() {
  label=$1; reason=$2
  printf '%s\n' "$reason" > "$OUT/$label.txt" || fail "Cannot write skip log: $label"
  printf '%-34s %s\n' "$label" "$reason"
  skipped=$((skipped + 1))
}

cd "$HERE/verify" || fail "Cannot enter verification directory: $HERE/verify"
run verify_check_monoid       python3 check_monoid.py
run verify_check_relations    python3 check_relations.py
run verify_check_thresholds   python3 check_thresholds.py
run verify_check_windows      python3 check_windows.py
run verify_check_formula      python3 check_formula.py
run verify_check_drat         python3 check_proofs.py
run verify_check_small_systems python3 check_small_systems.py
# Skip this check if no checker was specified or found on the PATH.
if [ -n "$CAKE_LPR" ]; then
  run verify_check_proofs_cake_lpr env CAKE_LPR="$CAKE_LPR" python3 check_proofs.py --lrat
else
  skip verify_check_proofs_cake_lpr 'SKIPPED (no cake_lpr; set CAKE_LPR)'
fi
cd "$HERE/crosscheck" || fail "Cannot enter cross-check directory: $HERE/crosscheck"
run crosscheck_clauses        python3 check_clauses.py
run crosscheck_gadgets        python3 test_gadgets.py
# The probe uses status 77 only when the shared library cannot be loaded.
z3_check=crosscheck_z3
if python3 -c '
import ctypes
import ctypes.util
import sys

library = ctypes.util.find_library("z3") or "libz3.so.4"
try:
    ctypes.CDLL(library)
except OSError:
    sys.exit(77)
' > "$OUT/$z3_check.txt" 2>&1; then
  run "$z3_check" python3 other_model.py
else
  case $? in
    77) skip "$z3_check" 'SKIPPED (cannot load Z3 shared library)' ;;
    *)
      printf '%-34s %s\n' "$z3_check" 'FAILED (Z3 dependency probe)'
      status=1
      ;;
  esac
fi

if [ "$status" -ne 0 ]; then
  echo 'SOME CHECK FAILED'
  exit 1
fi
total=$((passed + skipped))
if [ "$skipped" -ne 0 ]; then
  if [ "$strict" -eq 1 ]; then
    echo 'STRICT MODE: all checks are required'
    status=2
  fi
  printf 'PARTIAL VERIFICATION (%s/%s passed, %s skipped)\n' "$passed" "$total" "$skipped"
else
  printf 'ALL CHECKS PASSED (%s/%s)\n' "$passed" "$total"
fi
exit $status
