#!/bin/sh
# Run every check of the verification (verify/) and of the second implementations (crosscheck/).
# Each program prints one line per check and exits with status 0 iff all its checks pass.  The outputs are written to
# OUTDIR (default: ./output) and can be compared with expected_output/; only running times differ.
# Usage: DRAT_TRIM=/path/to/drat-trim sh run_all.sh [OUTDIR]
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=${1:-"$HERE/output"}
mkdir -p "$OUT"
OUT=$(cd "$OUT" && pwd)   # absolute, since the checks run from verify/ and crosscheck/
status=0
run() {
  label=$1; shift
  start=$(date +%s)
  "$@" > "$OUT/$label.txt" 2>&1
  rc=$?
  end=$(date +%s)
  if [ $rc -eq 0 ]; then res=PASSED; else res=FAILED; status=1; fi
  printf '%-34s %s  (%s s)\n' "$label" "$res" "$((end - start))"
}
cd "$HERE/verify"
run verify_check_monoid       python3 check_monoid.py
run verify_check_nil_sets     python3 check_nil_sets.py
run verify_check_thresholds   python3 check_thresholds.py
run verify_check_random       python3 check_random.py
run verify_check_formulas     python3 check_formulas.py
run verify_check_proofs       sh check_proofs.sh
run verify_check_small_systems python3 check_small_systems.py
cd "$HERE/crosscheck"
run crosscheck_independent_monoid python3 independent_monoid.py
run crosscheck_independent_encoding python3 independent_encoding.py
if [ $status -eq 0 ]; then echo 'ALL CHECKS PASSED'; else echo 'SOME CHECK FAILED'; fi
exit $status
