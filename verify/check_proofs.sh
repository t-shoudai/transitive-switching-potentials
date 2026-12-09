#!/bin/sh
# Check the fourteen DRAT proofs of unsatisfiability (paper: proof of Proposition 6.3, Appendix B).
# For each formula F and proof P in data/: decompress, compare SHA-256 with data/SHA256SUMS, and run DRAT-trim.
# Usage: DRAT_TRIM=/path/to/drat-trim sh check_proofs.sh      (default: drat-trim on the PATH)
set -u
DRAT_TRIM=${DRAT_TRIM:-drat-trim}
HERE=$(cd "$(dirname "$0")" && pwd)
DATA="$HERE/../data"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
fail=0
for name in Phi_eq_0 Phi_eq_1 Phi_eq_2 Phi_eq_3 Phi_4 Phi_5 Phi_6 Phi_7 Phi_8 Phi_9 Phi_eq_10 Phi_eq_11 Phi_eq_12 Phi_eq_13; do
  xz -dc "$DATA/formulas/$name.cnf.xz" > "$TMP/$name.cnf"
  xz -dc "$DATA/proofs/$name.drat.xz" > "$TMP/$name.drat"
  digests=ok
  for f in "formulas/$name.cnf" "proofs/$name.drat"; do
    want=$(grep "  $f\$" "$DATA/SHA256SUMS" | cut -d' ' -f1)
    got=$(sha256sum "$TMP/$(basename "$f")" | cut -d' ' -f1)
    [ "$want" = "$got" ] || digests=MISMATCH
  done
  header=$(grep '^p cnf' "$TMP/$name.cnf")
  bytes=$(wc -c < "$TMP/$name.drat" | tr -d ' ')
  "$DRAT_TRIM" "$TMP/$name.cnf" "$TMP/$name.drat" 2>&1 | tr -d '\r' > "$TMP/out.txt"
  result=$(grep -E '^s ' "$TMP/out.txt" | head -1)
  time=$(grep -E 'verification time' "$TMP/out.txt" | sed 's/^c //')
  printf '%-10s %-22s proof %8s bytes  digests %-8s  %s (%s)\n' "$name" "$header" "$bytes" "$digests" "$result" "$time"
  if [ "$digests" != ok ] || [ "$result" != "s VERIFIED" ]; then fail=1; fi
  rm -f "$TMP/$name.cnf" "$TMP/$name.drat"
done
# negative control: a proof checked against a formula it was not made for must be rejected
xz -dc "$DATA/formulas/Phi_eq_0.cnf.xz" > "$TMP/a.cnf"
xz -dc "$DATA/proofs/Phi_eq_13.drat.xz" > "$TMP/b.drat"
control=$("$DRAT_TRIM" "$TMP/a.cnf" "$TMP/b.drat" 2>&1 | tr -d '\r' | grep -E '^s ' | head -1)
echo "control: proof of Phi_eq_13 against the formula Phi_eq_0: $control (expected: s NOT VERIFIED)"
[ "$control" = "s NOT VERIFIED" ] || fail=1
if [ $fail -eq 0 ]; then echo "ALL 14 PROOFS VERIFIED"; else echo "SOME CHECK FAILED"; exit 1; fi
