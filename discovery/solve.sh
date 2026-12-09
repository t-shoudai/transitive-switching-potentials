#!/bin/sh
# How the fourteen DRAT proofs in data/proofs/ were produced (paper: proof of Proposition 6.3, Appendix B).  This is not
# part of the verification, which checks the stored proofs with DRAT-trim (verify/check_proofs.sh).
# Each formula is solved by CaDiCaL 1.5.3 (tag rel-1.5.3, commit 84b44398e6346f387182a4ab0fe23ddffd7c8570, built with
# "./configure && make"), which writes a DRAT proof.  With this version the proofs are deterministic: the script
# compares each new proof with the SHA-256 digest recorded in data/SHA256SUMS.
# Usage: CADICAL=/path/to/cadical sh solve.sh [OUTDIR]      (default: cadical on the PATH, OUTDIR a temporary directory)
set -u
CADICAL=${CADICAL:-cadical}
HERE=$(cd "$(dirname "$0")" && pwd)
DATA="$HERE/../data"
if [ $# -ge 1 ]; then OUT=$1; mkdir -p "$OUT"; else OUT=$(mktemp -d); trap 'rm -rf "$OUT"' EXIT; fi
fail=0
for name in Phi_eq_0 Phi_eq_1 Phi_eq_2 Phi_eq_3 Phi_4 Phi_5 Phi_6 Phi_7 Phi_8 Phi_9 Phi_eq_10 Phi_eq_11 Phi_eq_12 Phi_eq_13; do
  xz -dc "$DATA/formulas/$name.cnf.xz" > "$OUT/$name.cnf"
  t0=$(date +%s)
  "$CADICAL" -q "$OUT/$name.cnf" "$OUT/$name.drat" > "$OUT/$name.log"
  rc=$?
  t1=$(date +%s)
  want=$(grep " proofs/$name.drat\$" "$DATA/SHA256SUMS" | cut -d' ' -f1)
  got=$(sha256sum "$OUT/$name.drat" | cut -d' ' -f1)
  if [ "$rc" = 20 ] && [ "$got" = "$want" ]; then res=OK; else res=FAIL; fail=1; fi
  printf '%-6s %-9s exit code %s (20 = unsatisfiable), %s s, proof SHA-256 %s the recorded digest\n' \
    "$res" "$name" "$rc" "$((t1 - t0))" "$( [ "$got" = "$want" ] && echo equals || echo differs from )"
done
if [ $fail = 0 ]; then echo 'ALL FOURTEEN PROOFS REPRODUCED'; else echo 'SOME PROOF DIFFERS'; fi
exit $fail
