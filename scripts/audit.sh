#!/usr/bin/env bash
set -euo pipefail
m=${1:?supply an exponent from 10 through 13}
case "$m" in 10|11|12|13) ;; *) exit 2;; esac
q=$((1<<m))
v=$((q-1))
stage=${2:-all}
case "$stage" in all|proof|negative) ;; *) exit 2;; esac
f=$((4*q*q-6*q-2))
e2=$((2*v+4))
e3=$((4*v+4))
if [ "$stage" != negative ]; then
lake build "Case$v"
lake env lean --stdin <<LEAN
import Case$v
#check Ulam.Case$v.even_terms
#check Ulam.Case$v.four_present
#check Ulam.Case$v.not_three
#print axioms Ulam.u_spec
#print axioms Ulam.Packed.packed_even_terms
#print axioms Ulam.Case$v.even_terms
#print axioms Ulam.Case$v.four_present
#print axioms Ulam.Case$v.not_three
example (n : Nat) (hn : n % 2 = 0) :
    Ulam.U $v n ↔ n = 4 ∨ n = $e2 ∨ n = $e3 ∨ n = $f :=
  Ulam.Case$v.even_terms n hn
LEAN
cat > NegativeClaim.lean <<LEAN
import Case$v
example : Ulam.U $v ($f+2) := by
  apply (Ulam.Case$v.even_terms ($f+2) (by decide)).mpr
  decide
LEAN
if lake env lean NegativeClaim.lean > negative-claim.log 2>&1; then
  echo 'unexpected acceptance of a false Ulam membership claim'
  exit 1
fi
cat negative-claim.log
grep -Eiq 'is false|to be false' negative-claim.log
echo "PROOF AUDIT PASS m=$m v=$v F=$f"
fi
if [ "$stage" != proof ]; then
lake build boundBench
if [ "$m" = 10 ]; then
  .lake/build/bin/boundBench small
fi
.lake/build/bin/boundBench "$m" negative
echo "DATA AUDIT PASS m=$m v=$v F=$f"
fi
if [ "$stage" = all ]; then
  echo "AUDIT PASS m=$m v=$v F=$f"
fi
