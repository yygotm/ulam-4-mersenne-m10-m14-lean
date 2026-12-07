#!/usr/bin/env bash
set -euo pipefail
phase() {
  printf 'PHASE START %s %s\n' "$1" "$(date -u +%FT%TZ)"
  lake build "$1"
  printf 'PHASE DONE %s %s\n' "$1" "$(date -u +%FT%TZ)"
}

phase Case14DefsWide
lake env lean --stdin <<'LEAN'
import Case14DefsWide
#check Ulam.Case16383.finishWide
#print axioms Ulam.Packed.wideBase14OK_eq
#print axioms Ulam.Packed.wideWindow14OK_eq
#print axioms Ulam.Case16383.finish
#print axioms Ulam.Packed.clippedDelay14_eq
#print axioms Ulam.Packed.window14OK_spec
example : Ulam.U 16383 4 := by unfold Ulam.U; decide
example : ¬ Ulam.U 16383 6 := by unfold Ulam.U; decide
LEAN
echo "KERNEL CONTROLS PASS U(4,16383): 4 belongs, 6 does not"
phase Case14BaseWide
phase Case14LeftWide
phase Case14RightWide
phase Case16383Wide
lake env lean --stdin <<'LEAN'
import Case16383Wide
#check Ulam.Case16383.even_terms
#check Ulam.Case16383.four_present
#check Ulam.Case16383.not_three
#check Ulam.Case16383.left_one_fewer
#check Ulam.Case16383.right_one_fewer
#print axioms Ulam.u_spec
#print axioms Ulam.Packed.even_terms14_from
#print axioms Ulam.Case16383.even_terms
#print axioms Ulam.Case16383.four_present
#print axioms Ulam.Case16383.not_three
example (n : Nat) (hn : n % 2 = 0) :
    Ulam.U 16383 n ↔ n = 4 ∨ n = 32770 ∨ n = 65536 ∨ n = 1073643518 :=
  Ulam.Case16383.even_terms n hn
LEAN
cat > NegativeClaim.lean <<'LEAN'
import Case16383Wide
example : Ulam.U 16383 (1073643518+2) := by
  apply (Ulam.Case16383.even_terms (1073643518+2) (by decide)).mpr
  decide
LEAN
if lake env lean NegativeClaim.lean > negative-claim.log 2>&1; then
  echo 'unexpected acceptance of a false Ulam membership claim'
  exit 1
fi
cat negative-claim.log
grep -Eiq 'is false|to be false' negative-claim.log
echo "PROOF AUDIT PASS m=14 v=16383 F=1073643518"
phase negative14
.lake/build/bin/negative14
echo "DATA AUDIT PASS m=14 v=16383 F=1073643518"
echo "AUDIT PASS m=14 v=16383 F=1073643518"
