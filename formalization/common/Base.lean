import Std
namespace Ulam

def noHit (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => if p k then false else noHit p k

def oneHit (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | k+1 => if p k then noHit p k else oneHit p k

theorem noHit_spec (p : Nat → Bool) (k : Nat) :
    noHit p k = true ↔ ∀ a < k, p a ≠ true := by
  induction k with
  | zero => simp [noHit]
  | succ k ih =>
    simp only [noHit]
    split <;> simp_all <;> grind

theorem oneHit_spec (p : Nat → Bool) (k : Nat) :
    oneHit p k = true ↔ ∃ a, a < k ∧ p a = true ∧ ∀ b, b < k → p b = true → b = a := by
  induction k with
  | zero => simp [oneHit]
  | succ k ih =>
    simp only [oneHit]
    split <;> simp_all only [noHit_spec] <;> grind

def bit (xs : Array Bool) (i : Nat) : Bool := xs[i]?.getD false

def test (xs : Array Bool) (n a : Nat) : Bool :=
  decide (0 < a ∧ a < n-a) && bit xs a && bit xs (n-a)

variable (v : Nat)

def next (xs : Array Bool) (n : Nat) : Bool :=
  n == 4 || n == v || (decide (v < n) && oneHit (test xs n) (n/2+1))

def prefixTable : Nat → Array Bool
  | 0 => #[]
  | n+1 => let xs := prefixTable n; xs.push (next v xs n)

@[simp] theorem size_prefix (n : Nat) : (prefixTable v n).size = n := by
  induction n <;> simp_all [prefixTable]

def U (n : Nat) : Prop := bit (prefixTable v (n+1)) n = true

theorem stable {i n : Nat} (h : i < n) :
    bit (prefixTable v n) i = bit (prefixTable v (i+1)) i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i = n
    · simp [e]
    · rw [show bit (prefixTable v (n+1)) i = bit (prefixTable v n) i by
            simp [prefixTable, bit, Array.getElem?_push, e]]
      exact ih (by omega)

def Rep (n a : Nat) : Prop := 0 < a ∧ a < n-a ∧ U v a ∧ U v (n-a)

theorem u_spec (n : Nat) :
    U v n ↔ n = 4 ∨ n = v ∨ (v < n ∧ ∃ a, Rep v n a ∧ ∀ b, Rep v n b → b = a) := by
  have eqv (a : Nat) : (a < n/2+1 ∧ test (prefixTable v n) n a = true) ↔ Rep v n a := by
    by_cases h : 0 < a ∧ a < n-a
    · have ha := stable v (i:=a) (n:=n) (by omega)
      have hb := stable v (i:=n-a) (n:=n) (by omega)
      simp [test, Rep, h.1,h.2,U,ha,hb, show a < n/2+1 by omega]
    · constructor
      · intro hh
        simp [test,h] at hh
      · intro hh
        exact False.elim (h ⟨hh.1,hh.2.1⟩)
  have hu : U v n ↔ next v (prefixTable v n) n = true := by
    unfold U bit
    rw [prefixTable]
    simp only [Array.getElem?_push, size_prefix v, if_true, Option.getD_some]
  rw [hu]
  simp only [next, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, oneHit_spec]
  rw [or_assoc]
  apply or_congr_right
  apply or_congr_right
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a,ha,hp,hu'⟩
    exact ⟨a,(eqv a).mp ⟨ha,hp⟩,fun b hb => hu' b ((eqv b).mpr hb).1 ((eqv b).mpr hb).2⟩
  · rintro ⟨a,ha,hu'⟩
    exact ⟨a,((eqv a).mpr ha).1,((eqv a).mpr ha).2,fun b hb hp => hu' b ((eqv b).mp ⟨hb,hp⟩)⟩

end Ulam
