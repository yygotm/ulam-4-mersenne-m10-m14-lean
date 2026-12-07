import Prefix

namespace Ulam.Packed
open Convolution

theorem countP_one {p : Nat → Bool} {xs : List Nat} (nd : xs.Nodup) :
    xs.countP p = 1 ↔ ∃ a ∈ xs, p a = true ∧ ∀ b ∈ xs, p b = true → b=a := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hnd := List.nodup_cons.mp nd
    cases ha : p a with
    | false =>
      rw [List.countP_cons_of_neg (by simp [ha]), ih hnd.2]
      simp [List.mem_cons, ha]
    | true =>
      rw [List.countP_cons_of_pos ha, Nat.add_right_cancel_iff, List.countP_eq_zero]
      constructor
      · intro none
        refine ⟨a, by simp, ha, ?_⟩
        intro b hb hit
        rcases List.mem_cons.mp hb with h|h
        · exact h
        · exact False.elim (none _ h hit)
      · rintro ⟨b, _, _, uniq⟩ c hc hit
        have e := (uniq c (List.mem_cons_of_mem _ hc) hit).trans
          (uniq a (by simp) ha).symm
        exact hnd.1 (e ▸ hc)

theorem countP_unique {A : Nat → Bool} {n : Nat} {xs : List Nat}
    (nd : xs.Nodup) (covers : ∀ a, pair A n a = true → a ∈ xs) :
    xs.countP (pair A n) = 1 ↔ Unique A n := by
  rw [countP_one nd]
  constructor
  · rintro ⟨a, _, ha, u⟩
    exact ⟨a, ha, fun b hb => u b (covers b hb) hb⟩
  · rintro ⟨a, ha, u⟩
    exact ⟨a, covers a ha, ha, fun b _ => u b⟩

theorem even_mem {q : Config} {z : Array Nat} {w n : Nat} (hn : n%2=0) :
    candidate q z w n = true ↔ n ∈ q.evens := by
  simp [candidate, hn]

theorem mem_even_parity {q : Config} {n : Nat} (h : n ∈ q.evens) : n%2=0 := by
  simp [Config.evens] at h
  rcases h with h|h|h|h <;> omega

def smallOdds (k : Nat) : List Nat := (List.range ((k+1)/2)).map (fun i => 2*i+1)

theorem smallOdds_mem {k a : Nat} :
    a ∈ smallOdds k ↔ a%2=1 ∧ a<2*(k+1)-a := by
  simp only [smallOdds, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨ha, hs⟩
    exact ⟨a/2, by omega, by omega⟩

theorem smallOdds_count (q : Config) (z : Array Nat) (w k : Nat) :
    (smallOdds k).countP (pair (candidate q z w) (2*(k+1))) = oddCount (bit z w) k := by
  rw [smallOdds, oddCount, List.countP_map]
  apply List.countP_congr
  intro i hi
  have hh := List.mem_range.mp hi
  have le : 2*i+1<2*(k+1)-(2*i+1) := by omega
  have ho : (2*(k+1)-(2*i+1))%2≠0 := by omega
  have eqn : (2*(k+1)-(2*i+1))/2=k-i := by omega
  simp [pair, le, candidate, ho, eqn, show (2*i+1)/2=i by omega]

theorem even_unique {q : Config} {z : Array Nat} {w k : Nat} (nd : q.evens.Nodup) :
    oddCount (bit z w) k + q.evens.countP (pair (candidate q z w) (2*(k+1))) = 1 ↔
      Unique (candidate q z w) (2*(k+1)) := by
  rw [← smallOdds_count q z w k, ← List.countP_append]
  apply countP_unique
  · apply List.nodup_append.mpr
    refine ⟨?_, nd, ?_⟩
    · unfold smallOdds
      rw [List.Nodup, List.pairwise_map]
      exact List.nodup_range.imp (fun h e => h (by omega))
    · intro a ha b hb eq
      have hp := (smallOdds_mem.mp ha).1
      have he := mem_even_parity hb
      omega
  · intro a ha
    simp only [pair, Bool.and_eq_true, decide_eq_true_eq] at ha
    have parts := ha.1
    by_cases he : a%2=0
    · exact List.mem_append.mpr (Or.inr ((even_mem he).mp parts.2))
    · exact List.mem_append.mpr (Or.inl (smallOdds_mem.mpr ⟨by omega, parts.1.2⟩))

def compareEven (q : Config) (z : Array Nat) (w k coefficient : Nat) : Bool :=
  let n := 2*(k+1)
  if n≤q.v then true
  else
    let diagonal := (decide (k%2=0) && bit z w (k/2)).toNat
    let count := (coefficient-diagonal)/2 + q.evens.countP (pair (candidate q z w) n)
    (count == 1) == candidate q z w n

@[noinline] def prefixOK (q : Config) (z : Array Nat) (w k : Nat) : Bool :=
  let encoded := balanced (k+1) (fun i => (bit z w i).toNat) 0 k
  allDigits (k+1) (compareEven q z w) 0 (encoded*encoded) k

theorem prefix_sound {q : Config} {z : Array Nat} {w k i : Nat} (nd : q.evens.Nodup)
    (ok : prefixOK q z w k = true) (hi : i<2^k) (hseed : q.v<2*(i+1)) :
    candidate q z w (2*(i+1)) = true ↔ Unique (candidate q z w) (2*(i+1)) := by
  let f := fun j => (bit z w j).toNat
  have cert := allDigits_at ok hi
  simp only [Nat.zero_add] at cert
  have eqn : digit (k+1) (balanced (k+1) f 0 k * balanced (k+1) f 0 k) i = coeff f f i := by
    rw [balanced_eq]
    simp only [Nat.zero_add, digit, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
    apply digit_mul (2^(k+1)) f f (Nat.pow_pos (by decide : 0<2)) hi
    intro j hj
    have bd : coeff f f j ≤ j+1 := coeff_bound (bit z w) j
    rw [Nat.pow_succ, Nat.mul_two]
    omega
  change compareEven q z w i (digit (k+1) (balanced (k+1) f 0 k * balanced (k+1) f 0 k) i) = true at cert
  rw [eqn, show coeff f f i = _ from coeff_square (bit z w) i] at cert
  have h0 : ¬2*(i+1)≤q.v := by omega
  simp only [compareEven, h0, ite_false, beq_iff_eq] at cert
  rw [show (2*oddCount (bit z w) i + (decide (i%2=0) && bit z w (i/2)).toNat -
      (decide (i%2=0) && bit z w (i/2)).toNat)/2 = oddCount (bit z w) i by omega] at cert
  exact (Bool.eq_iff_iff.mp cert.symm).trans ((by simp only [beq_iff_eq] : _ ↔
    oddCount (bit z w) i + q.evens.countP (pair (candidate q z w) (2*(i+1))) = 1).trans
      (even_unique nd))

end Ulam.Packed
