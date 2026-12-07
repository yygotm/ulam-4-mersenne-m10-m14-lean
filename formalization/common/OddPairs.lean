import PairCount
import General

namespace Ulam.Packed

def lagHit (z : Array Nat) (w i e : Nat) : Bool :=
  decide (e≤i) && bit z w (i-e)

theorem pair_min {A : Nat → Bool} {x y n : Nat} (hx : 0<x) (hy : 0<y)
    (ne : x≠y) (sum : x+y=n) (hitX : A x = true) (hitY : A y = true) :
    pair A n (min x y) = true := by
  by_cases h : x≤y
  · rw [Nat.min_eq_left h]
    simp [pair, show n-x=y by omega, hx, show x<y by omega, hitX, hitY]
  · rw [Nat.min_eq_right (show y≤x by omega)]
    simp [pair, show n-y=x by omega, hy, show y<x by omega, hitX, hitY]

theorem pair_of_lag {q : Config} {z : Array Nat} {w i k : Nat} (hk : k∈q.lags)
    (pos : 0<k) (hit : lagHit z w i k = true) :
    pair (candidate q z w) (2*i+1) (min (2*k) (2*i+1-2*k)) = true := by
  simp only [lagHit, Bool.and_eq_true, decide_eq_true_eq] at hit
  have hx := (even_mem (z := z) (w := w) (show (2*k)%2=0 by omega)).mpr (even_of_lag q hk)
  have hy : candidate q z w (2*i+1-2*k) = true := by
    simpa [candidate, show (2*i+1-2*k)%2≠0 by omega, show (2*i+1-2*k)/2=i-k by omega] using hit.2
  exact pair_min (by omega) (by omega) (by omega) (by omega) hx hy

theorem lag_of_pair {q : Config} {z : Array Nat} {w i a : Nat}
    (hit : pair (candidate q z w) (2*i+1) a = true) :
    ∃ k∈q.lags, lagHit z w i k = true ∧ a = min (2*k) (2*i+1-2*k) := by
  simp only [pair, Bool.and_eq_true, decide_eq_true_eq] at hit
  obtain ⟨⟨⟨hp, hs⟩, ha⟩, hb⟩ := hit
  by_cases he : a%2=0
  · obtain ⟨k, hk, h⟩ := lag_of_even q ((even_mem he).mp ha)
    have hi : k≤i := by omega
    refine ⟨k, hk, ?_, by omega⟩
    simpa [lagHit, hi, h, candidate, show (2*i+1-2*k)%2≠0 by omega,
      show (2*i+1-2*k)/2=i-k by omega] using hb
  · have hbe : (2*i+1-a)%2=0 := by omega
    obtain ⟨k, hk, h⟩ := lag_of_even q ((even_mem hbe).mp hb)
    have hi : k≤i := by omega
    refine ⟨k, hk, ?_, by omega⟩
    simpa [lagHit, hi, candidate, he, show a/2=i-k by omega] using ha

theorem min_lag_inj {i k l : Nat} (hk : k≤i) (hl : l≤i)
    (h : min (2*k) (2*i+1-2*k) = min (2*l) (2*i+1-2*l)) : k=l := by
  simp only [Nat.min_def] at h
  split at h <;> split at h <;> omega

theorem lag_pos {q : Config} (valid : Valid q) {k : Nat} (hk : k∈q.lags) : 0<k := by
  have ord := valid.ordered
  simp [Config.lags] at hk
  rcases hk with h|h|h|h <;> omega

theorem one4_count (a b c d : Bool) :
    one4 a b c d = true ↔ [a,b,c,d].countP id = 1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem odd_unique {q : Config} {z : Array Nat} {w i : Nat} (valid : Valid q)
    (nd : q.lags.Nodup) :
    one4 (lagHit z w i 2) (lagHit z w i q.b) (lagHit z w i q.c) (lagHit z w i q.d) = true ↔
      Unique (candidate q z w) (2*i+1) := by
  rw [one4_count, show [lagHit z w i 2, lagHit z w i q.b, lagHit z w i q.c,
    lagHit z w i q.d] = q.lags.map (lagHit z w i) from rfl, List.countP_map]
  change (q.lags.countP (lagHit z w i) = 1) ↔ _
  rw [countP_one nd]
  constructor
  · rintro ⟨k, hk, hit, only⟩
    refine ⟨_, pair_of_lag hk (lag_pos valid hk) hit, ?_⟩
    intro a h
    obtain ⟨k', hk', hit', eq⟩ := lag_of_pair h
    rw [only k' hk' hit'] at eq
    exact eq
  · rintro ⟨a, ha, only⟩
    obtain ⟨k, hk, hit, eq⟩ := lag_of_pair ha
    refine ⟨k, hk, hit, ?_⟩
    intro l hl hit'
    have e := only _ (pair_of_lag hl (lag_pos valid hl) hit')
    rw [eq] at e
    simp only [lagHit, Bool.and_eq_true, decide_eq_true_eq] at hit hit'
    exact min_lag_inj hit'.1 hit.1 e

theorem slice_bits (z : Array Nat) (w s i : Nat) :
    (slice z w s).testBit i = (decide (i<w) && bit z w (s+i)) := by
  by_cases h : i<w
  · simpa [h] using slice_bit z (p := s) h
  · have h' : ¬ i<w-s%w := by omega
    simp [slice, mask, h, h', Nat.testBit_shiftLeft, Nat.testBit_shiftRight]

def packedWindow (z : Array Nat) (w s : Nat) : Nat → Nat
  | 0 => slice z w s
  | k+1 => packedWindow z w s k ||| (packedWindow z w (s+w*2^k) k <<< (w*2^k))

theorem packedWindow_bit (z : Array Nat) (w s k i : Nat) :
    (packedWindow z w s k).testBit i = (decide (i<w*2^k) && bit z w (s+i)) := by
  induction k generalizing s i with
  | zero => simp [packedWindow, slice_bits]
  | succ k ih =>
    simp only [packedWindow, Nat.testBit_or, Nat.testBit_shiftLeft, ih, Nat.pow_succ, ← Nat.mul_assoc]
    by_cases low : i<w*2^k
    · simp [low, show ¬i≥w*2^k by omega, show i<w*2^k*2 by omega]
    · have high : w*2^k≤i := by omega
      simp [low, high, show (i-w*2^k<w*2^k) ↔ i<w*2^k*2 by omega,
        show s+w*2^k+(i-w*2^k)=s+i by omega]

end Ulam.Packed
