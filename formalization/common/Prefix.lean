import Convolution
import Middle

namespace Ulam.Packed
open Convolution

def oddCount (z : Nat → Bool) (k : Nat) : Nat :=
  (List.range ((k+1)/2)).countP (fun i => z i && z (k-i))

theorem oddCount_step (z : Nat → Bool) (k : Nat) :
    oddCount z (k+2) = (z 0 && z (k+2)).toNat + oddCount (fun i => z (i+1)) k := by
  unfold oddCount
  rw [show (k+2+1)/2=(k+1)/2+1 by omega, List.range_succ_eq_map, List.countP_cons,
    List.countP_map]
  have eqn : (List.range ((k+1)/2)).countP ((fun i => z i && z (k+2-i)) ∘ Nat.succ) =
      (List.range ((k+1)/2)).countP (fun i => z (i+1) && z (k-i+1)) := by
    apply List.countP_congr
    intro i hi
    have hb := List.mem_range.mp hi
    change (z (i+1) && z (k+2-(i+1))) = true ↔ (z (i+1) && z (k-i+1)) = true
    rw [show k+2-(i+1)=k-i+1 by omega]
  rw [eqn]
  cases hz : z 0 && z (k+2) <;> simp [hz, Bool.toNat, Nat.add_comm]

theorem coeff_square (z : Nat → Bool) (k : Nat) :
    coeff (fun i => (z i).toNat) (fun i => (z i).toNat) k =
      2*oddCount z k + (decide (k%2=0) && z (k/2)).toNat := by
  induction k using Nat.strongRecOn generalizing z with
  | ind k ih =>
    match k with
    | 0 => cases h : z 0 <;> simp [coeff, oddCount, h]
    | 1 => cases h : z 0 <;> cases h' : z 1 <;> simp [coeff, shift, oddCount, h, h']
    | k+2 =>
      rw [coeff, coeff_succ_right, oddCount_step]
      have h := ih k (by omega) (fun i => z (i+1))
      change _ + (_ + coeff (fun i => (z (i+1)).toNat) (fun i => (z (i+1)).toNat) k) = _
      rw [h]
      simp only [show (k+2)%2=k%2 by omega, show (k+2)/2=k/2+1 by omega, shift]
      cases z 0 <;> cases z (k+2) <;> simp_all [Bool.toNat] <;> omega

theorem coeff_bound (z : Nat → Bool) (k : Nat) :
    coeff (fun i => (z i).toNat) (fun i => (z i).toNat) k ≤ k+1 := by
  have hc : oddCount z k ≤ (k+1)/2 := by
    unfold oddCount
    simpa using List.countP_le_length (l := List.range ((k+1)/2))
      (p := fun i => z i && z (k-i))
  rw [coeff_square]
  cases h : k % 2 == 0 <;> cases hz : z (k/2) <;>
    simp_all [Bool.toNat] <;> omega

def digit (width x i : Nat) : Nat := (x >>> (width*i)) % 2^width

theorem digit_mul (base : Nat) (f g : Nat → Nat) {n i : Nat}
    (hb : 0<base) (hi : i<n) (h : ∀ j<n, coeff f g j<base) :
    (encode base f n * encode base g n / base^i) % base = coeff f g i := by
  let x := encode base f n * encode base g n
  let c := coeff f g
  have modDigit : x % base^(i+1) / base^i = (x / base^i) % base := by
    rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
  rw [← modDigit]
  have dvd : base^(i+1) ∣ base^n := Nat.pow_dvd_pow _ (by omega)
  have hh : x % base^(i+1) = encode base c (i+1) := by
    calc
      x % base^(i+1) = (x % base^n) % base^(i+1) := (Nat.mod_mod_of_dvd _ dvd).symm
      _ = (encode base c n % base^n) % base^(i+1) := by rw [mul_mod]
      _ = encode base c n % base^(i+1) := Nat.mod_mod_of_dvd _ dvd
      _ = encode base c (i+1) := (encode_mod c (by omega)).trans (Nat.mod_eq_of_lt
        (encode_lt hb (fun j hj => h _ (by omega))))
  rw [hh, encode_append base i 1, Nat.add_mul_div_left _ _ (Nat.pow_pos hb),
    Nat.div_eq_of_lt (encode_lt hb (fun j hj => h _ (by omega)))]
  simp [encode, c]

def allDigits (width : Nat) (p : Nat → Nat → Bool) (s x : Nat) : Nat → Bool
  | 0 => p s (x % 2^width)
  | k+1 =>
    allDigits width p s (x % 2^(width*2^k)) k &&
      allDigits width p (s+2^k) (x >>> (width*2^k)) k

theorem allDigits_at {width : Nat} {p : Nat → Nat → Bool} {s x k i : Nat}
    (ok : allDigits width p s x k = true) (hi : i<2^k) :
    p (s+i) (digit width x i) = true := by
  induction k generalizing s x i with
  | zero =>
    have e : i=0 := by simp at hi; omega
    simpa [e, digit, allDigits] using ok
  | succ k ih =>
    simp only [allDigits, Bool.and_eq_true] at ok
    by_cases h : i<2^k
    · have eqn : digit width (x % 2^(width*2^k)) i = digit width x i := by
        unfold digit
        simp only [Nat.shiftRight_eq_div_pow]
        have e : width*2^k = width*i + width*((2^k)-i) := by
          rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt h)]
        rw [e, Nat.pow_add, Nat.mod_mul_right_div_self]
        have dv : 2^width ∣ 2^(width*(2^k-i)) :=
          Nat.pow_dvd_pow 2 (by simpa using Nat.mul_le_mul_left width (show 1≤2^k-i by omega))
        exact Nat.mod_mod_of_dvd _ dv
      simpa only [eqn] using ih ok.1 h
    · have hj : i-2^k < 2^k := by rw [Nat.pow_succ, Nat.mul_two] at hi; omega
      have e : 2^k+(i-2^k)=i := by omega
      have eqn : digit width (x >>> (width*2^k)) (i-2^k) = digit width x i := by
        unfold digit
        rw [← Nat.shiftRight_add, ← Nat.mul_add, e]
      simpa only [eqn, Nat.add_assoc, e] using ih ok.2 hj

end Ulam.Packed
