import Finite

namespace Ulam.Convolution

def shift (f : Nat → Nat) : Nat → Nat := fun i => f (i+1)

-- Low digit first. Digits need not be bounded in this specification.
def encode (base : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f 0 + base * encode base (shift f) n

def coeff (f g : Nat → Nat) : Nat → Nat
  | 0 => f 0 * g 0
  | n+1 => f 0 * g (n+1) + coeff (shift f) g n

theorem coeff_succ_right (f g : Nat → Nat) (n : Nat) :
    coeff f g (n+1) = f (n+1) * g 0 + coeff f (shift g) n := by
  induction n generalizing f with
  | zero => simp [coeff, shift, Nat.add_comm]
  | succ n ih =>
    rw [coeff, ih (shift f), coeff]
    simp only [shift]
    omega

theorem encode_add (base n : Nat) (f g : Nat → Nat) :
    encode base (fun i => f i + g i) n = encode base f n + encode base g n := by
  induction n generalizing f g with
  | zero => simp [encode]
  | succ n ih =>
    simp only [encode]
    rw [show shift (fun i => f i + g i) = (fun i => shift f i + shift g i) from rfl,
      ih, Nat.mul_add]
    omega

theorem encode_scale (base n c : Nat) (f : Nat → Nat) :
    encode base (fun i => c * f i) n = c * encode base f n := by
  induction n generalizing f with
  | zero => simp [encode]
  | succ n ih =>
    simp only [encode]
    rw [show shift (fun i => c*f i) = (fun i => c*shift f i) from rfl, ih]
    simp [Nat.mul_add, Nat.mul_left_comm]

theorem encode_append (base n m : Nat) (f : Nat → Nat) :
    encode base f (n+m) = encode base f n + base^n * encode base (fun i => f (n+i)) m := by
  induction n generalizing f with
  | zero => simp [encode]
  | succ n ih =>
    simp only [Nat.succ_add, encode, ih, Nat.mul_add, Nat.pow_succ', Nat.mul_assoc,
      Nat.add_assoc]
    congr 3

theorem encode_mod {base n m : Nat} (f : Nat → Nat) (h : m≤n) :
    encode base f n % base^m = encode base f m % base^m := by
  rw [show n=m+(n-m) by omega, encode_append, Nat.add_mul_mod_self_left]

theorem encode_coeff (base n : Nat) (f g : Nat → Nat) :
    encode base (coeff f g) (n+1) =
      f 0 * encode base g (n+1) + base * encode base (coeff (shift f) g) n := by
  rw [encode, encode, Nat.mul_add]
  change f 0 * g 0 + base * encode base (fun i => f 0 * (shift g) i + coeff (shift f) g i) n = _
  rw [encode_add, encode_scale, Nat.mul_add]
  simp [Nat.mul_left_comm, Nat.add_assoc]

theorem mul_mod (base n : Nat) (f g : Nat → Nat) :
    (encode base f n * encode base g n) % base^n = encode base (coeff f g) n % base^n := by
  induction n generalizing f g with
  | zero => simp [encode]
  | succ n ih =>
    rw [show encode base f (n+1) = f 0 + base * encode base (shift f) n from rfl,
      encode_coeff, Nat.add_mul, Nat.mul_assoc]
    have h : (encode base (shift f) n * encode base g (n+1)) % base^n =
        encode base (coeff (shift f) g) n % base^n := by
      rw [Nat.mul_mod, encode_mod g (Nat.le_succ _), ← Nat.mul_mod, ih]
    have hs :
        (base * (encode base (shift f) n * encode base g (n+1))) % base^(n+1) =
          (base * encode base (coeff (shift f) g) n) % base^(n+1) := by
      simpa only [Nat.pow_succ', Nat.mul_mod_mul_left] using congrArg (base * ·) h
    exact (Nat.add_mod ..).trans ((congrArg
      (fun t => (f 0 * encode base g (n+1) % base^(n+1) + t) % base^(n+1)) hs).trans
      (Nat.add_mod ..).symm)

theorem encode_lt {base n : Nat} (_hb : 0<base) {f : Nat → Nat}
    (h : ∀ i<n, f i<base) : encode base f n < base^n := by
  induction n generalizing f with
  | zero => simp [encode]
  | succ n ih =>
    have ht := ih (f := shift f) (fun i hi => h _ (by omega))
    have hd := h 0 (by omega)
    rw [encode, Nat.pow_succ']
    calc
      f 0 + base * encode base (shift f) n < base + base * encode base (shift f) n :=
        Nat.add_lt_add_right hd _
      _ = base * (encode base (shift f) n + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ base * base^n := Nat.mul_le_mul_left _ (by omega)

def balanced (width : Nat) (f : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => f s
  | k+1 => balanced width f s k +
      (balanced width f (s+2^k) k <<< (width*2^k))

theorem balanced_eq (width : Nat) (f : Nat → Nat) (s k : Nat) :
    balanced width f s k = encode (2^width) (fun j => f (s+j)) (2^k) := by
  induction k generalizing s with
  | zero => simp [balanced, encode]
  | succ k ih =>
    simp only [balanced, ih, Nat.shiftLeft_eq, Nat.mul_comm _ (2^(width*2^k)),
      Nat.pow_succ, Nat.mul_two]
    rw [encode_append, ← Nat.pow_mul]
    simp [Nat.add_assoc]

end Ulam.Convolution
