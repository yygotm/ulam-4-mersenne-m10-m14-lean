import Blocks

namespace Ulam.Packed

-- Aligned rows of odd indices; a missing row reads as zero.
def row (z : Array Nat) (j : Nat) : Nat := z[j]?.getD 0

def bit (z : Array Nat) (w i : Nat) : Bool :=
  (row z (i/w)).testBit (i%w)

-- A window of width w, beginning at an arbitrary odd index.
def slice (z : Array Nat) (w p : Nat) : Nat :=
  let r := p % w
  let j := p / w
  ((row z j >>> r) &&& mask (w-r)) ||| ((row z (j+1) <<< (w-r)) &&& mask w)

theorem slice_bit (z : Array Nat) {w p i : Nat} (hi : i<w) :
    (slice z w p).testBit i = bit z w (p+i) := by
  have hw : 0<w := by omega
  have hmod := Nat.mod_lt p hw
  have hd := Nat.div_add_mod p w
  simp only [slice, bit, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, mask, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.and_true]
  by_cases h : i < w - p % w
  · have eqn : p+i = (p%w+i) + w*(p/w) := by omega
    have small : p%w+i < w := by omega
    have no : ¬i ≥ w - p%w := by omega
    simp [h, no, eqn, Nat.add_mul_div_left _ _ hw, Nat.mod_eq_of_lt small, Nat.div_eq_of_lt small]
  · have eqn : p+i = (i-(w-p%w)) + w*(p/w+1) := by
      rw [Nat.mul_succ]
      omega
    have small : i-(w-p%w) < w := by omega
    have yes : i ≥ w - p%w := by omega
    simp [h, yes, eqn, Nat.add_mul_div_left _ _ hw, Nat.mod_eq_of_lt small, Nat.div_eq_of_lt small]

-- Bit i reads the odd index s+i-delay, padded with zero on the left.
def delayed (z : Array Nat) (w s delay : Nat) : Nat :=
  if delay ≤ s then slice z w (s-delay)
  else (slice z w 0 <<< (delay-s)) &&& mask w

theorem delayed_bit (z : Array Nat) {w s delay i : Nat} (hi : i<w) :
    (delayed z w s delay).testBit i =
      (decide (delay ≤ s+i) && bit z w (s+i-delay)) := by
  by_cases h : delay≤s
  · rw [delayed, ite_eq_left h, slice_bit z hi]
    simp [show delay≤s+i by omega, show s-delay+i=s+i-delay by omega]
  · rw [delayed, ite_eq_right h]
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, mask, Nat.testBit_two_pow_sub_one,
      hi, decide_true, Bool.and_true]
    by_cases le : delay≤s+i
    · simp [show i≥delay-s by omega, le, show i-(delay-s)=s+i-delay by omega]
      simpa using slice_bit z (p := 0) (i := s+i-delay) (show s+i-delay<w by omega)
    · simp [le, show ¬i≥delay-s by omega]

def exactlyOne (a b c d : Nat) : Nat :=
  let ab := a ||| b
  let cd := c ||| d
  let many := (a &&& b) ||| (c &&& d) ||| (ab &&& cd)
  (ab ||| cd) ^^^ many

def one4 (a b c d : Bool) : Bool :=
  a.toNat + b.toNat + c.toNat + d.toNat == 1

theorem exactlyOne_bit (a b c d i : Nat) :
    (exactlyOne a b c d).testBit i =
      one4 (a.testBit i) (b.testBit i) (c.testBit i) (d.testBit i) := by
  simp only [exactlyOne, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;>
    cases d.testBit i <;> decide

-- The generator is a proposal. oddOK independently verifies the four-input rule.
def resolveRow : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, out => out
  | k+1, stride, keep, out =>
    resolveRow k (2*stride) (keep &&& (keep <<< stride)) (out ^^^ (keep &&& (out <<< stride)))

@[noinline] def generate (q : Config) (w depth : Nat) : Array Nat := Id.run do
  let limit := (q.bound/2 + w - 1)/w
  let full := mask w
  let delayRows := 4*(q.v+1)-6
  let mut z := Array.emptyWithCapacity limit
  z := z.push (1 <<< (w-1))
  for j in [1:limit] do
    let b := ((row z (j-2) <<< 1) &&& full) &&& (if 2≤j then full else 0)
    let b := b ||| (if 3≤j then row z (j-3) >>> (w-1) else 0)
    let c := if 4≤j then row z (j-4) else 0
    let low := if delayRows≤j then row z (j-delayRows) >>> 1 else 0
    let high := if delayRows≤j+1 then (row z (j+1-delayRows) &&& 1) <<< (w-1) else 0
    let old := low ||| high
    let keep := full ^^^ ((b &&& c) ||| (b &&& old) ||| (c &&& old))
    let out := (b ^^^ c ^^^ old) &&& keep
    let out := out ^^^ (keep &&& (row z (j-1) >>> (w-2)))
    z := z.push (resolveRow depth 2 keep out)
  return z

def oddLimit (q : Config) (w : Nat) : Nat := (q.bound/2 - 1)/w

@[noinline] def oddOK (q : Config) (z : Array Nat) (w : Nat) : Bool :=
  (row z 0 == 1 <<< (w-1)) &&
    allN (fun j =>
      let s := (j+1)*w
      row z (j+1) == exactlyOne (delayed z w s 2) (delayed z w s q.b)
        (delayed z w s q.c) (delayed z w s q.d)) (oddLimit q w)

theorem seed_bit {q : Config} {z : Array Nat} {w i : Nat} (ok : oddOK q z w = true)
    (hi : i<w) : bit z w i = (i == w-1) := by
  simp only [oddOK, Bool.and_eq_true, beq_iff_eq] at ok
  have h := ok.1
  simp only [bit, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, h]
  rw [Nat.shiftLeft_eq]
  by_cases e : i=w-1 <;> simp [Nat.testBit_two_pow, e, Ne.symm]

theorem odd_step {q : Config} {z : Array Nat} {w i : Nat} (ok : oddOK q z w = true)
    (hw : 0<w) (hi : w≤i) (hbound : i<q.bound/2) :
    bit z w i = one4 (decide (2≤i) && bit z w (i-2))
      (decide (q.b≤i) && bit z w (i-q.b)) (decide (q.c≤i) && bit z w (i-q.c))
      (decide (q.d≤i) && bit z w (i-q.d)) := by
  have low : 0 < i/w := Nat.div_pos hi hw
  have high : i/w ≤ oddLimit q w :=
    Nat.div_le_div_right (show i≤q.bound/2-1 by omega)
  simp only [oddOK, Bool.and_eq_true] at ok
  have r := allN_at ok.2 (i := i/w-1) (by omega)
  simp only [beq_iff_eq] at r
  rw [show i/w-1+1=i/w by omega] at r
  have he : i/w*w + i%w = i := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i w
  change (row z (i/w)).testBit (i%w) = _
  rw [r, exactlyOne_bit]
  simp only [delayed_bit _ (Nat.mod_lt i hw), he]

end Ulam.Packed
