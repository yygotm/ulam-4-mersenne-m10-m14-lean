import Base
namespace Ulam

structure Config where
  v : Nat
  b : Nat
  c : Nat
  d : Nat
  s : Nat
  width : Nat
  deriving Repr

def Config.length (q : Config) := 2^q.width
def Config.bound (q : Config) := 4*(q.s+2*q.length)
def Config.evens (q : Config) := [4,2*q.b,2*q.c,2*q.d]
def Config.lags (q : Config) := [2,q.b,q.c,q.d]
def Config.offsets (q : Config) := 0 :: q.lags

structure Valid (q : Config) : Prop where
  seed : 4 < q.v
  odd : q.v%2=1
  gap : q.v/2 < q.d
  ordered : 2 < q.b ∧ q.b < q.c ∧ q.c < q.d
  room : q.length/2 + q.d ≤ q.length

def allN (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => if p n then allN p n else false

theorem allN_at {p : Nat → Bool} {n i : Nat} (h : allN p n = true) (hi : i<n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allN] at h
    split at h
    next hp =>
      by_cases e : i=n
      · simpa [e] using hp
      · exact ih h (by omega)
    next => contradiction

-- Bit at local position i in a block of length 2^k.
def pack (f : Nat → Bool) (s : Nat) : Nat → Nat
  | 0 => (f s).toNat
  | k+1 => pack f s k ||| (pack f (s+2^k) k <<< 2^k)

-- An untrusted proposal. Its membership decisions are verified below.
@[noinline] def oddTable (q : Config) : ByteArray := Id.run do
  let size := q.bound/2
  let mut xs := ByteArray.emptyWithCapacity size
  for i in [0:size] do
    let mut y : UInt8 := 0
    if i == q.v/2 then y := 1
    else if q.v/2 < i then
      let a := if i≥2 then xs[i-2]! else 0
      let b := if i≥q.b then xs[i-q.b]! else 0
      let c := if i≥q.c then xs[i-q.c]! else 0
      let d := if i≥q.d then xs[i-q.d]! else 0
      if a+b+c+d == 1 then y := 1
    xs := xs.push y
  return xs

def member (q : Config) (xs : ByteArray) (n : Nat) : Bool :=
  if n%2=0 then q.evens.contains n else xs[n/2]?.getD 0 == 1

def pair (A : Nat → Bool) (n a : Nat) : Bool :=
  decide (0<a ∧ a<n-a) && A a && A (n-a)

def Unique (A : Nat → Bool) (n : Nat) : Prop :=
  ∃ a, pair A n a = true ∧ ∀ b, pair A n b = true → b=a

def oneList (p : Nat → Bool) (xs : List Nat) : Bool :=
  xs.any fun a => p a && xs.all fun b => !p b || b == a

theorem oneList_spec {p : Nat → Bool} {xs : List Nat}
    (covers : ∀ a, p a = true → a ∈ xs) :
    oneList p xs = true ↔ ∃ a, p a = true ∧ ∀ b, p b = true → b=a := by
  simp only [oneList, List.any_eq_true, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · rintro ⟨a,_,ha,hh⟩
    exact ⟨a,ha, fun b hb => (hh b (covers b hb)).resolve_left (by simp [hb])⟩
  · rintro ⟨a,ha,hh⟩
    exact ⟨a,covers a ha,ha,fun b _ => by cases hb : p b <;> simp_all⟩

def twoList (p : Nat → Bool) (xs : List Nat) : Bool :=
  match xs.find? p with
  | none => false
  | some a => xs.any fun b => b != a && p b

theorem twoList_sound {p : Nat → Bool} {xs : List Nat} (h : twoList p xs = true) :
    ¬ ∃ a, p a = true ∧ ∀ b, p b = true → b=a := by
  unfold twoList at h
  split at h
  next => contradiction
  next a he =>
    have ha := List.find?_some he
    simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne] at h
    obtain ⟨b,_,hne,hb⟩ := h
    rintro ⟨c,_,uniq⟩
    exact hne ((uniq b hb).trans (uniq a ha).symm)

def mask (k : Nat) := 2^k-1
def intersection (f r h n : Nat) := f &&& (r >>> (h-n)) &&& mask ((n+1)/2)
def singleton (z : Nat) := z == 2^z.log2

theorem singleton_spec (z : Nat) :
    singleton z = true ↔ ∃ a, z.testBit a = true ∧ ∀ b, z.testBit b = true → b=a := by
  simp only [singleton, beq_iff_eq]
  constructor
  · intro eqn
    refine ⟨z.log2,?_,?_⟩
    · conv => lhs; arg 1; rw [eqn]
      exact Nat.testBit_two_pow_self
    · intro b hb
      rw [eqn, Nat.testBit_two_pow] at hb
      exact (of_decide_eq_true hb).symm
  · rintro ⟨a,ha,hh⟩
    have e : z=2^a := Nat.eq_of_testBit_eq (fun i => by
      rw [Nat.testBit_two_pow]
      by_cases hi : i=a
      · simpa [hi] using ha
      · have hn : a≠i := Ne.symm hi
        cases hb : z.testBit i <;> simp_all)
    simp [e]

def masksOK (A : Nat → Bool) (f r h : Nat) :=
  allN (fun i => (f.testBit i == A i) && (r.testBit (h-i) == A i)) (h+1)

theorem intersection_spec {A : Nat → Bool} {f r h n : Nat}
    (cert : masksOK A f r h = true) (zero : A 0 = false) (le : n≤h) :
    singleton (intersection f r h n) = true ↔ Unique A n := by
  have bits (a : Nat) : (intersection f r h n).testBit a = pair A n a := by
    simp only [intersection, mask, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, pair]
    by_cases lt : a < (n+1)/2
    · have fbit := allN_at cert (i:=a) (by omega)
      have rbit := allN_at cert (i:=n-a) (by omega)
      simp only [Bool.and_eq_true, beq_iff_eq] at fbit rbit
      rw [fbit.1, show h-n+a=h-(n-a) by omega, rbit.2]
      by_cases pos : a=0
      · simp [pos,zero]
      · simp [lt,show 0<a ∧ a<n-a by omega]
    · simp [lt,show ¬ (0<a ∧ a<n-a) by omega]
  simp only [singleton_spec, bits, Unique]

def oddChoices (q : Config) (n : Nat) := q.evens.map fun e => min e (n-e)

theorem odd_complete (q : Config) (xs : ByteArray) (n : Nat) (odd : n%2=1)
    (a : Nat) (h : pair (member q xs) n a = true) : a ∈ oddChoices q n := by
  simp only [pair, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,hab⟩,ha⟩,hb⟩ := h
  simp only [oddChoices,List.mem_map]
  by_cases he : a%2=0
  · exact ⟨a, by simpa [member,he] using ha, Nat.min_eq_left (by omega)⟩
  · exact ⟨n-a, by simpa [member, show (n-a)%2=0 by omega] using hb, by omega⟩

-- For an even candidate, two sampled pairs suffice for rejection. Otherwise
-- the bounded symmetric bit intersection counts all pairs in the hard prefix.
def localCheck (q : Config) (A : Nat → Bool) (sample : List Nat) (f r h n : Nat) : Bool :=
  if n == 4 || n == q.v then A n
  else if n ≤ q.v then !A n
  else if n%2=1 then A n == oneList (pair A n) (oddChoices q n)
  else if twoList (pair A n) sample then !A n
  else decide (n≤h) && (A n == singleton (intersection f r h n))

def checked (q : Config) (xs : ByteArray) (sample : List Nat) (f r h : Nat) :=
  let A := member q xs
  !(A 0) && masksOK A f r h && allN (localCheck q A sample f r h) (q.bound+1)

@[noinline] def baseOK (q : Config) : Bool :=
  let xs := oddTable q
  let A := member q xs
  let h := 4*q.d
  let k := h.log2+1
  let f := pack A 0 k
  let r := pack (fun i => decide (i≤h) && A (h-i)) 0 k
  let sample := (List.range (8*q.v+2048)).filter A
  checked q xs sample f r h

theorem checked_spec {q : Config} {xs : ByteArray} {sample f r h}
    (cert : checked q xs sample f r h = true) {n : Nat} (le : n≤q.bound) :
    member q xs n = true ↔ n=4 ∨ n=q.v ∨ (q.v<n ∧ Unique (member q xs) n) := by
  simp only [checked,Bool.and_eq_true,Bool.not_eq_true'] at cert
  obtain ⟨⟨hz,maskCert⟩,localCert⟩ := cert
  have hc := allN_at localCert (i:=n) (by omega)
  unfold localCheck at hc
  split at hc
  next hs => simp only [Bool.or_eq_true,beq_iff_eq] at hs; grind
  next hs =>
    simp only [Bool.or_eq_true,beq_iff_eq,not_or] at hs
    split at hc
    next hv => simp_all [show ¬ q.v<n by omega]
    next hv =>
      have gt : q.v<n := by omega
      simp only [hs.1,hs.2,gt,false_or,true_and]
      split at hc
      next ho =>
        exact (Bool.eq_iff_iff.mp (beq_iff_eq.mp hc)).trans
          (oneList_spec (odd_complete q xs n ho))
      next =>
        split at hc
        next two =>
          have nu := twoList_sound two
          simp_all [Unique]
        next =>
          simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
          exact (Bool.eq_iff_iff.mp hc.2).trans (intersection_spec maskCert hz hc.1)

theorem bounded_agreement (q : Config) (cert : baseOK q = true) (n : Nat) (le : n≤q.bound) :
    U q.v n ↔ member q (oddTable q) n = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [u_spec, checked_spec cert le]
    apply or_congr_right; apply or_congr_right; apply and_congr_right; intro _
    have equiv (a : Nat) : Rep q.v n a ↔ pair (member q (oddTable q)) n a = true := by
      simp only [Rep,pair,Bool.and_eq_true,decide_eq_true_eq]
      by_cases hp : 0<a ∧ a<n-a
      · rw [ih a (by omega) (by omega), ih (n-a) (by omega) (by omega)]
        grind
      · grind
    simp only [Unique, ←equiv]

end Ulam
