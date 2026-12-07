import Finite
namespace Ulam

theorem pack_bit (f : Nat → Bool) (s k i : Nat) :
    (pack f s k).testBit i = (decide (i<2^k) && f (s+i)) := by
  induction k generalizing s i with
  | zero =>
    by_cases h : i=0
    · subst i; cases hs : f s <;> simp [pack,hs]
    · have hi : ¬ i<1 := by omega
      have hb : Nat.testBit 1 i = false := by
        have hh := @Nat.testBit_two_pow 0 i
        simpa [Ne.symm h] using hh
      cases hs : f s <;> simp [pack,hs,hi,hb]
  | succ k ih =>
    simp only [pack, Nat.testBit_or, Nat.testBit_shiftLeft, ih, Nat.pow_succ]
    by_cases lo : i<2^k
    · simp [lo,show ¬i≥2^k by omega,show i<2^k*2 by omega]
    · simp [lo,show i≥2^k by omega,show (i-2^k<2^k) ↔ i<2^k*2 by omega,
        show s+2^k+(i-2^k)=s+i by omega] <;> rfl

def common (marks skip allowed : Nat) : List Nat → Nat
  | [] => allowed
  | k :: ks => if k=skip then common marks skip allowed ks
                else (marks >>> k) &&& common marks skip allowed ks

def additions (marks allowed : Nat) (offsets : List Nat) : List Nat → Nat
  | [] => 0
  | k :: ks => (common marks k allowed offsets <<< k) ||| additions marks allowed offsets ks

def roundsFrom (q : Config) (initial : Nat) : Nat → Nat
  | 0 => initial
  | t+1 => let prev := roundsFrom q initial t
           prev ||| additions prev (mask (q.length-q.d)) q.offsets q.offsets

def blockOKFrom (q : Config) (initial steps : Nat) :=
  let marks := roundsFrom q initial steps
  ((marks >>> (q.length/2)) &&& mask q.d) == mask q.d

def window (q : Config) (s : Nat) (xs : ByteArray) : Nat :=
  pack (fun i => member q xs (2*(s+i)+1)) 0 q.width

@[noinline] def blockOK (q : Config) (s steps : Nat) :=
  blockOKFrom q (window q s (oddTable q)) steps

theorem common_bits {marks d allowed p : Nat} {ks : List Nat}
    (h : (common marks d allowed ks).testBit p = true) :
    allowed.testBit p = true ∧ ∀ k ∈ ks, k≠d → marks.testBit (p+k) = true := by
  induction ks with
  | nil => simpa [common] using h
  | cons k ks ih =>
    by_cases e : k=d
    · subst k
      simpa [common] using ih (by simpa [common] using h)
    · simp only [common,if_neg e,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at h
      obtain ⟨bound,others⟩ := ih h.2
      refine ⟨bound,?_⟩
      intro a ha ne
      rcases List.mem_cons.mp ha with eq|mem
      · simpa [eq,Nat.add_comm] using h.1
      · exact others a mem ne

theorem addition_bits {marks allowed i : Nat} {offsets ks : List Nat}
    (h : (additions marks allowed offsets ks).testBit i = true) :
    ∃ d ∈ ks, ∃ p, i=p+d ∧ allowed.testBit p = true ∧
      ∀ k ∈ offsets, k≠d → marks.testBit (p+k) = true := by
  induction ks with
  | nil => simp [additions] at h
  | cons d ks ih =>
    simp only [additions,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨hle,hc⟩|rest
    · exact ⟨d,by simp,i-d,by omega,common_bits hc⟩
    · obtain ⟨k,hk,p,hp,hr⟩ := ih rest
      exact ⟨k,by simp [hk],p,hp,hr⟩

theorem offset_le (q : Config) (valid : Valid q) {k : Nat} (hk : k ∈ q.offsets) : k≤q.d := by
  have ord := valid.ordered
  simp [Config.offsets, Config.lags] at hk
  omega

theorem propagateFrom (q : Config) (valid : Valid q) (initial : Nat) (P : Nat → Prop)
    (seed : ∀ i, i<q.length → initial.testBit i = true → P i)
    (rule : ∀ p, p+q.d<q.length → ∀ d ∈ q.offsets, (∀ k ∈ q.offsets, k≠d → P (p+k)) → P (p+d)) :
    ∀ steps i, i<q.length → (roundsFrom q initial steps).testBit i = true → P i := by
  intro steps
  induction steps with
  | zero =>
    intro i hi hb
    exact seed i hi hb
  | succ t ih =>
    intro i hi hb
    simp only [roundsFrom,Nat.testBit_or,Bool.or_eq_true] at hb
    rcases hb with old | added
    · exact ih i hi old
    · obtain ⟨d,hd,p,eqn,hb,others⟩ := addition_bits added
      simp only [mask,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hb
      subst i
      apply rule p (by omega) d hd
      intro k hk ne
      have := offset_le q valid hk
      exact ih _ (by omega) (others k hk ne)

theorem block_bits_from (q : Config) {initial steps : Nat} (cert : blockOKFrom q initial steps = true)
    {j : Nat} (hj : j<q.d) :
    (roundsFrom q initial steps).testBit (q.length/2+j) = true := by
  unfold blockOKFrom at cert
  have eqn := congrArg (fun x : Nat => x.testBit j) (beq_iff_eq.mp cert)
  simpa [mask,hj,Nat.testBit_shiftRight] using eqn

end Ulam
