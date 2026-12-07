import Packed

namespace Ulam.Packed

def candidate (q : Config) (z : Array Nat) (w n : Nat) : Bool :=
  if n%2=0 then q.evens.contains n else bit z w (n/2)

def hit (z : Array Nat) (w s a : Nat) : Nat :=
  if 2*a+2≤s && bit z w a then delayed z w s (a+1) else 0

theorem hit_sound {q : Config} {z : Array Nat} {w s a i : Nat} (hi : i<w)
    (h : (hit z w s a).testBit i = true) :
    pair (candidate q z w) (2*(s+i)) (2*a+1) = true := by
  unfold hit at h
  split at h
  next hh =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    rw [delayed_bit z hi] at h
    simp only [Bool.and_eq_true] at h
    simp only [pair, Bool.and_eq_true, decide_eq_true_eq, candidate]
    rw [ite_eq_right (by omega : (2*a+1)%2≠0), ite_eq_right (by omega : (2*(s+i)-(2*a+1))%2≠0)]
    simpa [show (2*a+1)/2=a by omega, show (2*(s+i)-(2*a+1))/2=s+i-(a+1) by omega,
      show 0<2*a+1 ∧ 2*a+1<2*(s+i)-(2*a+1) by omega] using And.intro hh.2 h.2
  next => simp at h

-- Once every target in a word has two witnesses, the scan can stop.
def cover (f : Nat → Nat) (full : Nat) : List Nat → Nat → Nat → Nat
  | [], _, twice => twice
  | a :: as, seen, twice =>
    if twice == full then twice
    else
      let hits := f a
      cover f full as (seen ||| hits) (twice ||| (seen &&& hits))

def TwoHits (f : Nat → Nat) (i : Nat) : Prop :=
  ∃ a b, a≠b ∧ (f a).testBit i = true ∧ (f b).testBit i = true

theorem cover_sound {f : Nat → Nat} {full i one two : Nat} {xs : List Nat}
    (distinct : xs.Nodup)
    (seen : one.testBit i = true → ∃ a, a ∉ xs ∧ (f a).testBit i = true)
    (twice : two.testBit i = true → TwoHits f i)
    (ok : (cover f full xs one two).testBit i = true) : TwoHits f i := by
  induction xs generalizing one two with
  | nil => exact twice ok
  | cons a as ih =>
    have nd := List.nodup_cons.mp distinct
    simp only [cover] at ok
    split at ok
    · exact twice ok
    · apply ih nd.2 _ _ ok
      · simp only [Nat.testBit_or, Bool.or_eq_true]
        rintro (h|h)
        · obtain ⟨b, hb, hit⟩ := seen h
          exact ⟨b, fun e => hb (List.mem_cons_of_mem _ e), hit⟩
        · exact ⟨a, nd.1, h⟩
      · simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
        rintro (h|⟨h, hit⟩)
        · exact twice h
        · obtain ⟨b, hb, hit'⟩ := seen h
          exact ⟨a, b, fun eqn => hb (eqn ▸ List.mem_cons_self), hit, hit'⟩

def distinctProbes : List Nat → List Nat
  | [] => []
  | a :: as =>
    let rest := distinctProbes as
    if a ∈ rest then rest else a :: rest

theorem distinctProbes_nodup (xs : List Nat) : (distinctProbes xs).Nodup := by
  induction xs with
  | nil => simp [distinctProbes]
  | cons x xs ih =>
    simp only [distinctProbes]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption, ih⟩

def probes (q : Config) (z : Array Nat) (w : Nat) : List Nat :=
  distinctProbes (((List.range 4096).map (fun j => q.d + (j*65537)%q.d)).filter (bit z w))
    |>.take 64

theorem probes_distinct (q : Config) (z : Array Nat) (w : Nat) :
    (probes q z w).Nodup := by
  unfold probes
  exact (distinctProbes_nodup _).take

def middleStart (q : Config) : Nat := 4*q.d+1

@[noinline] def intervalOK (z : Array Nat) (w lo hi : Nat) (sample : List Nat) : Bool :=
  allN (fun j =>
    let s := lo+w*j
    let full := mask (min w (hi+1-s))
    ((cover (hit z w s) full sample 0 0) &&& full) == full) ((hi-lo)/w+1)

theorem interval_sound {q : Config} {z : Array Nat} {w n lo hi : Nat} {sample : List Nat}
    (hw : 0<w) (nd : sample.Nodup)
    (ok : intervalOK z w lo hi sample = true) (lower : lo≤n) (upper : n≤hi) :
    ¬ Unique (candidate q z w) (2*n) := by
  let j := (n-lo)/w
  let i := (n-lo)%w
  let s := lo+w*j
  have he : s+i=n := by
    have hm := Nat.div_add_mod (n-lo) w
    dsimp [s, j, i]
    omega
  have hj : j<(hi-lo)/w+1 :=
    Nat.lt_succ_of_le (Nat.div_le_div_right (show n-lo≤hi-lo by omega))
  have hi' : i<w := Nat.mod_lt _ hw
  have hf : i<min w (hi+1-s) := by omega
  have h := allN_at ok (i := j) hj
  simp only [beq_iff_eq] at h
  have hb := congrArg (fun x : Nat => x.testBit i) h
  have htwo : (cover (hit z w s) (mask (min w (hi+1-s))) sample 0 0).testBit i = true := by
    simpa [s, mask, hf, Nat.testBit_and] using hb
  obtain ⟨a, b, ne, ha, hb⟩ := cover_sound nd (by simp) (by simp) htwo
  have pa := hit_sound (q := q) hi' ha
  have pb := hit_sound (q := q) hi' hb
  rw [he] at pa pb
  rintro ⟨_, _, unique⟩
  have e := (unique _ pa).trans (unique _ pb).symm
  omega

def nearProbes (q : Config) (z : Array Nat) (w : Nat) : List Nat :=
  let count := 8*(q.v+1)
  let early := (List.range count).filter (bit z w)
  let spread := (List.range 8192).map (fun j => (j*65537)%(q.d/2))
  early ++ ((distinctProbes spread).filter (fun i => decide (count≤i) && bit z w i))

theorem nearProbes_distinct (q : Config) (z : Array Nat) (w : Nat) :
    (nearProbes q z w).Nodup := by
  unfold nearProbes
  apply List.nodup_append.mpr
  refine ⟨List.Pairwise.filter _ List.nodup_range, List.Pairwise.filter _ (distinctProbes_nodup _), ?_⟩
  intro a ha b hb he
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at ha hb
  omega

def nearOK (q : Config) (z : Array Nat) (w k : Nat) : Bool :=
  intervalOK z w (2^k+1) (4*q.d) (nearProbes q z w)

def middleOK (q : Config) (z : Array Nat) (w : Nat) : Bool :=
  intervalOK z w (middleStart q) (q.bound/2) (probes q z w)

end Ulam.Packed
