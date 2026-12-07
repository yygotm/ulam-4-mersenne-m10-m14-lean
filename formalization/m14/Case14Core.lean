import WindowFast

namespace Ulam.Packed

-- A delayed row below its first possible bit is zero. Skip the giant shift.
def clippedDelay14 (z : Array Nat) (w s delay : Nat) : Nat :=
  if s+w≤delay then 0 else delayed z w s delay

theorem clippedDelay14_eq (z : Array Nat) (w s delay : Nat) :
    clippedDelay14 z w s delay = delayed z w s delay := by
  unfold clippedDelay14
  split
  next hd =>
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i<w
    · rw [delayed_bit z hi]
      simp [show ¬ delay≤s+i by omega]
    · unfold delayed
      split
      · simp [slice_bits, hi]
      · simp [Nat.testBit_and, mask, hi]
  next => rfl

def clippedOdd14OK (q : Config) (z : Array Nat) (w : Nat) : Bool :=
  (row z 0 == 1 <<< (w-1)) &&
    allN (fun j =>
      let s := (j+1)*w
      row z (j+1) == exactlyOne (clippedDelay14 z w s 2) (clippedDelay14 z w s q.b)
        (clippedDelay14 z w s q.c) (clippedDelay14 z w s q.d)) (oddLimit q w)

theorem clippedOdd14OK_eq (q : Config) (z : Array Nat) (w : Nat) :
    clippedOdd14OK q z w = oddOK q z w := by
  simp only [clippedOdd14OK, oddOK, clippedDelay14_eq]

-- Up to 256 of the same kind of probes used in the smaller examples.
def probes14 (q : Config) (z : Array Nat) (w : Nat) : List Nat :=
  distinctProbes (((List.range 4096).map (fun j => q.d + (j*65537)%q.d)).filter (bit z w))
    |>.take 256

theorem probes14_distinct (q : Config) (z : Array Nat) (w : Nat) :
    (probes14 q z w).Nodup := by
  unfold probes14
  exact (distinctProbes_nodup _).take

def middle14OK (q : Config) (z : Array Nat) (w : Nat) : Bool :=
  intervalOK z w (middleStart q) (q.bound/2) (probes14 q z w)

@[noinline] def logCheck14 (label : String) (ok : Bool) : Bool :=
  dbg_trace label ++ (if ok then " PASS" else " FAIL")
  ok

private theorem logCheck14_eq (label : String) (ok : Bool) : logCheck14 label ok = ok := rfl

@[noinline] def base14OK (q : Config) (w k : Nat) : Bool :=
  let z := generate q w w.log2
  dbg_trace "generated full odd table for base"
  logCheck14 "odd recurrence" (clippedOdd14OK q z w) &&
  logCheck14 "near finite interval" (nearOK q z w k) &&
  logCheck14 "far finite interval" (middle14OK q z w) &&
  logCheck14 "exact prefix convolution" (prefixOK q z w k)

theorem candidate_spec14 {q : Config} {z : Array Nat} {w k wd : Nat} (valid : Valid q)
    (g : Geometry q w k wd) (odd : oddOK q z w = true)
    (prefixCert : prefixOK q z w k = true) (near : nearOK q z w k = true)
    (middle : middle14OK q z w = true) (n : Nat) (hn : n≤q.bound) :
    candidate q z w n = true ↔ n=4 ∨ n=q.v ∨ (q.v<n ∧ Unique (candidate q z w) n) := by
  have ord := valid.ordered
  have seed := valid.seed
  have oddSeed := valid.odd
  have hw := g.widthPositive
  have hv := g.seedIndex
  have hl := g.lastEven
  have hs := g.afterSeed
  rcases Nat.mod_two_eq_zero_or_one n with even|oddN
  · have ne : n≠q.v := by omega
    by_cases low : n≤q.v
    · have isFour : n∈q.evens ↔ n=4 := by
        simp [Config.evens]
        omega
      rw [even_mem even, isFour]
      simp [ne, show ¬q.v<n by omega]
    · have gt : q.v<n := by omega
      have neFour : n≠4 := by omega
      simp only [ne, neFour, gt, false_or, true_and]
      let h := n/2
      have eqn : n=2*h := by dsimp [h]; omega
      by_cases small : h≤2^k
      · have idx : h-1<2^k := by dsimp [h] at *; omega
        have rep : 2*(h-1+1)=n := by omega
        simpa only [rep] using prefix_sound g.evensDistinct prefixCert idx (by rwa [rep])
      · have excluded : n∉q.evens := by
          simp [Config.evens]
          omega
        have notUnique : ¬ Unique (candidate q z w) n := by
          by_cases within : h≤4*q.d
          · rw [eqn]
            exact interval_sound hw (nearProbes_distinct q z w) near (by omega) within
          · rw [eqn]
            exact interval_sound hw (probes14_distinct q z w) middle
              (by unfold middleStart; omega) (by dsimp [h]; omega)
        rw [even_mem even]
        simp [excluded, notUnique]
  · have ne : n≠4 := by omega
    let i := n/2
    have eqn : n=2*i+1 := by dsimp [i]; omega
    by_cases low : n≤q.v
    · have small : i<w := by omega
      change (if n%2=0 then q.evens.contains n else bit z w (n/2)) = true ↔ _
      rw [ite_eq_right (by omega : n%2≠0), seed_bit odd small]
      simp [ne, show ¬q.v<n by omega, show i=w-1 ↔ n=q.v by omega]
    · have hs : w≤i := by omega
      have hi : i<q.bound/2 := by
        have evenBound : q.bound%2=0 := by unfold Config.bound; omega
        omega
      have gt : q.v<n := by omega
      simp only [ne, show n≠q.v by omega, gt, false_or, true_and]
      change (if n%2=0 then q.evens.contains n else bit z w (n/2)) = true ↔ _
      rw [ite_eq_right (by omega : n%2≠0), odd_step odd hw hs hi, eqn]
      exact odd_unique valid g.lagsDistinct

theorem agreement14 {q : Config} {z : Array Nat} {w k wd : Nat} (valid : Valid q)
    (g : Geometry q w k wd) (odd : oddOK q z w = true)
    (prefixCert : prefixOK q z w k = true) (near : nearOK q z w k = true)
    (middle : middle14OK q z w = true) (n : Nat) (hn : n≤q.bound) :
    U q.v n ↔ candidate q z w n = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [u_spec, candidate_spec14 valid g odd prefixCert near middle n hn]
    apply or_congr_right
    apply or_congr_right
    apply and_congr_right
    intro _
    have equiv (a : Nat) : Rep q.v n a ↔ pair (candidate q z w) n a = true := by
      simp only [Rep, pair, Bool.and_eq_true, decide_eq_true_eq]
      by_cases hp : 0<a ∧ a<n-a
      · rw [ih a (by omega) (by omega), ih (n-a) (by omega) (by omega)]
        grind
      · grind
    simp only [Unique, ←equiv]


-- The positive check and the one-fewer-round negative use the same history.
def countedRounds14 (q : Config) (initial : Nat) : Nat → Nat
  | 0 => initial
  | t+1 =>
    let prev := countedRounds14 q initial t
    if (t+1)%4 == 0 then
      dbg_trace s!"propagation begins round {t+1}"
      nextMarks q prev
    else nextMarks q prev

theorem countedRounds14_eq (q : Config) (initial : Nat) (t : Nat) :
    countedRounds14 q initial t = sharedRounds q initial t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [countedRounds14, sharedRounds, ih]
    split <;> rfl

def coreMarked14 (q : Config) (marks : Nat) : Bool :=
  ((marks >>> (q.length/2)) &&& mask q.d) == mask q.d

@[noinline] def window14OK (q : Config) (w wd s beforeFinal : Nat) : Bool :=
  let z := generate q w w.log2
  let initial := packedWindow z w s wd
  dbg_trace s!"window start {s}"
  let prev := countedRounds14 q initial beforeFinal
  logCheck14 "reject one fewer propagation round" (!coreMarked14 q prev) &&
    logCheck14 "complete central block" (coreMarked14 q (nextMarks q prev))

theorem window14OK_spec {q : Config} {w wd s t : Nat} (cert : window14OK q w wd s t = true) :
    sharedBlockOK q w wd s t = false ∧ sharedBlockOK q w wd s (t+1) = true := by
  simp only [window14OK, dbgTrace, logCheck14_eq, countedRounds14_eq, Bool.and_eq_true,
    Bool.not_eq_true'] at cert
  simpa only [sharedBlockOK, sharedCheck, sharedRounds, coreMarked14] using cert

theorem even_terms14_from (q : Config) {w k wd l r : Nat} (valid : Valid q)
    (g : Geometry q w k wd) (base : base14OK q w k = true)
    (left : window14OK q w wd q.s l = true)
    (right : window14OK q w wd (q.s+q.length) r = true)
    (n : Nat) (hn : n%2=0) : U q.v n ↔ n∈q.evens := by
  let z := generate q w w.log2
  change (clippedOdd14OK q z w && nearOK q z w k && middle14OK q z w && prefixOK q z w k) = true at base
  simp only [Bool.and_eq_true, clippedOdd14OK_eq] at base
  obtain ⟨⟨⟨odd, near⟩, middle⟩, prefixCert⟩ := base
  apply even_terms_from q valid (A := candidate q z w) (initial := fun s => packedWindow z w s wd)
    (agreement14 valid g odd prefixCert near middle) (fun _ h => even_mem h) _
    ((sharedBlockOK_eq q valid w wd q.s (l+1)) ▸ (window14OK_spec left).2)
    ((sharedBlockOK_eq q valid w wd (q.s+q.length) (r+1)) ▸ (window14OK_spec right).2)
    n hn
  intro s i hi
  rw [packedWindow_bit]
  have h : i<w*2^wd := g.windowLength ▸ hi
  simp [h, candidate, show (2*(s+i)+1)/2=s+i by omega]

end Ulam.Packed
