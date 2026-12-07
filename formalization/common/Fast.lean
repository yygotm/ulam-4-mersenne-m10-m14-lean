import OddPairs

namespace Ulam.Packed

structure Geometry (q : Config) (w prefixDepth windowDepth : Nat) : Prop where
  widthPositive : 0<w
  seedIndex : q.v=2*(w-1)+1
  afterSeed : q.v<2*q.b
  lastEven : q.d≤2^prefixDepth
  evensDistinct : q.evens.Nodup
  lagsDistinct : q.lags.Nodup
  windowLength : q.length=w*2^windowDepth

@[noinline] def packedBaseOK (q : Config) (w prefixDepth : Nat) : Bool :=
  let z := generate q w w.log2
  oddOK q z w && prefixOK q z w prefixDepth && nearOK q z w prefixDepth && middleOK q z w

def packedBlockOK (q : Config) (w windowDepth s steps : Nat) : Bool :=
  let z := generate q w w.log2
  blockOKFrom q (packedWindow z w s windowDepth) steps

theorem candidate_spec {q : Config} {z : Array Nat} {w k wd : Nat} (valid : Valid q)
    (g : Geometry q w k wd) (odd : oddOK q z w = true)
    (prefixCert : prefixOK q z w k = true) (near : nearOK q z w k = true)
    (middle : middleOK q z w = true) (n : Nat) (hn : n≤q.bound) :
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
            exact interval_sound hw (probes_distinct q z w) middle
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

theorem agreement {q : Config} {z : Array Nat} {w k wd : Nat} (valid : Valid q)
    (g : Geometry q w k wd) (odd : oddOK q z w = true)
    (prefixCert : prefixOK q z w k = true) (near : nearOK q z w k = true)
    (middle : middleOK q z w = true) (n : Nat) (hn : n≤q.bound) :
    U q.v n ↔ candidate q z w n = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [u_spec, candidate_spec valid g odd prefixCert near middle n hn]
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

theorem packed_even_terms (q : Config) {w k wd l r : Nat} (valid : Valid q)
    (g : Geometry q w k wd) (cert : packedBaseOK q w k = true)
    (left : packedBlockOK q w wd q.s l = true)
    (right : packedBlockOK q w wd (q.s+q.length) r = true)
    (n : Nat) (hn : n%2=0) : U q.v n ↔ n∈q.evens := by
  let z := generate q w w.log2
  change (oddOK q z w && prefixOK q z w k && nearOK q z w k && middleOK q z w) = true at cert
  simp only [Bool.and_eq_true] at cert
  obtain ⟨⟨⟨odd, prefixCert⟩, near⟩, middle⟩ := cert
  apply even_terms_from q valid (A := candidate q z w) (initial := fun s => packedWindow z w s wd)
    (agreement valid g odd prefixCert near middle) (fun _ h => even_mem h) _ left right n hn
  intro s i hi
  rw [packedWindow_bit]
  have h : i<w*2^wd := g.windowLength ▸ hi
  simp [h, candidate, show (2*(s+i)+1)/2=s+i by omega]

end Ulam.Packed
