import Blocks
namespace Ulam
set_option maxRecDepth 4096
attribute [local irreducible] U prefixTable oddTable

def Cover (q : Config) (m : Nat) :=
  ∀ e, e<m → e%2=0 → (U q.v e ↔ e ∈ q.evens)

theorem lag_of_even (q : Config) {e : Nat} (he : e ∈ q.evens) :
    ∃ k ∈ q.lags, e=2*k := by
  simp [Config.evens] at he
  rcases he with h|h|h|h
  · exact ⟨2,by simp [Config.lags],by omega⟩
  · exact ⟨q.b,by simp [Config.lags],h⟩
  · exact ⟨q.c,by simp [Config.lags],h⟩
  · exact ⟨q.d,by simp [Config.lags],h⟩

theorem even_of_lag (q : Config) {k : Nat} (hk : k ∈ q.lags) : 2*k ∈ q.evens := by
  simp [Config.lags] at hk
  rcases hk with h|h|h|h <;> simp [h,Config.evens]

theorem rep_lag {q : Config} {n a m : Nat} (hc : Cover q m) (hn : n<m) (ho : n%2=1)
    (h : Rep q.v n a) : ∃ k ∈ q.lags, U q.v (n-2*k) ∧ a = min (2*k) (n-2*k) := by
  obtain ⟨ha,hab,hua,hub⟩ := h
  by_cases he : a%2=0
  · obtain ⟨k,hk,heq⟩ := lag_of_even q ((hc a (by omega) he).mp hua)
    exact ⟨k,hk,by simpa [← heq] using hub,by omega⟩
  · obtain ⟨k,hk,heq⟩ := lag_of_even q ((hc (n-a) (by omega) (by omega)).mp hub)
    exact ⟨k,hk,by rwa [show n-2*k=a by omega],by omega⟩

theorem makeRep {v n x y : Nat} (hx : 0<x) (hy : 0<y) (hd : x≠y)
    (hs : x+y=n) (ux : U v x) (uy : U v y) : Rep v n (min x y) := by
  unfold Rep
  by_cases h : x≤y
  · rw [Nat.min_eq_left h, show n-x=y by omega]
    exact ⟨hx,by omega,ux,uy⟩
  · rw [Nat.min_eq_right (by omega : y≤x), show n-y=x by omega]
    exact ⟨hy,by omega,uy,ux⟩

theorem forceZero {q : Config} (valid : Valid q) {m n : Nat} (hc : Cover q m)
    (hn : n<m) (hl : 2*q.d<n) (ho : n%2=1)
    {d : Nat} (hd : d ∈ q.offsets)
    (other : ∀ k ∈ q.offsets, k≠d → ¬ U q.v (n-2*k)) : ¬ U q.v (n-2*d) := by
  have ord := valid.ordered
  have seed := valid.gap
  intro active
  by_cases h0 : d=0
  · subst d
    simp at active
    rcases (u_spec q.v n).mp active with h|h|⟨_,a,hr,_⟩
    · omega
    · omega
    · obtain ⟨k,hk,hbit,_⟩ := rep_lag hc hn ho hr
      exact other k (List.mem_cons_of_mem _ hk) (by simp [Config.lags] at hk; omega) hbit
  · have hd' : d ∈ q.lags := (List.mem_cons.mp hd).resolve_left h0
    have ub := offset_le q valid hd
    have known := (hc (2*d) (by omega) (by omega)).mpr (even_of_lag q hd')
    have hp := makeRep (n:=n) (x:=2*d) (y:=n-2*d) (by omega) (by omega)
      (by omega) (by omega) known active
    have un : U q.v n := (u_spec q.v n).mpr (Or.inr (Or.inr ⟨by omega,_,hp,by
      intro a ha
      obtain ⟨k,hk,hbit,heq⟩ := rep_lag hc hn ho ha
      by_cases e : k=d
      · simpa [e] using heq
      · exact False.elim (other k (List.mem_cons_of_mem _ hk) e hbit)⟩))
    exact other 0 (by simp [Config.offsets]) (by omega) (by simpa using un)

theorem noGap {q : Config} (valid : Valid q) {m : Nat} (hc : Cover q m) (h : Nat)
    (bound : 2*(h+q.d-1)+1<m)
    (zeros : ∀ j, h≤j → j<h+q.d → ¬ U q.v (2*j+1)) : False := by
  have ord := valid.ordered
  induction h with
  | zero =>
    have odd := valid.odd
    have gap := valid.gap
    have seed := (u_spec q.v q.v).mpr (Or.inr (Or.inl rfl))
    exact zeros (q.v/2) (by omega) (by omega) (by rwa [show 2*(q.v/2)+1=q.v by omega])
  | succ h ih =>
    apply ih (by omega)
    intro j lo hi
    by_cases eqn : j=h
    · subst j
      let n := 2*(h+q.d)+1
      have zero := forceZero valid (n:=n) hc (by dsimp [n]; omega) (by dsimp [n]; omega)
        (by dsimp [n]; omega) (d:=q.d) (by simp [Config.offsets,Config.lags]) (by
          intro k hk ne
          have small := offset_le q valid hk
          have zz := zeros (h+q.d-k) (by omega) (by omega)
          rwa [show n-2*k=2*(h+q.d-k)+1 by dsimp [n]; omega])
      rwa [show n-2*q.d=2*h+1 by dsimp [n]; omega] at zero
    · exact zeros j (by omega) (by omega)

theorem blockPairFrom {q : Config} (valid : Valid q) {A : Nat → Bool}
    (bounded : ∀ n, n≤q.bound → (U q.v n ↔ A n = true)) {m s k initial : Nat}
    (bits : ∀ i<q.length, initial.testBit i = A (2*(s+i)+1))
    (hc : Cover q m) (hm : q.bound<m) (he : m%2=0)
    (hs : s≤q.s+q.length) (cert : blockOKFrom q initial k = true) :
    ∃ i, i<q.length ∧ U q.v (2*(s+i)+1) ∧ U q.v (m-(2*(s+i)+1)) := by
  classical
  apply Classical.byContradiction
  intro noPair
  unfold Config.bound at hm
  have room := valid.room
  have ord := valid.ordered
  let P := fun i => ¬ U q.v (m-(2*(s+i)+1))
  have seed : ∀ i, i<q.length → initial.testBit i = true → P i := by
    intro i hi hb hu
    exact noPair ⟨i,hi,(bounded _ (by unfold Config.bound; omega)).mpr ((bits i hi) ▸ hb),hu⟩
  have rule : ∀ p, p+q.d<q.length → ∀ d ∈ q.offsets,
      (∀ j ∈ q.offsets, j≠d → P (p+j)) → P (p+d) := by
    intro p hp d hd other
    let n := m-(2*(s+p)+1)
    have hh := forceZero valid (n:=n) hc (by dsimp [n]; omega) (by dsimp [n]; omega)
      (by dsimp [n]; omega) (d:=d) hd (by
        intro j hj ne
        have hz := other j hj ne
        change ¬ U q.v (m-(2*(s+(p+j))+1)) at hz
        rwa [show n-2*j=m-(2*(s+(p+j))+1) by dsimp [n]; omega])
    change ¬ U q.v (m-(2*(s+(p+d))+1))
    rwa [show n-2*d=m-(2*(s+(p+d))+1) by dsimp [n]; omega] at hh
  have marked (j : Nat) (hj : j<q.d) : P (q.length/2+j) :=
    propagateFrom q valid initial P seed rule k _ (by omega) (block_bits_from q cert hj)
  let top := s+q.length/2+q.d-1
  let h := m/2-1-top
  have htop : top=s+q.length/2+q.d-1 := rfl
  have hh : h=m/2-1-top := rfl
  apply noGap valid hc h (by omega)
  intro j hj hj'
  have zz := marked (h+q.d-1-j) (by omega)
  change ¬ U q.v (m-(2*(s+(q.length/2+(h+q.d-1-j)))+1)) at zz
  rwa [show m-(2*(s+(q.length/2+(h+q.d-1-j)))+1)=2*j+1 by omega] at zz

theorem even_terms_from (q : Config) (valid : Valid q)
    {A : Nat → Bool} {initial : Nat → Nat}
    (bounded : ∀ n, n≤q.bound → (U q.v n ↔ A n = true))
    (evenA : ∀ n, n%2=0 → (A n = true ↔ n ∈ q.evens))
    (bits : ∀ s i, i<q.length → (initial s).testBit i = A (2*(s+i)+1))
    {t₀ t₁ : Nat}
    (left : blockOKFrom q (initial q.s) t₀ = true)
    (right : blockOKFrom q (initial (q.s+q.length)) t₁ = true)
    (n : Nat) (hn : n%2=0) : U q.v n ↔ n ∈ q.evens := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n ≤ q.bound
    · exact (bounded n small).trans (evenA n hn)
    · have hc : Cover q n := fun e he hp => ih e he hp
      obtain ⟨i,hi,ua,ub⟩ := blockPairFrom valid bounded (bits q.s) hc (by omega) hn (by omega) left
      obtain ⟨j,hj,uc,ud⟩ := blockPairFrom valid bounded (bits (q.s+q.length)) hc (by omega) hn (Nat.le_refl _) right
      unfold Config.bound at small
      have r1 : Rep q.v n (2*(q.s+i)+1) := ⟨by omega,by omega,ua,ub⟩
      have r2 : Rep q.v n (2*(q.s+q.length+j)+1) := ⟨by omega,by omega,uc,ud⟩
      have gap := valid.gap
      have room := valid.room
      have ord := valid.ordered
      constructor
      · intro u
        rcases (u_spec q.v n).mp u with h|h|⟨_,a,_,uniq⟩
        · omega
        · omega
        · have h1 := uniq _ r1
          have h2 := uniq _ r2
          omega
      · intro he
        simp [Config.evens] at he
        omega

theorem even_terms_of (q : Config) (valid : Valid q)
    (base : baseOK q = true) {t₀ t₁ : Nat}
    (left : blockOK q q.s t₀ = true) (right : blockOK q (q.s+q.length) t₁ = true)
    (n : Nat) (hn : n%2=0) : U q.v n ↔ n ∈ q.evens := by
  exact even_terms_from q valid (initial := fun s => window q s (oddTable q))
    (bounded_agreement q base)
    (by intro n hn; simp [member, hn])
    (by intro s i hi; simp [window, pack_bit, show i<2^q.width from hi])
    left right n hn

end Ulam
