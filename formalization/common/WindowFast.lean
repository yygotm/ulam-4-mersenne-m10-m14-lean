import Fast

namespace Ulam.Packed

-- Share the five shifted masks and the partial intersections of each group.
def nextMarks (q : Config) (marks : Nat) : Nat :=
  let allowed := mask (q.length-q.d)
  let a := marks
  let b := marks >>> 2
  let c := marks >>> q.b
  let d := marks >>> q.c
  let e := marks >>> q.d
  let ab := a &&& b
  let cd := c &&& d
  let abe := ab &&& e &&& allowed
  let cde := cd &&& e &&& allowed
  marks ||| (b &&& cde) ||| ((a &&& cde) <<< 2) |||
    ((d &&& abe) <<< q.b) ||| ((c &&& abe) <<< q.c) |||
    ((ab &&& cd &&& allowed) <<< q.d)

private theorem and_swap (x y z : Nat) :
    x &&& (y &&& z) = y &&& (x &&& z) := by
  rw [← Nat.and_assoc, Nat.and_comm x y, Nat.and_assoc]

theorem nextMarks_eq (q : Config) (valid : Valid q) (marks : Nat) :
    nextMarks q marks =
      marks ||| additions marks (mask (q.length-q.d)) q.offsets q.offsets := by
  obtain ⟨hb, hc, hd⟩ := valid.ordered
  have zb : 0≠q.b := by omega
  have zc : 0≠q.c := by omega
  have zd : 0≠q.d := by omega
  have tb : 2≠q.b := by omega
  have tc : 2≠q.c := by omega
  have td : 2≠q.d := by omega
  have bc : q.b≠q.c := by omega
  have bd : q.b≠q.d := by omega
  have cd : q.c≠q.d := by omega
  simp [nextMarks, Config.offsets, Config.lags, additions, common,
    zb, zc, zd, tb, tc, td, bc, bd, cd, Ne.symm,
    Nat.and_assoc, Nat.and_comm, and_swap, Nat.or_assoc]

def sharedRounds (q : Config) (initial : Nat) : Nat → Nat
  | 0 => initial
  | t+1 => nextMarks q (sharedRounds q initial t)

theorem sharedRounds_eq (q : Config) (valid : Valid q) (initial t : Nat) :
    sharedRounds q initial t = roundsFrom q initial t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [sharedRounds, ih, nextMarks_eq q valid, roundsFrom]

def sharedCheck (q : Config) (initial steps : Nat) : Bool :=
  let marks := sharedRounds q initial steps
  ((marks >>> (q.length/2)) &&& mask q.d) == mask q.d

def sharedBlockOK (q : Config) (w windowDepth s steps : Nat) : Bool :=
  let z := generate q w w.log2
  sharedCheck q (packedWindow z w s windowDepth) steps

theorem sharedBlockOK_eq (q : Config) (valid : Valid q) (w windowDepth s steps : Nat) :
    sharedBlockOK q w windowDepth s steps = packedBlockOK q w windowDepth s steps := by
  simp [sharedBlockOK, packedBlockOK, sharedCheck, blockOKFrom, sharedRounds_eq q valid]

end Ulam.Packed
