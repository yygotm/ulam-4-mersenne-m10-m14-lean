import Case14Defs

namespace Ulam.Packed

-- 2^32 - 64 fits the runtime's unsigned exponent and is limb-aligned.
private def shiftQuantum14 : Nat := 4294967232

attribute [local irreducible] shiftQuantum14

private def repeatShl14 (stride x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => repeatShl14 stride (x <<< stride) k

private theorem repeatShl14_eq (stride x k : Nat) :
    repeatShl14 stride x k = x <<< (stride*k) := by
  induction k generalizing x with
  | zero => change x = x <<< (stride*0); simp
  | succ k ih =>
    change repeatShl14 stride (x <<< stride) k = x <<< (stride*(k+1))
    rw [ih]
    simp only [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_succ, Nat.mul_assoc]
    rw [Nat.mul_comm (2^stride)]

private def repeatShr14 (stride x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => repeatShr14 stride (x >>> stride) k

private theorem repeatShr14_eq (stride x k : Nat) :
    repeatShr14 stride x k = x >>> (stride*k) := by
  induction k generalizing x with
  | zero => change x = x >>> (stride*0); simp
  | succ k ih =>
    change repeatShr14 stride (x >>> stride) k = x >>> (stride*(k+1))
    rw [ih, ← Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm]

def wideShl14 (x n : Nat) : Nat :=
  if n≤4294967295 then x <<< n
  else repeatShl14 shiftQuantum14 (x <<< (n%shiftQuantum14)) (n/shiftQuantum14)

theorem wideShl14_eq (x n : Nat) : wideShl14 x n = x <<< n := by
  unfold wideShl14
  split
  · rfl
  · rw [repeatShl14_eq]
    have hn : n%shiftQuantum14 + shiftQuantum14*(n/shiftQuantum14) = n :=
      Nat.mod_add_div n shiftQuantum14
    calc
      (x <<< (n%shiftQuantum14)) <<< (shiftQuantum14*(n/shiftQuantum14)) =
          x <<< (n%shiftQuantum14 + shiftQuantum14*(n/shiftQuantum14)) := by
        simp only [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_assoc]
      _ = x <<< n := congrArg (fun a => x <<< a) hn

def wideShr14 (x n : Nat) : Nat :=
  if n≤4294967295 then x >>> n
  else repeatShr14 shiftQuantum14 (x >>> (n%shiftQuantum14)) (n/shiftQuantum14)

theorem wideShr14_eq (x n : Nat) : wideShr14 x n = x >>> n := by
  unfold wideShr14
  split
  · rfl
  · rw [repeatShr14_eq, ← Nat.shiftRight_add, Nat.mod_add_div]

def widePow14 (n : Nat) : Nat :=
  if n≤4294967295 then 2^n else wideShl14 1 n

theorem widePow14_eq (n : Nat) : widePow14 n = 2^n := by
  unfold widePow14
  split
  · rfl
  · simp [wideShl14_eq, Nat.shiftLeft_eq]

def wideBalanced14 (width : Nat) (f : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => f s
  | k+1 => wideBalanced14 width f s k +
      wideShl14 (wideBalanced14 width f (s+2^k) k) (width*2^k)

theorem wideBalanced14_eq (width : Nat) (f : Nat → Nat) (s k : Nat) :
    wideBalanced14 width f s k = Convolution.balanced width f s k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [wideBalanced14, Convolution.balanced, ih, wideShl14_eq]

def wideAllDigits14 (width : Nat) (p : Nat → Nat → Bool) (s x : Nat) : Nat → Bool
  | 0 => p s (x % 2^width)
  | k+1 =>
    wideAllDigits14 width p s (x % widePow14 (width*2^k)) k &&
      wideAllDigits14 width p (s+2^k) (wideShr14 x (width*2^k)) k

theorem wideAllDigits14_eq (width : Nat) (p : Nat → Nat → Bool) (s x k : Nat) :
    wideAllDigits14 width p s x k = allDigits width p s x k := by
  induction k generalizing s x with
  | zero => rfl
  | succ k ih => simp only [wideAllDigits14, allDigits, ih, widePow14_eq, wideShr14_eq]

@[noinline] def widePrefix14OK (q : Config) (z : Array Nat) (w k : Nat) : Bool :=
  let encoded := wideBalanced14 (k+1) (fun i => (bit z w i).toNat) 0 k
  dbg_trace "prefix integer encoded"
  let square := encoded*encoded
  dbg_trace "prefix integer squared"
  wideAllDigits14 (k+1) (compareEven q z w) 0 square k

theorem widePrefix14OK_eq (q : Config) (z : Array Nat) (w k : Nat) :
    widePrefix14OK q z w k = prefixOK q z w k := by
  simp only [widePrefix14OK, prefixOK, dbgTrace, wideBalanced14_eq, wideAllDigits14_eq]

@[noinline] def wideBase14OK (q : Config) (w k : Nat) : Bool :=
  let z := generate q w w.log2
  dbg_trace "generated full odd table for base"
  logCheck14 "odd recurrence" (clippedOdd14OK q z w) &&
  logCheck14 "near finite interval" (nearOK q z w k) &&
  logCheck14 "far finite interval" (middle14OK q z w) &&
  logCheck14 "exact prefix convolution" (widePrefix14OK q z w k)

theorem wideBase14OK_eq (q : Config) (w k : Nat) :
    wideBase14OK q w k = base14OK q w k := by
  simp only [wideBase14OK, base14OK, widePrefix14OK_eq]

def wideWindow14 (z : Array Nat) (w s : Nat) : Nat → Nat
  | 0 => slice z w s
  | k+1 => wideWindow14 z w s k |||
      wideShl14 (wideWindow14 z w (s+w*2^k) k) (w*2^k)

theorem wideWindow14_eq (z : Array Nat) (w s k : Nat) :
    wideWindow14 z w s k = packedWindow z w s k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [wideWindow14, packedWindow, ih, wideShl14_eq]

-- The allowed-position mask is reused through every round in the same window.
def nextWithMask14 (q : Config) (allowed marks : Nat) : Nat :=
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

private theorem nextWithMask14_eq (q : Config) (allowed marks : Nat)
    (h : allowed = mask (q.length-q.d)) :
    nextWithMask14 q allowed marks = nextMarks q marks := by
  subst allowed
  rfl

def wideRounds14 (q : Config) (allowed initial : Nat) : Nat → Nat
  | 0 => initial
  | t+1 =>
    let prev := wideRounds14 q allowed initial t
    if (t+1)%4 == 0 then
      dbg_trace s!"propagation begins round {t+1}"
      nextWithMask14 q allowed prev
    else nextWithMask14 q allowed prev

theorem wideRounds14_eq (q : Config) (allowed initial t : Nat)
    (h : allowed = mask (q.length-q.d)) :
    wideRounds14 q allowed initial t = countedRounds14 q initial t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [wideRounds14, countedRounds14, ih, nextWithMask14_eq q _ _ h]

def wideCoreMarked14 (q : Config) (marks : Nat) : Bool :=
  (wideShr14 marks (q.length/2) &&& mask q.d) == mask q.d

theorem wideCoreMarked14_eq (q : Config) (marks : Nat) :
    wideCoreMarked14 q marks = coreMarked14 q marks := by
  simp only [wideCoreMarked14, coreMarked14, wideShr14_eq]

@[noinline] def wideWindow14OK (q : Config) (w wd s beforeFinal : Nat) : Bool :=
  let z := generate q w w.log2
  let initial := wideWindow14 z w s wd
  let allowed := widePow14 (q.length-q.d)-1
  dbg_trace s!"window start {s}"
  let prev := wideRounds14 q allowed initial beforeFinal
  logCheck14 "reject one fewer propagation round" (!wideCoreMarked14 q prev) &&
    logCheck14 "complete central block" (wideCoreMarked14 q (nextWithMask14 q allowed prev))

theorem wideWindow14OK_eq (q : Config) (w wd s t : Nat) :
    wideWindow14OK q w wd s t = window14OK q w wd s t := by
  have h : widePow14 (q.length-q.d)-1 = mask (q.length-q.d) := by
    simp only [widePow14_eq, mask]
  simp only [wideWindow14OK, window14OK, dbgTrace, wideWindow14_eq, wideRounds14_eq q _ _ _ h,
    wideCoreMarked14_eq, nextWithMask14_eq q _ _ h]

end Ulam.Packed
