import WindowFast

open Ulam Ulam.Packed

def tell (label : String) (started : Nat) : IO Unit := do
  let now ← IO.monoMsNow
  let peak ← IO.FS.readFile "/sys/fs/cgroup/memory.peak"
  let current ← IO.FS.readFile "/sys/fs/cgroup/memory.current"
  IO.println s!"{label}: elapsed_ms={now-started} peak_bytes={peak.trimAscii} current_bytes={current.trimAscii}"
  (← IO.getStdout).flush

def checkpoint (label : String) (check : Unit → Bool) : IO Unit := do
  let started ← IO.monoMsNow
  if check () then
    tell (label ++ " PASS") started
  else
    tell (label ++ " FAIL") started
    throw (IO.userError label)

def config (m : Nat) : Config :=
  let q := 2^m
  ⟨q-1, q+1, 2*q, 2*q*q-3*q-1, 0, 2*m+5⟩

def small : IO Unit := do
  let q := config 4
  let w := 8
  let z := generate q w w.log2
  let endAt := 1852
  let direct := prefixTable q.v (endAt+1)
  checkpoint "v=15: matches the direct Ulam definition at every index from 0 through 1852"
    (fun () => allN (fun n => candidate q z w n == Ulam.bit direct n) (endAt+1))

def main (args : List String) : IO Unit := do
  if args == ["small"] then return ← small
  let some m := args.head?.bind String.toNat? | throw (IO.userError "supply m")
  let q := config m
  let w := 2^(m-1)
  let k := 2*m+1
  let wd := m+6
  let (l, r) := if m==10 then (37,39) else if m==11 then (41,40) else
    if m==12 then (43,42) else (43,43)
  let check := if m==13 || args.contains "shared" then sharedCheck else blockOKFrom
  let before ← IO.monoMsNow
  let z := generate q w w.log2
  IO.println s!"m={m} v={q.v} d={q.d} B0={q.bound} rows={z.size}"
  tell "generate" before
  if args[1]? == some "closure-timing" then
    let start ← IO.monoMsNow
    let initial := packedWindow z w q.s wd
    IO.println s!"initial window top bit: {initial.log2}"
    tell "prepare left window" start
    let start ← IO.monoMsNow
    let marks := sharedRounds q initial 6
    IO.println s!"top bit after six rounds: {marks.log2}"
    tell "six shared left rounds" start
  else if args[1]? == some "negative" then
    let corrupted := z.set! 0 (row z 0 ^^^ 1)
    checkpoint "reject flipped seed-row bit" (fun () => !oddOK q corrupted w)
    let j := z.size-1
    let corrupted := z.set! j (row z j ^^^ 1)
    checkpoint "reject flipped nonseed bit" (fun () => !oddOK q corrupted w)
    checkpoint "reject one fewer left round"
      (fun () => !check q (packedWindow z w q.s wd) (l-1))
    checkpoint "reject one fewer right round"
      (fun () => !check q (packedWindow z w (q.s+q.length) wd) (r-1))
  else
    checkpoint "odd recurrence" (fun () => oddOK q z w)
    checkpoint "exact convolution" (fun () => prefixOK q z w k)
    checkpoint "near finite interval" (fun () => nearOK q z w k)
    checkpoint "far finite interval" (fun () => middleOK q z w)
    checkpoint "left closure" (fun () => check q (packedWindow z w q.s wd) l)
    checkpoint "right closure" (fun () => check q (packedWindow z w (q.s+q.length) wd) r)
