import Case14Defs

open Ulam Ulam.Packed Ulam.Case16383

def confirm (label : String) (outcome : Bool) : IO Unit := do
  unless outcome do throw (IO.userError label)
  IO.println (label ++ " PASS")

def main (_ : List String) : IO Unit := do
  let w := 8192
  let z := generate cfg w w.log2
  let first := z.set! 0 (row z 0 ^^^ 1)
  confirm "reject flipped seed-row bit" (!clippedOdd14OK cfg first w)
  let j := z.size-1
  let last := z.set! j (row z j ^^^ 1)
  confirm "reject flipped nonseed bit" (!clippedOdd14OK cfg last w)
