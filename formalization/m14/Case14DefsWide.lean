import Wide14

namespace Ulam.Case16383
theorem finishWide {baseCheck : Packed.wideBase14OK cfg 8192 29 = true}
    {leftCheck : Packed.wideWindow14OK cfg 8192 20 cfg.s 45 = true}
    {rightCheck : Packed.wideWindow14OK cfg 8192 20 (cfg.s+cfg.length) 43 = true}
    (n : Nat) (hn : n % 2 = 0) :
    U 16383 n ↔ n = 4 ∨ n = 32770 ∨ n = 65536 ∨ n = 1073643518 :=
  finish (baseCheck := (Packed.wideBase14OK_eq .. ▸ baseCheck))
    (leftCheck := (Packed.wideWindow14OK_eq .. ▸ leftCheck))
    (rightCheck := (Packed.wideWindow14OK_eq .. ▸ rightCheck)) n hn
end Ulam.Case16383
