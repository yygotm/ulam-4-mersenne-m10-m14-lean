import Case14Core

namespace Ulam.Case16383

def cfg : Config := ⟨16383, 16385, 32768, 536821759, 0, 33⟩

theorem geometry : Valid cfg := by constructor <;> decide

theorem packedGeometry : Packed.Geometry cfg 8192 29 20 := by constructor <;> decide

theorem finish {baseCheck : Packed.base14OK cfg 8192 29 = true}
    {leftCheck : Packed.window14OK cfg 8192 20 cfg.s 45 = true}
    {rightCheck : Packed.window14OK cfg 8192 20 (cfg.s+cfg.length) 43 = true}
    (n : Nat) (hn : n % 2 = 0) :
    U 16383 n ↔ n = 4 ∨ n = 32770 ∨ n = 65536 ∨ n = 1073643518 := by
  simpa [cfg, Config.evens] using
    Packed.even_terms14_from cfg geometry packedGeometry baseCheck leftCheck rightCheck n hn

end Ulam.Case16383
