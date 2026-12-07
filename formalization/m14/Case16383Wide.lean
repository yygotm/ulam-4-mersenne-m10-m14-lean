import Case14BaseWide
import Case14LeftWide
import Case14RightWide

namespace Ulam.Case16383

theorem even_terms (n : Nat) (hn : n % 2 = 0) :
    U 16383 n ↔ n = 4 ∨ n = 32770 ∨ n = 65536 ∨ n = 1073643518 :=
  finishWide (baseCheck := base_checked) (leftCheck := left_checked) (rightCheck := right_checked) n hn

theorem four_present : U 16383 4 ∧ U 16383 32770 ∧ U 16383 65536 ∧ U 16383 1073643518 :=
  ⟨(even_terms 4 (by decide)).mpr (by decide),
   (even_terms 32770 (by decide)).mpr (by decide),
   (even_terms 65536 (by decide)).mpr (by decide),
   (even_terms 1073643518 (by decide)).mpr (by decide)⟩

theorem not_three :
    ¬ (∀ n, n % 2 = 0 → (U 16383 n ↔ n = 4 ∨ n = 32770 ∨ n = 65536)) := by
  intro three
  have impossible := (three 1073643518 (by decide)).mp four_present.2.2.2
  omega

theorem left_one_fewer :
    Packed.sharedBlockOK cfg 8192 20 cfg.s 45 = false :=
  (Packed.window14OK_spec (Packed.wideWindow14OK_eq .. ▸ left_checked)).1

theorem right_one_fewer :
    Packed.sharedBlockOK cfg 8192 20 (cfg.s+cfg.length) 43 = false :=
  (Packed.window14OK_spec (Packed.wideWindow14OK_eq .. ▸ right_checked)).1

end Ulam.Case16383
