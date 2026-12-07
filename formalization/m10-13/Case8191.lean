import WindowFast
namespace Ulam.Case8191

-- Q = 2^13. The two windows have length 32 * Q^2.
def cfg : Config := ⟨8191, 8193, 16384, 134193151, 0, 31⟩

theorem geometry : Valid cfg := by constructor <;> decide

theorem packedGeometry : Packed.Geometry cfg 4096 27 19 := by constructor <;> decide

theorem base_checked : Packed.packedBaseOK cfg 4096 27 = true := by native_decide
theorem left_checked : Packed.sharedBlockOK cfg 4096 19 cfg.s 43 = true := by native_decide
theorem right_checked : Packed.sharedBlockOK cfg 4096 19 (cfg.s + cfg.length) 43 = true := by native_decide

theorem even_terms (n : Nat) (hn : n % 2 = 0) :
    U 8191 n ↔ n = 4 ∨ n = 16386 ∨ n = 32768 ∨ n = 268386302 := by
  have left : Packed.packedBlockOK cfg 4096 19 cfg.s 43 = true := by
    simpa only [Packed.sharedBlockOK_eq cfg geometry] using left_checked
  have right : Packed.packedBlockOK cfg 4096 19 (cfg.s + cfg.length) 43 = true := by
    simpa only [Packed.sharedBlockOK_eq cfg geometry] using right_checked
  simpa [cfg, Config.evens] using
    Packed.packed_even_terms cfg geometry packedGeometry base_checked left right n hn

theorem four_present : U 8191 4 ∧ U 8191 16386 ∧ U 8191 32768 ∧ U 8191 268386302 :=
  ⟨(even_terms 4 (by decide)).mpr (by decide),
   (even_terms 16386 (by decide)).mpr (by decide),
   (even_terms 32768 (by decide)).mpr (by decide),
   (even_terms 268386302 (by decide)).mpr (by decide)⟩

theorem not_three :
    ¬ (∀ n, n % 2 = 0 → (U 8191 n ↔ n = 4 ∨ n = 16386 ∨ n = 32768)) := by
  intro three
  have impossible := (three 268386302 (by decide)).mp four_present.2.2.2
  omega

#print axioms even_terms
#print axioms four_present
end Ulam.Case8191
