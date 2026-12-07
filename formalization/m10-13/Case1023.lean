import Fast
namespace Ulam.Case1023

-- Q = 2^10. The two windows have length 32 * Q^2.
def cfg : Config := ⟨1023, 1025, 2048, 2094079, 0, 25⟩

theorem geometry : Valid cfg := by constructor <;> decide

theorem packedGeometry : Packed.Geometry cfg 512 21 16 := by constructor <;> decide

theorem base_checked : Packed.packedBaseOK cfg 512 21 = true := by native_decide
theorem left_checked : Packed.packedBlockOK cfg 512 16 cfg.s 37 = true := by native_decide
theorem right_checked : Packed.packedBlockOK cfg 512 16 (cfg.s + cfg.length) 39 = true := by native_decide

theorem even_terms (n : Nat) (hn : n % 2 = 0) :
    U 1023 n ↔ n = 4 ∨ n = 2050 ∨ n = 4096 ∨ n = 4188158 := by
  simpa [cfg, Config.evens] using
    Packed.packed_even_terms cfg geometry packedGeometry base_checked left_checked right_checked n hn

theorem four_present : U 1023 4 ∧ U 1023 2050 ∧ U 1023 4096 ∧ U 1023 4188158 :=
  ⟨(even_terms 4 (by decide)).mpr (by decide),
   (even_terms 2050 (by decide)).mpr (by decide),
   (even_terms 4096 (by decide)).mpr (by decide),
   (even_terms 4188158 (by decide)).mpr (by decide)⟩

theorem not_three :
    ¬ (∀ n, n % 2 = 0 → (U 1023 n ↔ n = 4 ∨ n = 2050 ∨ n = 4096)) := by
  intro three
  have impossible := (three 4188158 (by decide)).mp four_present.2.2.2
  omega

#print axioms even_terms
#print axioms four_present
end Ulam.Case1023
