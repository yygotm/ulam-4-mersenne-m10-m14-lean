import Fast
namespace Ulam.Case4095

-- Q = 2^12. The two windows have length 32 * Q^2.
def cfg : Config := ⟨4095, 4097, 8192, 33542143, 0, 29⟩

theorem geometry : Valid cfg := by constructor <;> decide

theorem packedGeometry : Packed.Geometry cfg 2048 25 18 := by constructor <;> decide

theorem base_checked : Packed.packedBaseOK cfg 2048 25 = true := by native_decide
theorem left_checked : Packed.packedBlockOK cfg 2048 18 cfg.s 43 = true := by native_decide
theorem right_checked : Packed.packedBlockOK cfg 2048 18 (cfg.s + cfg.length) 42 = true := by native_decide

theorem even_terms (n : Nat) (hn : n % 2 = 0) :
    U 4095 n ↔ n = 4 ∨ n = 8194 ∨ n = 16384 ∨ n = 67084286 := by
  simpa [cfg, Config.evens] using
    Packed.packed_even_terms cfg geometry packedGeometry base_checked left_checked right_checked n hn

theorem four_present : U 4095 4 ∧ U 4095 8194 ∧ U 4095 16384 ∧ U 4095 67084286 :=
  ⟨(even_terms 4 (by decide)).mpr (by decide),
   (even_terms 8194 (by decide)).mpr (by decide),
   (even_terms 16384 (by decide)).mpr (by decide),
   (even_terms 67084286 (by decide)).mpr (by decide)⟩

theorem not_three :
    ¬ (∀ n, n % 2 = 0 → (U 4095 n ↔ n = 4 ∨ n = 8194 ∨ n = 16384)) := by
  intro three
  have impossible := (three 67084286 (by decide)).mp four_present.2.2.2
  omega

#print axioms even_terms
#print axioms four_present
end Ulam.Case4095
