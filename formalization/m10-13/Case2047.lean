import Fast
namespace Ulam.Case2047

-- Q = 2^11. The two windows have length 32 * Q^2.
def cfg : Config := ⟨2047, 2049, 4096, 8382463, 0, 27⟩

theorem geometry : Valid cfg := by constructor <;> decide

theorem packedGeometry : Packed.Geometry cfg 1024 23 17 := by constructor <;> decide

theorem base_checked : Packed.packedBaseOK cfg 1024 23 = true := by native_decide
theorem left_checked : Packed.packedBlockOK cfg 1024 17 cfg.s 41 = true := by native_decide
theorem right_checked : Packed.packedBlockOK cfg 1024 17 (cfg.s + cfg.length) 40 = true := by native_decide

theorem even_terms (n : Nat) (hn : n % 2 = 0) :
    U 2047 n ↔ n = 4 ∨ n = 4098 ∨ n = 8192 ∨ n = 16764926 := by
  simpa [cfg, Config.evens] using
    Packed.packed_even_terms cfg geometry packedGeometry base_checked left_checked right_checked n hn

theorem four_present : U 2047 4 ∧ U 2047 4098 ∧ U 2047 8192 ∧ U 2047 16764926 :=
  ⟨(even_terms 4 (by decide)).mpr (by decide),
   (even_terms 4098 (by decide)).mpr (by decide),
   (even_terms 8192 (by decide)).mpr (by decide),
   (even_terms 16764926 (by decide)).mpr (by decide)⟩

theorem not_three :
    ¬ (∀ n, n % 2 = 0 → (U 2047 n ↔ n = 4 ∨ n = 4098 ∨ n = 8192)) := by
  intro three
  have impossible := (three 16764926 (by decide)).mp four_present.2.2.2
  omega

#print axioms even_terms
#print axioms four_present
end Ulam.Case2047
