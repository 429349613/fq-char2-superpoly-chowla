import Char2Chowla.Part27a1FrobSplitAndMobiusFq
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-! The high-degree shift is allowed to make the affine intercept higher
than the axis slope. It cannot change the conductor's leading term. -/
namespace SuperPolyChar2.Part63
open Polynomial Char2Chowla.Part27a1

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem odd_conductor_survives {F G : K[X]} {m : ℕ}
    (hF : IsMonicOfDegree F (2*m+1)) (hG : G.degree < F.degree) :
    IsMonicOfDegree (split1K (F+G)) m := by
  have hmon : (F+G).Monic := hF.monic.add_of_left hG
  have hd : (F+G).natDegree = 2*m+1 :=
    (natDegree_add_eq_left_of_degree_lt hG).trans hF.natDegree_eq
  let f : MonicDegK K (2*m+1) := ⟨F+G,hmon,hd⟩
  let d := (frobSplitEquivOddK (K := K) m f).2
  exact ⟨d.property.2, d.property.1⟩

/-- The only size restriction on the intercept is below the monic
unperturbed product, not below the slope alone. -/
theorem moving_intercept_conductor {R A B C : K[X]} {m : ℕ}
    (hR : R ≠ 0) (hF : IsMonicOfDegree (R*(A*B)) (2*m+1))
    (hC : C.degree < (A*B).degree) :
    IsMonicOfDegree (split1K (R*(A*B+C))) m := by
  rw [mul_add]
  apply odd_conductor_survives hF
  rw [degree_mul, degree_mul]
  exact WithBot.add_lt_add_left (by simpa [degree_eq_bot] using hR) hC

end SuperPolyChar2.Part63
