import SuperPolyChar2.Part64EvenRowActual
import SuperPolyChar2.Part41n2DilatedFibre

/-! Unit normalization at each actual quadratic finite phase, before
the averaging step. Both coordinates are scaled by the same unit. -/
namespace SuperPolyChar2.Part64

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a2B Char2Chowla.Part27a3A
open Char2Chowla.Part27b2A Char2Chowla.Part27b2C
open SuperPolyChar2.Part39a SuperPolyChar2.Part50SwanBridge
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem goldbachLow_finite_row_norm {D : K[X]} (hD : D ≠ 0) (U : K[X]) :
    (∏ p ∈ irredSuppK (sqfreePartK (oddModulus D)), (chiMultiPK (oddModulus D) {0} p
      (splitPairK (C D.leadingCoeff⁻¹*U)):ℝ)) =
    (∏ p ∈ irredSuppK (sqfreePartK D), (chiMultiPK D {0} p (splitPairK U):ℝ)) := by
  rw [(goldbachEvenRow_oddModulus_support hD).2.1]
  refine Finset.prod_congr rfl fun p _ => ?_
  exact congrArg (fun z : ℤ => (z:ℝ)) (goldbachEvenRow_chi_scale p D U
    (inv_ne_zero (leadingCoeff_ne_zero.mpr hD)))

theorem goldbachLow_finite_affine_norm {k : ℕ} (D U L : Fin k → K[X])
    (hn : ∀ i, D i ≠ 0) (x : K[X]) :
    let c (i : Fin k) := (D i).leadingCoeff⁻¹
    let N (i : Fin k) := oddModulus (D i)
    let V (i : Fin k) := Polynomial.C (c i)*U i
    let A (i : Fin k) := Polynomial.C (c i)*L i
    (∏ i, ∏ p ∈ irredSuppK (sqfreePartK (N i)), (chiMultiPK (N i) {0} p
      (splitPairK (V i+A i*x)):ℝ)) =
    (∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)), (chiMultiPK (D i) {0} p
      (splitPairK (U i+L i*x)):ℝ)) := by
  intro c N V A
  refine Finset.prod_congr rfl fun i _ => ?_
  have he : V i+A i*x=Polynomial.C (c i)*(U i+L i*x) := by unfold V A; ring
  rw [he]
  exact goldbachLow_finite_row_norm (hn i) (U i+L i*x)

end
end SuperPolyChar2.Part64
