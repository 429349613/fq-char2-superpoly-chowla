import SuperPolyChar2.Part53RayExceptionActual
import SuperPolyChar2.Part53RayOneRoot
import SuperPolyChar2.Part53RayPrime

/-! # Uniform prime-layer decomposition with at most one saved ray root -/
namespace SuperPolyChar2.Part53PrimeWindow
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part53RaySeries Part53RayPolynomial Part53RayEuler Part53RayPrime
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Separate the unique near-edge contribution (if any) from the
actual prime layer uniformly on the fixed conductor window. -/
theorem actual_prime_window {M : K[X]} (hm : M.Monic) {k D : ℕ}
    (D1 : 1≤D) (window : M.natDegree+k≤D) (chi : Ray M k→*ℂ)
    (non : ∃ g,chi g≠1) :
    let J := Fin (rayPolynomial M k chi).natDegree
    let R := (qK K:ℝ)*(1-1/(100000*(D:ℝ)))
    ∃ a : J→ℂ, ∃ S : Finset J,
      S.card≤1 ∧
      (∀ i, i∈S ↔ R<‖a i‖) ∧
      (∀ i∈S, (a i).im=0) ∧
      (∀ n : ℕ, 0<n →
        ‖(n:ℂ)*(∑ P∈monicIrredFinsetK K n,valueOnMonics (rayWeight M k chi) P) +
          (∑ i∈S,(a i)^n)‖ ≤
        (D:ℝ)*R^n+(n:ℝ)*(Real.sqrt (qK K))^n) := by
  intro J R
  obtain ⟨a,_,ta⟩ := ray_reciprocal_traces hm chi non
  let S : Finset J := univ.filter (fun i=>R<‖a i‖)
  have Dreal : (1:ℝ)≤D := by exact_mod_cast D1
  have degN : (rayPolynomial M k chi).natDegree≤D := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_rayPolynomial hm chi non]
    exact coefficient_zero hm (by omega) chi non
  have degR : ((rayPolynomial M k chi).natDegree:ℝ)≤D := by exact_mod_cast degN
  have cond (i : J) : i∈S ↔ R<‖a i‖ := by simp [S]
  have real (i : J) (hi : i∈S) (g : Ray M k) : chi g=1 ∨ chi g= -1 :=
    (Part53RayExceptionActual.exception_forces_real hm D1 window chi non a ta i ((cond i).mp hi)).1 g
  refine ⟨a,S,?_,cond,?_,?_⟩
  · apply Finset.card_le_one.mpr
    intro i hi j hj
    exact Part53RayOneRoot.actual_ray_one_near_root hm chi (real i hi) a ta Dreal degR
      ((cond i).mp hi) ((cond j).mp hj)
  · intro i hi
    exact Part53RayNonrealGap.near_boundary_root_real hm chi (real i hi) a ta Dreal degR i ((cond i).mp hi)
  · intro n hn
    have rr : ∀ i∉S, ‖a i‖≤R := fun i ni => le_of_not_gt (fun h=>ni ((cond i).mpr h))
    have B := ray_prime_exceptional_error hm chi a S ta rr hn
    have Bc : ((univ \ S).card:ℝ)≤D := by
      exact_mod_cast (card_le_univ (univ \ S)).trans (by simpa [J] using degN)
    have R0 : 0≤R := by
      dsimp [R]
      apply mul_nonneg (by positivity)
      apply sub_nonneg.mpr
      have pos : 0 < 100000*(D:ℝ) := by positivity
      apply (div_le_iff₀ pos).mpr
      linarith
    exact B.trans (add_le_add (mul_le_mul_of_nonneg_right Bc (pow_nonneg R0 n)) le_rfl)

end
end SuperPolyChar2.Part53PrimeWindow
#print axioms SuperPolyChar2.Part53PrimeWindow.actual_prime_window

