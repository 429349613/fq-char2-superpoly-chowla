import SuperPolyChar2.Part47i3TaylorCoefficients
import SuperPolyChar2.Part47jCharacterWeights
import SuperPolyChar2.Part47mWeilCoefficientRate

/-! # The actual Möbius coefficients of a nonprincipal character -/

namespace SuperPolyChar2.Part47i

open Polynomial Finset Filter Char2Chowla.Part27a1
open Part47c Part47j
open scoped Topology
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

/-- The finset and subtype normalizations give the same unnormalized
character sum for any integer-valued weight. -/
theorem weightedCoeff_eq_monic_layer {m : K[X]} (χ : PolynomialCharacter m)
    (f : K[X]→ℤ) (k : ℕ) :
    weightedCoeff χ f k = ∑ F : MonicDegK K k, χ.value F.1 * (f F.1:ℂ) := by
  classical
  rw [weightedCoeff,Part46f.monics,sum_image (fun _ _ _ _ he => Subtype.ext he)]

omit [Fintype K] in
private theorem positive_modulus {m : K[X]} (hm : m.Monic) (χ : PolynomialCharacter m)
    (hnp : ¬χ.IsPrincipal) : 0<m.natDegree := by
  by_contra! hz
  have he := eq_one_of_monic_natDegree_zero hm (by omega)
  apply hnp
  intro f _
  have eq := χ.periodic f 1 (by rw [he];exact one_dvd _)
  simpa using eq

private theorem mobius_inverse [CharP K 2] {m : K[X]} (hm : m.Monic)
    (χ : PolynomialCharacter m) (hnp : ¬χ.IsPrincipal) :
    (χ.lPolynomial : PowerSeries ℂ) * weightedSeries χ muK = 1 := by
  rw [mul_comm,←LSeries_eq_lPolynomial χ hm hnp]
  exact mobius_series_mul_L χ

/-- Finite Cauchy estimate on an unnormalized arithmetic sum, with just
the classical reciprocal-root input. -/
theorem mobius_circle_bound [CharP K 2] (W : Weil1948Inputs K) {m : K[X]} (hm : m.Monic)
    (χ : PolynomialCharacter m) (hnp : ¬χ.IsPrincipal) (ρ : ℝ) (M k : ℕ) (hρ : 0<ρ)
    (hsmall : Real.sqrt (qK K)*ρ<1) :
    ‖weightedCoeff χ muK k‖ ≤ Real.exp ((∑ j ∈ range M, ((qK K:ℝ)*ρ)^(j+1)/(j+1:ℝ)) +
      (m.natDegree*(Real.sqrt (qK K)*ρ)^(M+1)/(M+1:ℝ))*(1-Real.sqrt (qK K)*ρ)⁻¹)/ρ^k := by
  rw [←coeff_weightedSeries]
  exact inverse_series_coeff_bound W hm (positive_modulus hm χ hnp) χ hnp _
    (mobius_inverse hm χ hnp) ρ M k hρ hsmall

/-- One degree threshold works simultaneously for every nonprincipal
character and every coefficient up to the ambient degree. -/
theorem nonprincipal_mobius_coefficients [CharP K 2] (W : Weil1948Inputs K) :
    ∀ᶠ N : ℕ in atTop, ∀ {m : K[X]}, m.Monic → m.natDegree≤N →
      ∀ (χ : PolynomialCharacter m), ¬χ.IsPrincipal → ∀ k : ℕ, k≤N →
      ‖weightedCoeff χ muK k‖ ≤ (qK K:ℝ)^((k:ℝ)/2+5*N*Part47f.rate N) := by
  filter_upwards [Part47m.nonprincipal_coefficients W] with N H
  intro m hm hN χ hnp k hk
  simpa only [coeff_weightedSeries] using H hm (positive_modulus hm χ hnp) hN χ hnp _ (mobius_inverse hm χ hnp) k hk

/-- The convolution for Liouville only costs the number of even degrees.
This estimate includes nonprincipal characters whose square is principal. -/
theorem nonprincipal_liouville_coefficients [CharP K 2] (W : Weil1948Inputs K) :
    ∀ᶠ N : ℕ in atTop, ∀ {m : K[X]}, m.Monic → m.natDegree≤N →
      ∀ (χ : PolynomialCharacter m), ¬χ.IsPrincipal → ∀ k : ℕ, k≤N →
      ‖weightedCoeff χ Part34.lamK k‖ ≤ (qK K:ℝ)^((k:ℝ)/2+6*N*Part47f.rate N) := by
  have hq : 1 < (qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  filter_upwards [nonprincipal_mobius_coefficients W,Part47m.cardinal_factor _ hq] with N H cost
  intro m hm hN χ hnp k hk
  have T := liouville_of_mobius_bounds χ k (5*N*Part47f.rate N)
    (fun j hj => H hm hN χ hnp j (hj.trans hk))
  have hc : ((k/2+1:ℕ):ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast (show k/2+1 ≤ N+1 by omega)
  apply T.trans
  calc _ ≤ (qK K:ℝ)^((N:ℝ)*Part47f.rate N) * (qK K:ℝ)^((k:ℝ)/2+5*N*Part47f.rate N) :=
             mul_le_mul_of_nonneg_right (hc.trans cost) (by positivity)
       _ = _ := by rw [←Real.rpow_add (qK_cast_pos (K:=K))]; congr 1; ring

end SuperPolyChar2.Part47i
