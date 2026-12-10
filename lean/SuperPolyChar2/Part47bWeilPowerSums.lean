import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic

/-! # Logarithmic power sums inside the reciprocal-root disk

Two independent estimates are used: an Euler-product estimate at small indices
and a bound for each reciprocal root at large indices. Trivial reciprocal roots
of modulus one are allowed, as are repeated roots. The result does not assume
any estimate for averages over primes.
-/

namespace SuperPolyChar2.Part47b

open Finset

/-- Split the logarithmic series after index `M`. The tail is summed as a
geometric series, retaining the denominator of its first term. -/
theorem logarithmic_series_bound (S : ℕ → ℂ) (z : ℂ) (q R D : ℝ) (M : ℕ)
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hsmall : R * ‖z‖ < 1)
    (heuler : ∀ k : ℕ, ‖S (k+1)‖ ≤ q^(k+1))
    (hweil : ∀ k : ℕ, ‖S (k+1)‖ ≤ D * R^(k+1)) :
    ‖∑' k : ℕ, S (k+1) * z^(k+1) / (k+1 : ℂ)‖ ≤
      (∑ k ∈ range M, (q * ‖z‖)^(k+1) / (k+1 : ℝ)) +
        (D * (R * ‖z‖)^(M+1) / (M+1 : ℝ)) * (1 - R * ‖z‖)⁻¹ := by
  let f (k : ℕ) := S (k+1) * z^(k+1) / (k+1 : ℂ)
  let t := R * ‖z‖
  have ht : 0 ≤ t := mul_nonneg hR (norm_nonneg z)
  have hn (k : ℕ) : ‖f k‖ = ‖S (k+1)‖ * ‖z‖^(k+1) / (k+1 : ℝ) := by
    simp only [f, norm_div, norm_mul, norm_pow, ← Nat.cast_succ, Complex.norm_natCast]
  have htail (k : ℕ) :
      ‖f (k+M)‖ ≤ (D * t^(M+1) / (M+1 : ℝ)) * t^k := by
    rw [hn]
    calc
      _ ≤ (D * R^(k+M+1)) * ‖z‖^(k+M+1) / ((k+M : ℕ)+1 : ℝ) := by
        gcongr
        exact hweil (k+M)
      _ = D * t^(k+M+1) / ((k+M : ℕ)+1 : ℝ) := by simp only [t, mul_pow, mul_assoc]
      _ ≤ D * t^(k+M+1) / (M+1 : ℝ) := by
        gcongr
        omega
      _ = _ := by rw [show k+M+1 = (M+1)+k by omega, pow_add]; ring
  have hmajor := (summable_geometric_of_lt_one ht hsmall).mul_left
    (D * t^(M+1) / (M+1 : ℝ))
  have hnormTail := hmajor.of_nonneg_of_le (fun k => norm_nonneg (f (k+M))) htail
  have hnorm : Summable (fun k => ‖f k‖) := (summable_nat_add_iff M).1 hnormTail
  refine (norm_tsum_le_tsum_norm hnorm).trans ?_
  rw [← hnorm.sum_add_tsum_nat_add M]
  apply add_le_add
  · apply sum_le_sum
    intro k _
    rw [hn, mul_pow]
    gcongr
    exact heuler k
  · calc
      _ ≤ ∑' k : ℕ, (D * t^(M+1) / (M+1 : ℝ)) * t^k :=
        hnormTail.tsum_le_tsum htail hmajor
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one ht hsmall]

/-- For a finite reciprocal-root family, the quantity on the left is the
sum of the local logarithms of the inverse Euler factors. The low-frequency
hypothesis bounds the power sum itself, retaining cancellation among roots. -/
theorem reciprocal_root_log_bound {ι : Type*} [Fintype ι]
    (α : ι → ℂ) (z : ℂ) (q R : ℝ) (M : ℕ) (hR : 0 ≤ R)
    (hroot : ∀ i, ‖α i‖ ≤ R) (hsmall : R * ‖z‖ < 1)
    (heuler : ∀ k : ℕ, ‖∑ i, (α i)^(k+1)‖ ≤ q^(k+1)) :
    ‖∑ i, -Complex.log (1 - α i * z)‖ ≤
      (∑ k ∈ range M, (q * ‖z‖)^(k+1) / (k+1 : ℝ)) +
        (Fintype.card ι * (R * ‖z‖)^(M+1) / (M+1 : ℝ)) * (1 - R * ‖z‖)⁻¹ := by
  classical
  let S (k : ℕ) := ∑ i, (α i)^k
  have hsum : HasSum (fun k : ℕ => S (k+1) * z^(k+1) / (k+1 : ℂ))
      (∑ i, -Complex.log (1 - α i*z)) := by
    have hterm (i : ι) := Complex.hasSum_taylorSeries_neg_log' (z := α i*z)
      (show ‖α i*z‖ < 1 by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hroot i) (norm_nonneg z)).trans_lt hsmall)
    simpa [S, Finset.sum_mul, Finset.sum_div, mul_pow] using
      (hasSum_sum (s := (univ : Finset ι)) (fun i _ => hterm i))
  rw [← hsum.tsum_eq]
  apply logarithmic_series_bound S z q R (Fintype.card ι) M hR (by positivity)
    hsmall heuler
  intro k
  calc
    ‖S (k+1)‖ ≤ ∑ i, ‖(α i)^(k+1)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, R^(k+1) := by
      apply sum_le_sum
      intro i _
      rw [norm_pow]
      gcongr
      exact hroot i
    _ = _ := by simp [nsmul_eq_mul]

/-- Circle bound for the inverse of the finite product of root factors. -/
theorem reciprocal_product_bound {ι : Type*} [Fintype ι]
    (α : ι → ℂ) (z : ℂ) (q R : ℝ) (M : ℕ) (hR : 0 ≤ R)
    (hroot : ∀ i, ‖α i‖ ≤ R) (hsmall : R * ‖z‖ < 1)
    (heuler : ∀ k : ℕ, ‖∑ i, (α i)^(k+1)‖ ≤ q^(k+1)) :
    ‖(∏ i, (1 - α i*z))⁻¹‖ ≤ Real.exp
      ((∑ k ∈ range M, (q * ‖z‖)^(k+1) / (k+1 : ℝ)) +
        (Fintype.card ι * (R * ‖z‖)^(M+1) / (M+1 : ℝ)) * (1 - R * ‖z‖)⁻¹) := by
  classical
  have hne (i : ι) : 1 - α i*z ≠ 0 := by
    have hlt : ‖α i*z‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hroot i) (norm_nonneg z)).trans_lt hsmall
    intro hz
    simp [← sub_eq_zero.mp hz] at hlt
  have he : Complex.exp (∑ i, -Complex.log (1 - α i*z)) =
      (∏ i, (1 - α i*z))⁻¹ := by
    simp [Complex.exp_sum, Complex.exp_neg, Complex.exp_log, hne]
  rw [← he, Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
    (reciprocal_root_log_bound α z q R M hR hroot hsmall heuler))

/-- Cauchy's estimate for the Taylor coefficient of the reciprocal product at zero. -/
theorem reciprocal_product_coefficient_bound {ι : Type*} [Fintype ι]
    (α : ι → ℂ) (q R ρ : ℝ) (M n : ℕ) (hR : 0 ≤ R) (hρ : 0 < ρ)
    (hroot : ∀ i, ‖α i‖ ≤ R) (hsmall : R * ρ < 1)
    (heuler : ∀ k : ℕ, ‖∑ i, (α i)^(k+1)‖ ≤ q^(k+1)) :
    ‖iteratedDeriv n (fun z : ℂ => (∏ i, (1 - α i*z))⁻¹) 0‖ / n.factorial ≤
      Real.exp ((∑ k ∈ range M, (q * ρ)^(k+1) / (k+1 : ℝ)) +
        (Fintype.card ι * (R * ρ)^(M+1) / (M+1 : ℝ)) * (1 - R * ρ)⁻¹) / ρ^n := by
  classical
  have hprod : Differentiable ℂ (fun z : ℂ => ∏ i, (1 - α i*z)) := by
    apply Differentiable.fun_finsetProd
    intro i _
    fun_prop
  have hdiff : DiffContOnCl ℂ (fun z : ℂ => (∏ i, (1 - α i*z))⁻¹) (Metric.ball 0 ρ) := by
    apply DifferentiableOn.diffContOnCl
    apply hprod.differentiableOn.inv
    intro z hz
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have hzρ : ‖z‖ ≤ ρ := by
      simpa [closure_ball _ hρ.ne', Metric.mem_closedBall, dist_zero_right] using hz
    have hlt : ‖α i*z‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_mul (hroot i) hzρ (norm_nonneg z) hR).trans_lt hsmall
    intro hz0
    simp [← sub_eq_zero.mp hz0] at hlt
  have hcircle (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) ρ) :
      ‖(∏ i, (1 - α i*z))⁻¹‖ ≤ Real.exp
        ((∑ k ∈ range M, (q * ρ)^(k+1) / (k+1 : ℝ)) +
          (Fintype.card ι * (R * ρ)^(M+1) / (M+1 : ℝ)) * (1 - R * ρ)⁻¹) := by
    have hzρ : ‖z‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    simpa only [hzρ] using reciprocal_product_bound α z q R M hR hroot
      (hzρ ▸ hsmall) heuler
  rw [div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))]
  calc
    _ ≤ _ := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ hdiff hcircle
    _ = _ := by ring

end SuperPolyChar2.Part47b
