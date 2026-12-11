import SuperPolyChar2.Part53AdditiveMinorArc
import SuperPolyChar2.Part53OffBoxEnergy

/-! # Actual logarithmic minor arc contribution to the shift variance -/
namespace SuperPolyChar2.Part53MinorParseval
open Finset Part53HayesBinary Part53BoxParseval Part53AdditiveMinorArc
open scoped Classical

set_option maxHeartbeats 500000 in
/-- Use the small Fourier supremum only on the genuine minor
arc, with no summation over its exponentially many frequencies. -/
theorem minor_product_squared {n R : ℕ} (T : Finset (Digits n))
    (nR : R<n) (g : Digits n→ℝ) (g0 : ∀ x, |g x|≤1)
    (Tminor : ∀ a∈T, TrueMinor R a) :
    (n:ℝ)^2*(∑ a∈T,(transform (primeDigits (n:=n)) a*transform g a)^2) ≤
      2*(((n+1:ℕ):ℝ)^7/(2:ℝ)^R+(n:ℝ)^2/(2:ℝ)^n) := by
  let C := 2*(((n+1:ℕ):ℝ)^7/(2:ℝ)^R+(n:ℝ)^2/(2:ℝ)^n)
  have c0 : 0≤C := by dsimp [C]; positivity
  let F := transform (primeDigits (n:=n))
  let G := transform g
  have total : (∑ a,G a^2)≤1 := by
    change (∑ a,transform g a^2)≤1
    rw [parseval]
    have pos : 0<(Fintype.card (Digits n):ℝ) := by exact_mod_cast Fintype.card_pos
    apply (div_le_iff₀ pos).mpr
    rw [one_mul]
    calc
      _ ≤ ∑ _x : Digits n,(1:ℝ) := sum_le_sum (fun x _=>by
        have e := pow_le_pow_left₀ (abs_nonneg _) (g0 x) 2
        simpa only [sq_abs,one_pow] using e)
      _ = _ := by simp
  have L : ∑ a∈T,(G a)^2 ≤ 1 := (sum_le_sum_of_subset_of_nonneg
    (subset_univ T) (fun _ _ _=>sq_nonneg _)).trans total
  change (n:ℝ)^2*(∑ a∈T,(F a*G a)^2)≤C
  rw [mul_sum]
  calc
    _ = ∑ a∈T,(((n:ℝ)*F a)^2)*(G a)^2 := by
      apply sum_congr rfl
      intro a _
      ring
    _ ≤ ∑ a∈T,C*(G a)^2 := sum_le_sum (fun a ha =>
      mul_le_mul_of_nonneg_right
        (prime_transform_minor_squared nR a (Tminor a ha)) (sq_nonneg _))
    _ ≤ C := by rw [←mul_sum]; exact mul_le_of_le_one_right c0 L

end SuperPolyChar2.Part53MinorParseval
#print axioms SuperPolyChar2.Part53MinorParseval.minor_product_squared

