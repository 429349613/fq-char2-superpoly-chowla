import SuperPolyChar2.Part62MidGram
import SuperPolyChar2.Part62Schedule
import SuperPolyChar2.Part62Moments

/-!
# Transfer on inputs having a medium prime

A polynomial with r distinct prime factors in the band contributes r shares
of its sign divided by r. Using the whole band avoids a separate choice at
tied degrees. For D dividing the cofactor A we retain the original share
on D*A and charge its discrepancy from the common weight to the diagonal.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter UniqueFactorizationMonoid
open Part46a Part46f Part46h1 Part36b1b Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section


private theorem mid_payment {x R X Y Z : ℝ} (hR : 42 ≤ R) (hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (he : Y * X = Z) (pay : R^78 ≤ Y) (h : x^2 ≤ 42*R^65*X*Z) :
    |x| ≤ Z/R^6 := by
  have hr : 0 < R := by linarith
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ Z/R^6)).mp
  rw [sq_abs, div_pow, le_div_iff₀ (by positivity)]
  calc
    _ ≤ 42*R^65*X*Z*(R^6)^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = (42*R^77)*(X*Z) := by ring
    _ ≤ R^78*(X*Z) := by
      rw [pow_succ' R 77]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR (by positivity))
        (mul_nonneg hX hZ)
    _ ≤ Y*(X*Z) := mul_le_mul_of_nonneg_right pay (mul_nonneg hX hZ)
    _ = Z^2 := by rw [← mul_assoc, he, sq]

private theorem mid_short_end {n : ℕ} (hr : RangeData n) : screen n ≤ n/2000 := by
  have hd : 1 ≤ depth n := by unfold depth; omega
  have h := Nat.mul_le_mul_right (screen n) hd
  rw [one_mul] at h
  have := hr.len
  omega

/-- The medium-prime contribution on the shifted contrast, with the
original signs and counting measure on all monic polynomials. -/
theorem marked_contrast (hx : CrossBound) :
    ∀ᶠ n : ℕ in atTop, ∀ f : Pol → ℤ, SignFn f → ∀ m : ℕ, Center n m →
      |∑ F ∈ monics K n, if bare n F then (0:ℝ) else (f F:ℝ)*contrast n m (F+shift)| ≤
        (2:ℝ)^n / (n:ℝ)^5 := by
  filter_upwards [hx, range_data, cut_pay 78 0] with n hcross hr hpay
  intro f hf m hm
  have hs := mid_short_end hr
  have hn := hr.big
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hR : (42:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show 42 ≤ n+1 by omega)
  have hcap : ((n:ℝ)+1)^78 ≤ (2:ℝ)^(cut n) :=
    hpay.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.div_le_self _ _))
  have hsize : ((Icc (cut n) (screen n-1)).card:ℝ) ≤ (n:ℝ)+1 := by
    rw [Nat.card_Icc]
    exact_mod_cast (show screen n-1+1-cut n ≤ n+1 by omega)
  rw [mid_swap f n m (by omega)]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _d ∈ Icc (cut n) (screen n - 1), (2:ℝ)^n / ((n:ℝ)+1)^6 := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hd
      have hlt : d < screen n := by have := hr.mid; omega
      have hdn : d ≤ n/2000 := hlt.le.trans hs
      have hle : d ≤ n := by omega
      have pay := hcap.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hlo)
      have hsq := mid_degree_sq hf (sign_abs hf) (show 2 < n by omega) hd hdn
        (divs_moment n 6) (hcross m hm d hlo hlt)
      exact mid_payment hR (by positivity) (by positivity)
        (by rw [← pow_add, Nat.add_sub_of_le hle]) pay hsq
    _ ≤ ((n:ℝ)+1)*((2:ℝ)^n / ((n:ℝ)+1)^6) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hsize (by positivity)
    _ = (2:ℝ)^n / ((n:ℝ)+1)^5 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hpos.le (by linarith) 5)

end
end SuperPolyChar2.Part62
