import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform per-degree estimate for the relative sign bounds

All inequalities are over the reals, with the two large comparisons checked
as natural-number inequalities by the kernel. The loss of two degrees is
included before passing from a degree cap to a normalized trace budget.
-/

namespace SuperPolyChar2.Part59

noncomputable section

/-- The cutoff and the support condition together give both linear inequalities.
No rounding or asymptotic adjustment is needed. -/
theorem support_arithmetic {n L R i : ℕ} (hL : 11 * n ≤ 50 * L)
    (hR : R ≤ n + L) (hi : 250 * L ≤ 1000 * (i + 2) + n) :
    27 * n ≤ 500 * (i + 2) ∧ 27 * R ≤ 610 * (i + 2) := by
  omega

theorem cost_certificate :
    (42 : ℕ)^27 * 22^610 < 121^27 * 21^610 := by
  decide +kernel

theorem field_certificate : (121 : ℕ)^180 < 16384^89 := by
  decide +kernel

theorem cost_at_radius : (42 : ℝ)^27 * (22/21)^610 ≤ 121^27 := by
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by norm_num : (0 : ℝ) < 21^610)]
  exact_mod_cast cost_certificate.le

theorem field_saving {q : ℝ} (hq : 16384 ≤ q) :
    121 ≤ q ^ (89/180 : ℝ) := by
  have hq0 : 0 < q := by linarith
  apply le_of_pow_le_pow_left₀ (by decide : (180 : ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast hq0.le, show (89/180 : ℝ) * (↑(180 : ℕ)) = (↑(89 : ℕ) : ℝ)
    by norm_num, Real.rpow_natCast]
  exact le_trans (by exact_mod_cast field_certificate.le :
    (121 : ℝ)^180 ≤ 16384^89) (pow_le_pow_left₀ (by norm_num) hq _)

/-- Joint cost of the radius and the two families of coefficients. -/
theorem radius_power {p R : ℕ} (h : 27 * R ≤ 610 * p) :
    (42 : ℝ)^p * (22/21)^R ≤ 121^p := by
  apply le_of_pow_le_pow_left₀ (by decide : (27 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
    Nat.mul_comm p 27, Nat.mul_comm R 27]
  calc
    _ ≤ (42 : ℝ)^(27*p) * (22/21)^(610*p) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by positivity)
    _ = ((42 : ℝ)^27 * (22/21)^610)^p := by rw [mul_pow, pow_mul, pow_mul]
    _ ≤ (121^27 : ℝ)^p := pow_le_pow_left₀ (by positivity) cost_at_radius p
    _ = _ := (pow_mul _ _ _).symm

/-- Constant absorbing the two extra hyperplane deletions. -/
theorem radius_cost {i R : ℕ} (h : 27 * R ≤ 610 * (i + 2)) :
    (43/42:ℝ)^2 * 42^i * (22/21)^R ≤ 121^(i+2) := by
  apply le_trans _ (radius_power h)
  rw [pow_add, mul_comm ((42:ℝ)^i)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (43/42:ℝ)^2 ≤ 42^2) (by positivity))
    (by positivity)

/-- A saving of at least 3/10000 per unit of n, up to one power of q. -/
theorem normalized_degree_bound {q : ℝ} {n L R i : ℕ} (hq : 16384 ≤ q)
    (hL : 11 * n ≤ 50 * L) (hR : R ≤ n + L)
    (hi : 250 * L ≤ 1000 * (i + 2) + n) :
    (43/42:ℝ)^2 * 42^i * (22/21)^R * q ^ (-(i:ℝ)/2) ≤
      q ^ (1 - 3 * (n:ℝ) / 10000) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨hn, hr⟩ := support_arithmetic hL hR hi
  have hn' : 27 * (n:ℝ) ≤ 500 * ((i:ℝ) + 2) := by exact_mod_cast hn
  calc
    _ ≤ (q ^ (89/180:ℝ))^(i+2) * q ^ (-(i:ℝ)/2) :=
      mul_le_mul_of_nonneg_right
        ((radius_cost hr).trans (pow_le_pow_left₀ (by norm_num) (field_saving hq) _))
        (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_add hq0]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      push_cast
      linarith

/-- The shorter progression range has strictly more saving than is needed. -/
theorem short_degree_bound {q : ℝ} {n d : ℕ} (hq : 16384 ≤ q)
    (hd : 7 * n ≤ 25 * d) :
    (100 : ℝ)^d * q ^ (-(d:ℝ)/2) ≤ q ^ (-(3 : ℝ) * n / 10000) := by
  have hq0 : 0 < q := by linarith
  have hd' : 7 * (n:ℝ) ≤ 25 * d := by exact_mod_cast hd
  have h100 : (100:ℝ) ≤ q ^ (89/180:ℝ) := le_trans (by norm_num) (field_saving hq)
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) h100 d) (by positivity))
  rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_add hq0]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  linarith [Nat.cast_nonneg (α := ℝ) n]

end

end SuperPolyChar2.Part59
