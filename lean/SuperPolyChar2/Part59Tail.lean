import SuperPolyChar2.Part59Quantitative

/-! # Endpoint and geometric tail of the finite divisor main term -/

namespace SuperPolyChar2.Part59

open Finset Filter
open scoped Topology
noncomputable section

theorem series_truncation {f : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1/2)
    (bound : ∀ i : ℕ, |f i| ≤ 3/2 * r^i) (d : ℕ) :
    |((∑ i ∈ range d, f i) - (d:ℝ)*f d) - ∑' i, f i| ≤
      (3 + (d:ℝ) * (3/2)) * r^d := by
  have h1 : r < 1 := by linarith
  have major := summable_geometric_of_lt_one hr h1
  have hn : Summable (fun i => ‖f i‖) := by
    apply (major.mul_left (3/2:ℝ)).of_nonneg_of_le (fun i => norm_nonneg (f i))
    simpa only [Real.norm_eq_abs] using bound
  have hm : Summable f := hn.of_norm
  have hm' : Summable (fun i : ℕ => ‖f (i + d)‖) := (summable_nat_add_iff d).mpr hn
  have tail : |∑' i, f (i + d)| ≤ 3 * r^d := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hm').trans ?_
    have ht (i : ℕ) : ‖f (i+d)‖ ≤ 3/2 * r^d * r^i := by
      rw [Real.norm_eq_abs, mul_assoc, ← pow_add, Nat.add_comm d i]
      exact bound _
    apply (hm'.tsum_le_tsum ht (major.mul_left _)).trans
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr h1, ← div_eq_mul_inv, div_le_iff₀
      (sub_pos.mpr h1)]
    exact (show 3/2*r^d = 3*r^d*(1/2) by ring).le.trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  rw [← hm.sum_add_tsum_nat_add d]
  have endpoint : |(d:ℝ) * f d| ≤ (d:ℝ) * (3/2 * r^d) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    exact mul_le_mul_of_nonneg_left (bound d) (by positivity)
  calc
    _ = |(d:ℝ) * f d + ∑' i, f (i+d)| := by
      rw [← abs_neg]
      congr 1
      ring
    _ ≤ _ := (abs_add_le ..).trans ((add_le_add endpoint tail).trans_eq (by ring))

theorem tail_saving_cutoff {q : ℝ} (hq : 4096 ≤ q) (J : ℕ → ℕ)
    (hc : ∀ᶠ n : ℕ in atTop, n ≤ 2 * J n ∧ J n ≤ n) :
    ∀ᶠ n : ℕ in atTop,
      (3 + (J n:ℝ) * (3/2)) * (q^(-(1:ℝ)/4))^(J n) ≤
      (q^(-(1:ℝ)/4000))^n := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  filter_upwards [eventually_ge_atTop (5:ℕ), absorb_polynomial hq1 5 1, hc] with n hn h hj
  have hu : (J n:ℝ) ≤ n := by exact_mod_cast hj.2
  have hl : (n:ℝ) ≤ 2 * (J n:ℝ) := by exact_mod_cast hj.1
  have h5 : (5:ℝ) ≤ n := by exact_mod_cast hn
  rw [pow_one, ← mul_assoc] at h
  apply le_trans _ h
  apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
  rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_mul_natCast hq0.le]
  apply Real.rpow_le_rpow_of_exponent_le hq1.le
  linarith

theorem tail_saving {q : ℝ} (hq : 16384 ≤ q) :
    ∀ᶠ n : ℕ in atTop,
      (3 + (↑(18*n/25:ℕ) : ℝ) * (3/2)) * (q^(-(1:ℝ)/4))^(18*n/25) ≤
      (q^(-(1:ℝ)/4000))^n := by
  refine tail_saving_cutoff (by linarith) (fun n => 18*n/25) ?_
  filter_upwards [eventually_ge_atTop (5:ℕ)] with n hn
  omega

end
end SuperPolyChar2.Part59
