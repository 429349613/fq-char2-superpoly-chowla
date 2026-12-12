import SuperPolyChar2.Part59RelativeSign

/-!
# Endpoint estimates for the rational phase graph

The sharp cutoff retains its endpoint term. The Euler tail and the
prime-power replacement each use the stronger exponent from Part 59.
-/

namespace SuperPolyChar2.Part61

open Polynomial Filter Char2Chowla.Part27a1 Part59
open scoped Topology

/-- The margin 1/400000 absorbs every fixed polynomial in the degree. -/
theorem graph_absorb {q : ℝ} (hq : 1 < q) (C : ℝ) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * ((n : ℝ)^d * (q^(-(1 : ℝ)/80000))^n) ≤
      (q^(-(1 : ℝ)/100000))^n := by
  have hp := lt_trans zero_lt_one hq
  have he : q^(-(1 : ℝ)/80000) = q^(-(1 : ℝ)/400000) * q^(-(1 : ℝ)/100000) := by
    rw [← Real.rpow_add hp]
    congr 1
    norm_num
  have hr := Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num : -(1 : ℝ)/400000 < 0)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one d (by positivity) hr).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [he, mul_pow, ← mul_assoc, ← mul_assoc]
  apply mul_le_of_le_one_left (by positivity)
  rw [mul_assoc]
  exact hn.le

private theorem graph_rate_le {q : ℝ} (hq : 1 < q) (n : ℕ) :
    (q^(-(1 : ℝ)/4000))^n ≤ (q^(-(1 : ℝ)/100000))^n :=
  pow_le_pow_left₀ (Real.rpow_nonneg (zero_le_one.trans hq.le) _)
    (Real.rpow_le_rpow_of_exponent_le hq.le (by norm_num)) n

variable {K : Type*} [Field K] [Fintype K] {h : K[X]}

/-- Error from replacing the finite main term by the limiting singular series. -/
theorem graph_tail (hm : h.Monic) (hd : h.natDegree = 2) (hq : 4096 ≤ qK K) :
    ∀ᶠ n : ℕ in atTop, |progressionMain h (17*n/25) - shortSeries h| ≤
      ((qK K : ℝ)^(-(1 : ℝ)/100000))^n := by
  have hp : (4096 : ℝ) ≤ qK K := by exact_mod_cast hq
  have hr : (qK K : ℝ)^(-(1 : ℝ)/4) ≤ 1/2 := (shortRatio_le hp).trans (by norm_num)
  have hc : ∀ᶠ n : ℕ in atTop, n ≤ 2 * (17*n/25) ∧ 17*n/25 ≤ n := by
    filter_upwards [eventually_ge_atTop (5 : ℕ)] with n hn
    omega
  filter_upwards [tail_saving_cutoff hp (fun n => 17*n/25) hc] with n hn
  change |shortMain h (17*n/25) - shortSeries h| ≤ _
  rw [shortMain_formula, shortSeries]
  exact (series_truncation (by positivity) hr (shortKernel_cum_q_bound hm.ne_zero hd.le hq) _).trans
    (hn.trans (graph_rate_le (by linarith) n))

/-- Replacing both Mangoldt weights by prime indicators in the normalized count. -/
theorem graph_power_error [CharP K 2] (hm : h.Monic) (hd : h.natDegree = 2)
    (hq : 4096 ≤ qK K) :
    ∀ᶠ n : ℕ in atTop,
      |(n : ℝ)^2 * (primePairs h n).card / (qK K : ℝ)^n -
        unitCorrelation h n / (qK K : ℝ)^n| ≤
        ((qK K : ℝ)^(-(1 : ℝ)/100000))^n := by
  have hq1 : (1 : ℝ) < qK K := by exact_mod_cast (show 1 < qK K by omega)
  filter_upwards [eventually_ge_atTop (3 : ℕ), absorb_polynomial hq1 2 2] with n hn hp
  exact (prime_normalized_bound hm.ne_zero (by omega) hq).trans (hp.trans (graph_rate_le hq1 n))

end SuperPolyChar2.Part61
