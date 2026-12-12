import SuperPolyChar2.Part59Long
import SuperPolyChar2.Part59Powers
import SuperPolyChar2.Part59Progressions
import SuperPolyChar2.Part59Switch

/-!
# A conditional quantitative comparison with the finite arithmetic main term

The two hypotheses are a progression estimate on individual moduli and
a pair of dimension profiles for the actual relative sign sums. Neither is
a prime-pair estimate. The finite main term has no unknown parameters.
-/

namespace SuperPolyChar2.Part59

open Polynomial Filter Char2Chowla.Part27a1
open scoped Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem absorb_polynomial {q : ℝ} (hq : 1 < q) (C : ℝ) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * ((n:ℝ)^d * (q^(-(3:ℝ)/10000))^n) ≤
      (q^(-(1:ℝ)/4000))^n := by
  have hp := lt_trans zero_lt_one hq
  have he : q^(-(3:ℝ)/10000) = q^(-(1:ℝ)/20000) * q^(-(1:ℝ)/4000) := by
    rw [← Real.rpow_add hp]; congr 1; norm_num
  have hr := Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num : -(1:ℝ)/20000 < 0)
  have H := (tendsto_pow_const_mul_const_pow_of_lt_one d (by positivity) hr).const_mul C
  rw [mul_zero] at H
  filter_upwards [H.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [he,mul_pow,← mul_assoc,← mul_assoc]
  apply mul_le_of_le_one_left (by positivity)
  rw [mul_assoc]
  exact hn.le

theorem prime_normalized_bound {h : K[X]} (h0 : h ≠ 0) {n : ℕ}
    (hn : h.natDegree < n) (hq : 4096 ≤ qK K) :
    |(n:ℝ)^2 * (primePairs h n).card / (qK K:ℝ)^n -
      unitCorrelation h n / (qK K:ℝ)^n| ≤
       2 * ((n:ℝ)^2 * ((qK K:ℝ)^(-(3:ℝ)/10000))^n) := by
  have hq1 : (1:ℝ) < qK K := by exact_mod_cast (show 1 < qK K by omega)
  have hp := lt_trans zero_lt_one hq1
  rw [abs_sub_comm, ← sub_div, abs_div, abs_of_pos (pow_pos hp n)]
  apply (div_le_div_of_nonneg_right (unitCorrelation_prime_error h0 hn)
    (pow_pos hp n).le).trans
  rw [mul_div_assoc, mul_div_assoc, ← div_pow, Real.sqrt_eq_rpow]
  have hk : (qK K:ℝ)^(1/2:ℝ) / (qK K:ℝ) ≤ (qK K:ℝ)^(-(3:ℝ)/10000) := by
    rw [← Real.rpow_sub_one hp.ne']
    exact Real.rpow_le_rpow_of_exponent_le hq1.le (by norm_num)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hk _) (by positivity)) (by norm_num)

/-- The error compared to the moving, fully specified divisor sum saves
1/4000 in the exponent. No singular-series limit is used here. -/
theorem ordered_count_vs_truncation {h : K[X]} (h0 : h ≠ 0) (hh : h.natDegree ≤ 2)
    (hq : 16384 ≤ qK K) (hp : ProgressionBound h) (hg : SignProfiles h) :
    ∀ᶠ n : ℕ in atTop,
      |(n:ℝ)^2 * (primePairs h n).card -
        (qK K:ℝ)^n * progressionMain h (18*n/25)| ≤
        3 * (qK K:ℝ)^(((1:ℝ) - 1/4000) * n) := by
  let q : ℝ := qK K
  have hq1 : 1 < q := by
    unfold q
    exact_mod_cast (show 1 < qK K by omega)
  have hq0 := lt_trans zero_lt_one hq1
  obtain ⟨A,_,herr⟩ := shortContribution_error_bound hq hp
  filter_upwards [eventually_ge_atTop 41, herr, absorb_polynomial hq1 (2*A) 2,
    absorb_polynomial hq1 (256*q) 6, absorb_polynomial hq1 2 2] with n hn hs es el ep
  let t := (q^(-(1:ℝ)/4000))^n
  let y := progressionMain h (18*n/25)
  let x := (n:ℝ)^2 * (primePairs h n).card
  have he := unitCorrelation_eq (h:=h) (n:=n) (J:=18*n/25) (by omega) (by omega)
  have ha : |x / q^n - unitCorrelation h n / q^n| ≤ t :=
    (prime_normalized_bound h0 (by omega) (by omega)).trans ep
  have hb : |shortContribution h n (18*n/25) / q^n - y| ≤ t := hs.trans es
  have hc : |longContribution h n (18*n/25) / q^n| ≤ t :=
    (normalized_long_le hn hh hq hg).trans el
  have total : |x / q^n - y| ≤ 3*t := by
    rw [he,add_div] at ha
    rw [abs_le] at ha hb hc ⊢
    constructor <;> linarith
  change |x - q^n * y| ≤ 3 * q^(((1:ℝ) - 1/4000) * n)
  have nz := (pow_pos hq0 n).ne'
  rw [show x - q^n*y = q^n * (x / q^n - y) by rw [mul_sub, mul_div_cancel₀ _ nz],
    abs_mul, abs_of_pos (pow_pos hq0 n)]
  apply (mul_le_mul_of_nonneg_left total (pow_pos hq0 n).le).trans_eq
  unfold t
  rw [mul_left_comm, ← Real.rpow_mul_natCast hq0.le, ← Real.rpow_natCast q n,
    ← Real.rpow_add hq0]
  congr 2
  ring

/-- Transfer the main-term limit using only the two named inputs. -/
theorem correlation_of_limit {h : K[X]} {S : ℝ} (hh : h.natDegree ≤ 2)
    (hq : 16384 ≤ qK K) (hp : ProgressionBound h) (hg : SignProfiles h)
    (hm : Tendsto (progressionMain h) atTop (𝓝 S)) :
    Tendsto (fun n : ℕ => unitCorrelation h n / (qK K:ℝ)^n) atTop (𝓝 S) := by
  have ht : Tendsto (fun n : ℕ => 18*n/25) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (25*b)] with n hn
    omega
  have hs := ((shortContribution_error hq hp).add (hm.comp ht)).add
    (longContribution_tendsto hh hq hg)
  rw [zero_add, add_zero] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_ge_atTop 41] with n hn
  simp only [Function.comp_apply, sub_add_cancel]
  rw [unitCorrelation_eq (h:=h) (n:=n) (J:=18*n/25) (by omega) (by omega), add_div]

end
end SuperPolyChar2.Part59
