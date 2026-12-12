import SuperPolyChar2.Part59Arithmetic
import SuperPolyChar2.Part59Exponent
import SuperPolyChar2.Part47eArithmeticInputs
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Short divisors and squarefree progressions

The progression estimate is an explicit input for individual moduli.
The summation, unit restriction, normalization and limit are proved below.
-/

namespace SuperPolyChar2.Part59

open Polynomial Finset Filter Char2Chowla.Part27a1 Part46f Part47e
open scoped Classical Topology

noncomputable section

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

/-- Main term after normalization by the size of the monic layer. -/
def progressionMain (h : K[X]) (J : ℕ) : ℝ :=
  ∑ j ∈ range (J + 1), ∑ C ∈ monics K j,
    if IsCoprime h C then -(j : ℝ) * (muK C : ℝ) / (residueUnitCount C : ℝ) else 0

/-- External estimate on a single reduced progression, uniform in the degree and modulus. -/
def ProgressionBound (h : K[X]) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
    ∀ j : ℕ, 1 ≤ j → j ≤ 18 * n / 25 → ∀ C ∈ monics K j,
      Squarefree C → IsCoprime h C →
        |unitProgression h C n - (qK K : ℝ)^n / (residueUnitCount C : ℝ)| ≤
          A * (qK K : ℝ)^((n : ℝ) - j) * (100 : ℝ)^(n - j) *
            (qK K : ℝ)^(-((n - j : ℕ) : ℝ) / 2)

/-- An unreduced residue cannot contribute after the unit restriction. -/
theorem unitProgression_eq_zero {h C : K[X]} (hC : ¬ IsCoprime h C) (n : ℕ) :
    unitProgression h C n = 0 := by
  unfold unitProgression
  apply sum_eq_zero
  intro F _
  apply ite_eq_right
  rintro ⟨hf, hd⟩
  have hfh : IsCoprime (F + h) h := by simpa using hf.add_mul_left_left 1
  exact hC (hfh.symm.of_isCoprime_of_dvd_right hd)

private theorem short_modulus_error {h C : K[X]} {n j : ℕ} {A D : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hj : j ≤ n)
    (hb : 1 ≤ j → Squarefree C → IsCoprime h C →
      |unitProgression h C n - (qK K : ℝ)^n / (residueUnitCount C : ℝ)| ≤
        A * (qK K : ℝ)^(n - j) * D) :
    |-(j : ℝ) * (muK C : ℝ) * unitProgression h C n -
        (if IsCoprime h C then -(j : ℝ) * (muK C : ℝ) / (residueUnitCount C : ℝ)
          else 0) * (qK K : ℝ)^n| ≤
      (n : ℝ) * A * (qK K : ℝ)^(n - j) * D := by
  by_cases hzero : j = 0
  · simp only [hzero, Nat.cast_zero, neg_zero, zero_mul, zero_div, ite_self, sub_zero, abs_zero]
    positivity
  by_cases hs : Squarefree C
  · by_cases hc : IsCoprime h C
    · have huw : |-(j : ℝ) * (muK C : ℝ)| ≤ (n : ℝ) := by
        rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg j)]
        have hm : |(muK C : ℝ)| ≤ 1 := by exact_mod_cast abs_muK_le_one C
        exact (mul_le_of_le_one_right (by positivity) hm).trans (by exact_mod_cast hj)
      have he := hb (by omega) hs hc
      rw [ite_eq_left hc]
      calc
        _ = |-(j : ℝ) * (muK C : ℝ) *
            (unitProgression h C n - (qK K : ℝ)^n / (residueUnitCount C : ℝ))| := by
          congr 1
          ring
        _ ≤ (n : ℝ) * (A * (qK K : ℝ)^(n - j) * D) := by
          rw [abs_mul]
          exact mul_le_mul huw he (abs_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right hc, unitProgression_eq_zero hc, mul_zero, zero_mul, sub_zero, abs_zero]
      positivity
  · simp only [muK_of_not_squarefree hs, Int.cast_zero, mul_zero, zero_mul, zero_div,
      ite_self, sub_zero, abs_zero]
    positivity

/-- A common relative error per modulus costs at most a quadratic factor over all
degree layers. Both the cutoff and the nonnegative error budget are arbitrary. -/
theorem shortContribution_error_of_pointwise {h : K[X]} {n J : ℕ} {A D : ℝ}
    (hn1 : 1 ≤ n) (hJ : J ≤ n) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hn : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ C ∈ monics K j,
      Squarefree C → IsCoprime h C →
        |unitProgression h C n - (qK K : ℝ)^n / (residueUnitCount C : ℝ)| ≤
          A * (qK K : ℝ)^(n - j) * D) :
    |shortContribution h n J / (qK K : ℝ)^n - progressionMain h J| ≤
      2 * A * ((n : ℝ)^2 * D) := by
  have hq0 : 0 < (qK K : ℝ) := by exact_mod_cast (show 0 < qK K from Fintype.card_pos)
  have hcard (j : ℕ) : (monics K j).card = qK K ^ j := by
    rw [monics, card_image_of_injective _ Subtype.val_injective, card_univ, card_monicDegK]
  rw [div_sub' (pow_pos hq0 n).ne', mul_comm ((qK K : ℝ)^n) (progressionMain h _),
      abs_div, abs_of_pos (pow_pos hq0 n),
      div_le_iff₀ (pow_pos hq0 n)]
  unfold shortContribution progressionMain
  rw [Finset.sum_mul, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _j ∈ range (J + 1), (n : ℝ) * A * (qK K : ℝ)^n * D := by
      apply sum_le_sum
      intro j hj
      have hj' : j ≤ J := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [Finset.sum_mul, ← sum_sub_distrib]
      apply (abs_sum_le_sum_abs ..).trans
      calc
        _ ≤ ∑ _C ∈ monics K j, (n : ℝ) * A * (qK K : ℝ)^(n - j) * D := by
          apply sum_le_sum
          intro C hC
          exact short_modulus_error hA hD (hj'.trans hJ) (fun hpos => hn j hpos hj' C hC)
        _ = _ := by
          rw [sum_const, nsmul_eq_mul, hcard, Nat.cast_pow]
          calc
            _ = (n : ℝ) * A * ((qK K : ℝ)^j * (qK K : ℝ)^(n - j)) * D := by ring
            _ = _ := by rw [← pow_add, Nat.add_sub_of_le (by omega : j ≤ n)]
    _ ≤ 2 * (n : ℝ) * ((n : ℝ) * A * (qK K : ℝ)^n * D) := by
      rw [sum_const, nsmul_eq_mul, card_range]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show J + 1 ≤ 2 * n by omega)) (by positivity)
    _ = _ := by ring

/-- The normalized error is bounded by a quadratic factor times a geometric sequence. -/
theorem shortContribution_error_bound {h : K[X]} (hq : 16384 ≤ qK K)
    (hp : ProgressionBound h) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      |shortContribution h n (18 * n / 25) / (qK K : ℝ)^n - progressionMain h (18 * n / 25)| ≤
        2 * A * ((n : ℝ)^2 * ((qK K : ℝ)^(-(3 : ℝ) / 10000))^n) := by
  have hqr : (16384 : ℝ) ≤ qK K := by exact_mod_cast hq
  have hq0 : 0 < (qK K : ℝ) := by linarith
  obtain ⟨A, hA, hb⟩ := hp
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb, eventually_ge_atTop 1] with n hn hn1
  refine shortContribution_error_of_pointwise hn1 (by omega) hA (by positivity) ?_
  intro j hj hj' C hC hs hc
  have he := hn j hj hj' C hC hs hc
  rw [← Nat.cast_sub (by omega : j ≤ n), Real.rpow_natCast, mul_assoc] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_mul_natCast hq0.le,
    show (-(3 : ℝ) / 10000) * n = -(3 : ℝ) * n / 10000 by ring]
  exact short_degree_bound hqr (by omega)

/-- The normalized short-divisor contribution agrees asymptotically with its main term. -/
theorem shortContribution_error {h : K[X]} (hq : 16384 ≤ qK K)
    (hp : ProgressionBound h) :
    Tendsto (fun n : ℕ => shortContribution h n (18 * n / 25) / (qK K : ℝ)^n -
      progressionMain h (18 * n / 25)) atTop (𝓝 0) := by
  obtain ⟨A, _, hb⟩ := shortContribution_error_bound hq hp
  have hq1 : (1 : ℝ) < qK K := by exact_mod_cast (show 1 < qK K by omega)
  have hr : |(qK K : ℝ)^(-(3 : ℝ) / 10000)| < 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq1 (by norm_num)
  have hz := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hr).const_mul (2 * A)
  rw [mul_zero] at hz
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  simpa only [Real.norm_eq_abs] using hb

end

end SuperPolyChar2.Part59
