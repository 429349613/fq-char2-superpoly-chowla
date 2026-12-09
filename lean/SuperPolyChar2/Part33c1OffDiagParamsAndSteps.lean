import SuperPolyChar2.Part33bRankinGcdAndDegDrop

/-!
# Frontier 4B — Part 33c1: Analytic Parameters & General-Λ Step 1 / Step 2 `T`-Dual VdC Bounds

Provides the modular off-diagonal building blocks imported by `Part33cSemiprimeChowlaAndGoldbach`:
1. `SemiprimeParamsK` & `exists_semiprime_params_K`: uniform analytic parameters `(j₀, κ₀, hstar, j₁, D₀, D_gcd, K_top)` depending only on `(K, k, m)`.
2. `avg_top_subBox_le` & `isBadSingleCondK`: top-coefficient sub-box averaging helper and single-conductor AP bad predicate.
3. `good_row_step1_avg_le`: Step 1 good-row General-Λ VdC bound (`≤ vdcPowConst (8 * k) 1 (4 * k) / m^3`).
4. `good_col_step2_pair_le`: Step 2 `T`-dual cross-good column-pair General-Λ VdC bound (`≤ vdcPowConst (16 * k) 1 (8 * k) / m^4`).
-/

namespace SuperPolyChar2.Part33c1

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C
open Char2Chowla.Part29b
open Char2Chowla.Part29c1
open SuperPolyChar2.Part32b
open SuperPolyChar2.Part33a
open SuperPolyChar2.Part33b
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Bundled analytic parameters for the unified 2D Quadrant + General-Λ off-diagonal engine at
parameter `m = A / 2` and multiplicity `k ≥ 1`. Depends ONLY on `(K, k, m)`. -/
structure SemiprimeParamsK (K : Type*) [Field K] [Fintype K] [CharP K 2] (k m : ℕ) where
  j₀ : ℕ
  κ₀ : ℕ
  hstar : ℕ
  j₁ : ℕ
  D₀ : ℕ
  D_gcd : ℕ
  K_top : ℕ
  hK_top : K_top = 2 * κ₀ + 8
  hj0_1 : 1 ≤ j₀
  hκ0_1 : 1 ≤ κ₀
  hj1_1 : 1 ≤ j₁
  hfit : 200 * (k ^ 2 + 1) * (j₀ + κ₀ + hstar + j₁ + 10) ≤ m
  hD0_def : D₀ = m / (100 * k)
  hDgcd_def : D_gcd = m / (100 * k ^ 2)
  hW16_1 : ((2 : ℝ) ^ (3 * (8 * k) + 2) * (1 : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₀
  hW16_2 : ((2 : ℝ) ^ (3 * (16 * k) + 2) * (1 : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₀
  hqj0 : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-(vdcExpThreshold (16 * k) 4 : ℤ))
  hqκ0 : (qK K : ℝ) ^ (-(κ₀ : ℤ)) ≤ 1 / (m : ℝ) ^ 5
  hqhst : (qK K : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2
  hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ 1 / (m : ℝ) ^ 6
  hqmb16 : (qK K : ℝ) ^ (-(((m - K_top) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(vdcExpThreshold (16 * k) 4 : ℤ))
  hrk_sm : (qK K : ℝ) ^ (-(1 / (2 * (j₀ : ℝ))) * (D₀ : ℝ)) *
      Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ ((1 / (2 * (j₀ : ℝ))) * (j₀ : ℝ))) ≤ 1 / (m : ℝ) ^ 2
  hrk_gcd : (qK K : ℝ) ^ (-(1 / (2 * (j₁ : ℝ))) * (D_gcd : ℝ)) *
      Real.exp (4 * (j₁ : ℝ) * (qK K : ℝ) ^ ((1 / (2 * (j₁ : ℝ))) * (j₁ : ℝ))) ≤ 1 / (m : ℝ) ^ 5
  hsqf_hi : (qK K : ℝ) ^ (((m + m / (50 * k ^ 2) + 1 : ℕ) : ℝ) / 2 - (m : ℝ)) ≤ 1 / (m : ℝ) ^ 2
  hj0_log : (j₀ : ℝ) ≤ (((vdcExpThreshold (16 * k) 4 : ℝ) + 20) / Real.log (qK K : ℝ) +
    (16 * (3 * (16 * k) + 2 + 1) + 20 : ℝ)) * Real.log (m : ℝ)
  hκ0_log : (κ₀ : ℝ) ≤ (5 / Real.log (qK K : ℝ) + 2) * Real.log (m : ℝ)

set_option maxHeartbeats 1600000 in
theorem exists_semiprime_params_K {k : ℕ} (hk : 1 ≤ k) :
    ∃ M₀ : ℕ, 10000 * k ^ 2 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m → Nonempty (SemiprimeParamsK K k m) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by linarith
  have hlogq : 0 < Real.log (qK K : ℝ) := Real.log_pos (by linarith)
  set E₂ : ℕ := vdcExpThreshold (16 * k) 4
  set j₀_min : ℕ := 16 * (3 * (16 * k) + 2 + 1) + 1
  set B0 : ℝ := ((E₂ : ℝ) + 20) / Real.log (qK K : ℝ) + (j₀_min : ℝ) + 19
  have hB0_ge1 : 1 ≤ B0 := by
    dsimp only [B0, j₀_min]; linarith [div_nonneg (by positivity : (0 : ℝ) ≤ (E₂ : ℝ) + 20) hlogq.le]
  have hB0_ge19 : 19 ≤ B0 := by
    dsimp only [B0, j₀_min]; linarith [div_nonneg (by positivity : (0 : ℝ) ≤ (E₂ : ℝ) + 20) hlogq.le]
  set Pbig : ℝ := 200 * ((k ^ 2 + 1 : ℕ) : ℝ) * B0 +
    32000 * ((k ^ 2 + 1 : ℕ) : ℝ) * B0 ^ 2 * (qK K : ℝ) / Real.log (qK K : ℝ) + 1000
  obtain ⟨M1, hM1⟩ := exists_nat_gt (Pbig ^ 2)
  refine ⟨max M1 (10000 * k ^ 2), le_max_right _ _, fun m hm => ?_⟩
  have hm10k : 10000 * k ^ 2 ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by nlinarith : 0 < m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
    have h3 : Real.exp 1 ≤ (m : ℝ) := by
      have := Real.exp_one_lt_d9; have : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by nlinarith : 10000 ≤ m)
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hlog_fourth : Real.log (m : ℝ) ≤ 4 * (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : Real.log ((m : ℝ) ^ (1 / 4 : ℝ)) ≤ (m : ℝ) ^ (1 / 4 : ℝ) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hm_pos _)).trans (by linarith)
    rw [Real.log_rpow hm_pos] at h1; linarith
  have hlogsq : (Real.log (m : ℝ)) ^ 2 ≤ 16 * Real.sqrt (m : ℝ) := by
    have hsq := pow_le_pow_left₀ (by linarith) hlog_fourth 2
    have hrp : ((m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (m : ℝ) := by
      rw [← Real.rpow_natCast ((m : ℝ) ^ _) 2, ← Real.rpow_mul hm_pos.le, Real.sqrt_eq_rpow]
      congr 1; norm_num
    nlinarith
  have hPbig_nn : 0 ≤ Pbig := by dsimp only [Pbig]; positivity
  have hsqrt_gt : Pbig < Real.sqrt (m : ℝ) := by
    have hlt : Pbig ^ 2 < (m : ℝ) := hM1.trans_le (by exact_mod_cast (le_trans (le_max_left _ _) hm))
    rw [← Real.sqrt_sq hPbig_nn]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  have hsq_m : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
  set j₀ := Nat.ceil ((E₂ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ)) + j₀_min
  set κ₀ := Nat.ceil (5 * Real.log (m : ℝ) / Real.log (qK K : ℝ)) + 1
  set hstar := Nat.ceil (4 * Real.log (m : ℝ) / Real.log (qK K : ℝ)) + 1
  set j₁ := Nat.ceil (6 * Real.log (m : ℝ) / Real.log (qK K : ℝ)) + 1
  set D₀ := m / (100 * k)
  set D_gcd := m / (100 * k ^ 2)
  set K_top := 2 * κ₀ + 8
  have hj0_le : (j₀ : ℝ) ≤ B0 * Real.log (m : ℝ) := by
    dsimp only [j₀, B0]; push_cast
    have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (E₂ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))).le
    have hmul : (E₂ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) = ((E₂ : ℝ) / Real.log (qK K : ℝ)) * Real.log (m : ℝ) := by ring
    have hdiv : ((E₂ : ℝ) + 20) / Real.log (qK K : ℝ) = (E₂ : ℝ) / Real.log (qK K : ℝ) + 20 / Real.log (qK K : ℝ) := by ring
    rw [hmul] at hc ⊢; rw [hdiv]
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 20) hlogq]
  have hκ0_le : (κ₀ : ℝ) ≤ (5 / Real.log (qK K : ℝ) + 2) * Real.log (m : ℝ) := by
    dsimp only [κ₀]; push_cast
    have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 5 * Real.log (m : ℝ) / Real.log (qK K : ℝ))).le
    have hmul : 5 * Real.log (m : ℝ) / Real.log (qK K : ℝ) = (5 / Real.log (qK K : ℝ)) * Real.log (m : ℝ) := by ring
    rw [hmul] at hc ⊢; nlinarith
  have hhst_le : (hstar : ℝ) ≤ (4 / Real.log (qK K : ℝ) + 2) * Real.log (m : ℝ) := by
    dsimp only [hstar]; push_cast
    have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * Real.log (m : ℝ) / Real.log (qK K : ℝ))).le
    have hmul : 4 * Real.log (m : ℝ) / Real.log (qK K : ℝ) = (4 / Real.log (qK K : ℝ)) * Real.log (m : ℝ) := by ring
    rw [hmul] at hc ⊢; nlinarith
  have hj1_le : (j₁ : ℝ) ≤ (6 / Real.log (qK K : ℝ) + 2) * Real.log (m : ℝ) := by
    dsimp only [j₁]; push_cast
    have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 6 * Real.log (m : ℝ) / Real.log (qK K : ℝ))).le
    have hmul : 6 * Real.log (m : ℝ) / Real.log (qK K : ℝ) = (6 / Real.log (qK K : ℝ)) * Real.log (m : ℝ) := by ring
    rw [hmul] at hc ⊢; nlinarith
  have hj1_le_B0 : (j₁ : ℝ) ≤ B0 * Real.log (m : ℝ) := by
    refine hj1_le.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    dsimp only [B0, j₀_min]
    have h1 : 6 / Real.log (qK K : ℝ) ≤ ((E₂ : ℝ) + 20) / Real.log (qK K : ℝ) :=
      div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (E₂ : ℝ) by positivity]) hlogq.le
    linarith
  have hsum_R : ((200 * (k ^ 2 + 1) * (j₀ + κ₀ + hstar + j₁ + 10) : ℕ) : ℝ) ≤ (m : ℝ) := by
    push_cast
    have h1 : (j₀ : ℝ) + (κ₀ : ℝ) + (hstar : ℝ) + (j₁ : ℝ) + 10 ≤ B0 * Real.log (m : ℝ) := by
      dsimp only [j₀, B0]; push_cast
      have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (E₂ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))).le
      have hmul : (E₂ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) = ((E₂ : ℝ) / Real.log (qK K : ℝ)) * Real.log (m : ℝ) := by ring
      have hdiv : ((E₂ : ℝ) + 20) / Real.log (qK K : ℝ) =
          (E₂ : ℝ) / Real.log (qK K : ℝ) + 5 / Real.log (qK K : ℝ) + 4 / Real.log (qK K : ℝ) +
          6 / Real.log (qK K : ℝ) + 5 / Real.log (qK K : ℝ) := by ring
      rw [hmul] at hc ⊢; rw [hdiv]
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 5) hlogq]
    have h2 : 200 * ((k : ℝ) ^ 2 + 1) * B0 ≤ Pbig := by
      dsimp only [Pbig]; push_cast
      linarith [show (0 : ℝ) ≤ 32000 * ((k : ℝ) ^ 2 + 1) * B0 ^ 2 * (qK K : ℝ) / Real.log (qK K : ℝ) + 1000 by positivity]
    have hlog_sq : Real.log (m : ℝ) ≤ Real.sqrt (m : ℝ) := by
      have h16 : (16 : ℝ) ≤ Real.sqrt (m : ℝ) := by
        have : (16 : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast (by nlinarith : 256 ≤ m)
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]; exact Real.sqrt_le_sqrt this
      nlinarith [Real.sqrt_nonneg (m : ℝ)]
    calc _ ≤ (200 * ((k : ℝ) ^ 2 + 1) * B0) * Real.log (m : ℝ) := by nlinarith
      _ ≤ Pbig * Real.sqrt (m : ℝ) := mul_le_mul h2 hlog_sq (by linarith) hPbig_nn
      _ ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := mul_le_mul_of_nonneg_right hsqrt_gt.le (Real.sqrt_nonneg _)
      _ = (m : ℝ) := hsq_m
  have hfit_nat : 200 * (k ^ 2 + 1) * (j₀ + κ₀ + hstar + j₁ + 10) ≤ m := by exact_mod_cast hsum_R
  have hfit_lin : 200 * (j₀ + κ₀ + hstar + j₁ + 10) ≤ m := by nlinarith
  have hq_pow_le : ∀ (a c : ℕ), (c : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) ≤ (a : ℝ) →
      (qK K : ℝ) ^ (-(a : ℤ)) ≤ (m : ℝ) ^ (-(c : ℤ)) := fun a c hac => by
    rw [← Real.rpow_intCast, ← Real.rpow_intCast, Real.rpow_def_of_pos hqpos, Real.rpow_def_of_pos hm_pos]
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_iff₀ hlogq] at hac
    simp only [Int.cast_neg, Int.cast_natCast]; nlinarith
  have hqj0 : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) :=
    hq_pow_le j₀ E₂ (by dsimp only [j₀]; push_cast; linarith [Nat.le_ceil ((E₂ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))])
  have hqκ0 : (qK K : ℝ) ^ (-(κ₀ : ℤ)) ≤ 1 / (m : ℝ) ^ 5 := by
    have h1 := hq_pow_le κ₀ 5 (by dsimp only [κ₀]; push_cast; linarith [Nat.le_ceil (5 * Real.log (m : ℝ) / Real.log (qK K : ℝ))])
    simpa [zpow_neg, zpow_natCast, one_div] using h1
  have hqhst : (qK K : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2 := by
    rw [Real.rpow_def_of_pos hqpos, one_div, ← Real.rpow_natCast, ← Real.rpow_neg hm_pos.le, Real.rpow_def_of_pos hm_pos]
    refine Real.exp_le_exp.mpr ?_
    have hc := Nat.le_ceil (4 * Real.log (m : ℝ) / Real.log (qK K : ℝ))
    rw [div_le_iff₀ hlogq] at hc
    have : 4 * Real.log (m : ℝ) ≤ (hstar : ℝ) * Real.log (qK K : ℝ) := by dsimp only [hstar]; push_cast; nlinarith
    nlinarith
  have hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ 1 / (m : ℝ) ^ 6 := by
    have h1 := hq_pow_le j₁ 6 (by dsimp only [j₁]; push_cast; linarith [Nat.le_ceil (6 * Real.log (m : ℝ) / Real.log (qK K : ℝ))])
    simpa [zpow_neg, zpow_natCast, one_div] using h1
  have hqmb16 : (qK K : ℝ) ^ (-(((m - K_top) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) := by
    refine le_trans ?_ hqj0
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by dsimp only [K_top]; omega))
  have hqhalf : (qK K : ℝ) ^ (1 / 2 : ℝ) ≤ (qK K : ℝ) := by
    conv_rhs => rw [← Real.rpow_one (qK K : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hqge1 (by norm_num)
  have hD_rankin : ∀ (j_val D_val c_exp : ℕ) (c_mul : ℝ),
      1 ≤ j_val → (j_val : ℝ) ≤ B0 * Real.log (m : ℝ) →
      (m : ℝ) / (200 * ((k ^ 2 + 1 : ℕ) : ℝ)) ≤ (D_val : ℝ) →
      0 ≤ c_mul → c_mul ≤ 4 → c_exp ≤ 5 →
      (qK K : ℝ) ^ (-(1 / (2 * (j_val : ℝ))) * (D_val : ℝ)) *
        Real.exp (c_mul * (j_val : ℝ) * (qK K : ℝ) ^ ((1 / (2 * (j_val : ℝ))) * (j_val : ℝ))) ≤
        1 / (m : ℝ) ^ c_exp := fun j_val D_val c_exp c_mul hj1 hjB hDge hcm0 hcm4 hce5 => by
    have hjpos : (0 : ℝ) < (j_val : ℝ) := by exact_mod_cast (by omega : 0 < j_val)
    have hcan : (1 / (2 * (j_val : ℝ))) * (j_val : ℝ) = 1 / 2 := by field_simp [hjpos.ne']
    rw [hcan, Real.rpow_def_of_pos hqpos, ← Real.exp_add]
    conv_rhs => rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hm_pos.le, Real.rpow_def_of_pos hm_pos]
    refine Real.exp_le_exp.mpr ?_
    have hrew : Real.log (qK K : ℝ) * (-(1 / (2 * (j_val : ℝ))) * (D_val : ℝ)) =
        -((D_val : ℝ) * Real.log (qK K : ℝ) / (2 * (j_val : ℝ))) := by ring
    rw [hrew]
    have hdom : c_mul * (j_val : ℝ) * (qK K : ℝ) + (c_exp : ℝ) * Real.log (m : ℝ) ≤
        (D_val : ℝ) * Real.log (qK K : ℝ) / (2 * (j_val : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hceR : (c_exp : ℝ) ≤ 5 := by exact_mod_cast hce5
      have hLHS : (c_mul * (j_val : ℝ) * (qK K : ℝ) + (c_exp : ℝ) * Real.log (m : ℝ)) * (2 * (j_val : ℝ)) ≤
          10 * B0 ^ 2 * (qK K : ℝ) * (Real.log (m : ℝ)) ^ 2 := by
        have h1a : c_mul * (j_val : ℝ) * (qK K : ℝ) ≤ 4 * B0 * (qK K : ℝ) * Real.log (m : ℝ) := by
          have : c_mul * (j_val : ℝ) ≤ 4 * (B0 * Real.log (m : ℝ)) :=
            mul_le_mul hcm4 hjB (by positivity) (by norm_num)
          nlinarith
        have h1b : (c_exp : ℝ) * Real.log (m : ℝ) ≤ B0 * (qK K : ℝ) * Real.log (m : ℝ) := by
          have : (c_exp : ℝ) ≤ B0 * (qK K : ℝ) := by nlinarith
          exact mul_le_mul_of_nonneg_right this (by linarith)
        have h1 : c_mul * (j_val : ℝ) * (qK K : ℝ) + (c_exp : ℝ) * Real.log (m : ℝ) ≤
            5 * B0 * (qK K : ℝ) * Real.log (m : ℝ) := by linarith
        nlinarith [mul_le_mul h1 (by linarith : 2 * (j_val : ℝ) ≤ 2 * B0 * Real.log (m : ℝ)) (by positivity) (by positivity)]
      have hP_ge : 160 * B0 ^ 2 * (qK K : ℝ) * (200 * ((k ^ 2 + 1 : ℕ) : ℝ)) / Real.log (qK K : ℝ) ≤ Real.sqrt (m : ℝ) := by
        have hle : 160 * B0 ^ 2 * (qK K : ℝ) * (200 * ((k ^ 2 + 1 : ℕ) : ℝ)) / Real.log (qK K : ℝ) ≤ Pbig := by
          dsimp only [Pbig]
          have heq : 160 * B0 ^ 2 * (qK K : ℝ) * (200 * ((k ^ 2 + 1 : ℕ) : ℝ)) / Real.log (qK K : ℝ) =
              32000 * ((k ^ 2 + 1 : ℕ) : ℝ) * B0 ^ 2 * (qK K : ℝ) / Real.log (qK K : ℝ) := by ring
          rw [heq]; linarith [show (0 : ℝ) ≤ 200 * ((k ^ 2 + 1 : ℕ) : ℝ) * B0 + 1000 by positivity]
        exact hle.trans hsqrt_gt.le
      have hP_mul : 160 * B0 ^ 2 * (qK K : ℝ) * (200 * ((k ^ 2 + 1 : ℕ) : ℝ)) ≤ Real.sqrt (m : ℝ) * Real.log (qK K : ℝ) :=
        (div_le_iff₀ hlogq).mp hP_ge
      calc _ ≤ 10 * B0 ^ 2 * (qK K : ℝ) * (Real.log (m : ℝ)) ^ 2 := hLHS
        _ ≤ 10 * B0 ^ 2 * (qK K : ℝ) * (16 * Real.sqrt (m : ℝ)) := mul_le_mul_of_nonneg_left hlogsq (by positivity)
        _ = (160 * B0 ^ 2 * (qK K : ℝ) * (200 * ((k ^ 2 + 1 : ℕ) : ℝ))) * Real.sqrt (m : ℝ) / (200 * ((k ^ 2 + 1 : ℕ) : ℝ)) := by
            field_simp [show (200 * ((k ^ 2 + 1 : ℕ) : ℝ)) ≠ 0 by positivity]; ring
        _ ≤ (Real.sqrt (m : ℝ) * Real.log (qK K : ℝ)) * Real.sqrt (m : ℝ) / (200 * ((k ^ 2 + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hP_mul (Real.sqrt_nonneg _)) (by positivity)
        _ = ((m : ℝ) / (200 * ((k ^ 2 + 1 : ℕ) : ℝ))) * Real.log (qK K : ℝ) := by
            calc _ = (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) * Real.log (qK K : ℝ) / (200 * ((k ^ 2 + 1 : ℕ) : ℝ)) := by ring
              _ = _ := by rw [hsq_m]; ring
        _ ≤ (D_val : ℝ) * Real.log (qK K : ℝ) := mul_le_mul_of_nonneg_right hDge hlogq.le
    nlinarith [mul_le_mul_of_nonneg_left hqhalf (by positivity : 0 ≤ c_mul * (j_val : ℝ))]
  have hD0_ge : (m : ℝ) / (200 * ((k ^ 2 + 1 : ℕ) : ℝ)) ≤ (D₀ : ℝ) := by
    have hnat : m ≤ 200 * (k ^ 2 + 1) * D₀ := by
      dsimp only [D₀]; have := Nat.div_add_mod m (100 * k); have := Nat.mod_lt m (by positivity : 0 < 100 * k)
      have : k ≤ k ^ 2 + 1 := by nlinarith
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    have hR : (m : ℝ) ≤ ((200 * (k ^ 2 + 1) * D₀ : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR ⊢; linarith
  have hDgcd_ge : (m : ℝ) / (200 * ((k ^ 2 + 1 : ℕ) : ℝ)) ≤ (D_gcd : ℝ) := by
    have hnat : m ≤ 200 * (k ^ 2 + 1) * D_gcd := by
      dsimp only [D_gcd]; have := Nat.div_add_mod m (100 * k ^ 2); have := Nat.mod_lt m (by positivity : 0 < 100 * k ^ 2)
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    have hR : (m : ℝ) ≤ ((200 * (k ^ 2 + 1) * D_gcd : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR ⊢; linarith
  have hsqf_hi : (qK K : ℝ) ^ (((m + m / (50 * k ^ 2) + 1 : ℕ) : ℝ) / 2 - (m : ℝ)) ≤ 1 / (m : ℝ) ^ 2 := by
    have hexp_le : ((m + m / (50 * k ^ 2) + 1 : ℕ) : ℝ) / 2 - (m : ℝ) ≤ -((hstar : ℝ) / 2) := by
      have h1 : m + m / (50 * k ^ 2) + 1 + hstar ≤ 2 * m := by
        have : m / (50 * k ^ 2) ≤ m / 50 := Nat.div_le_div_left (by nlinarith) (by decide)
        omega
      have hR : ((m + m / (50 * k ^ 2) + 1 : ℕ) : ℝ) + (hstar : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h1
      linarith
    refine (Real.rpow_le_rpow_of_exponent_le hqge1 hexp_le).trans ?_
    simpa [neg_div] using hqhst
  exact ⟨{
    j₀ := j₀, κ₀ := κ₀, hstar := hstar, j₁ := j₁, D₀ := D₀, D_gcd := D_gcd, K_top := K_top,
    hK_top := rfl,
    hj0_1 := by dsimp only [j₀, j₀_min]; omega,
    hκ0_1 := by dsimp only [κ₀]; omega,
    hj1_1 := by dsimp only [j₁]; omega,
    hfit := hfit_nat, hD0_def := rfl, hDgcd_def := rfl,
    hW16_1 := bugB2_walsh_condition_of_linear_gap (t_max := 8 * k) (L_eff := 1) (j₀ := j₀) (by dsimp only [j₀, j₀_min]; omega),
    hW16_2 := bugB2_walsh_condition_of_linear_gap (t_max := 16 * k) (L_eff := 1) (j₀ := j₀) (by dsimp only [j₀, j₀_min]; omega),
    hqj0 := hqj0, hqκ0 := hqκ0, hqhst := hqhst, hqj1 := hqj1, hqmb16 := hqmb16,
    hrk_sm := by simpa using hD_rankin j₀ D₀ 2 1 (by dsimp only [j₀, j₀_min]; omega) hj0_le hD0_ge (by norm_num) (by norm_num) (by omega),
    hrk_gcd := hD_rankin j₁ D_gcd 5 4 (by dsimp only [j₁]; omega) hj1_le_B0 hDgcd_ge (by norm_num) (by norm_num) (by omega),
    hsqf_hi := hsqf_hi,
    hj0_log := by refine hj0_le.trans (le_of_eq ?_); dsimp only [B0, E₂, j₀_min]; push_cast; ring,
    hκ0_log := hκ0_le }⟩

/-- Top-coefficient sub-box averaging helper: if every `top ∈ degreeLT K K_top` has
`|sum_subBox top| / q^(m_d - K_top) ≤ Bnd`, then `|∑ top, sum_subBox top| / q^m_d ≤ Bnd`. -/
theorem avg_top_subBox_le {m_d K_top : ℕ} (hK : K_top ≤ m_d) {Bnd : ℝ}
    (g : Polynomial.degreeLT K K_top → ℤ)
    (hg : ∀ top, |((g top : ℤ) : ℝ)| / (qK K : ℝ) ^ (m_d - K_top) ≤ Bnd) :
    letI : Fintype (Polynomial.degreeLT K K_top) := fintypeDegreeLTK K K_top
    |((∑ top : Polynomial.degreeLT K K_top, g top : ℤ) : ℝ)| / (qK K : ℝ) ^ m_d ≤ Bnd := by
  let _ : Fintype (Polynomial.degreeLT K K_top) := fintypeDegreeLTK K K_top
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqpow : (qK K : ℝ) ^ m_d = (qK K : ℝ) ^ K_top * (qK K : ℝ) ^ (m_d - K_top) := by
    rw [← pow_add, Nat.add_sub_of_le hK]
  rw [Int.cast_sum]
  calc |∑ top : Polynomial.degreeLT K K_top, ((g top : ℤ) : ℝ)| / (qK K : ℝ) ^ m_d
      ≤ (∑ top : Polynomial.degreeLT K K_top, |((g top : ℤ) : ℝ)|) / (qK K : ℝ) ^ m_d :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = (1 / (qK K : ℝ) ^ K_top) * ∑ top : Polynomial.degreeLT K K_top, |((g top : ℤ) : ℝ)| / (qK K : ℝ) ^ (m_d - K_top) := by
        rw [hqpow, Finset.sum_div, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by field_simp [hqpos.ne'])
    _ ≤ (1 / (qK K : ℝ) ^ K_top) * ∑ _top : Polynomial.degreeLT K K_top, Bnd :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun top _ => hg top)) (by positivity)
    _ = Bnd := by
        rw [Finset.sum_const, Finset.card_univ, card_degreeLTK, nsmul_eq_mul, Nat.cast_pow,
          ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]

/-- Single-conductor AP bad predicate (uniformly handles degree drop, sqfull, `j₀`-smooth, top & mid bands). -/
def isBadSingleCondK (d_min _d_max j₀ hstar D₀ aTop bTop aMid bMid : ℕ) (f : K[X]) : Prop :=
  f = 0 ∨ f.natDegree < d_min ∨
  hstar < (sqfullPartK f).natDegree ∨
  D₀ < (j0SmoothSqfK j₀ f).natDegree ∨
  (∃ P ∈ irredSuppK f, aTop ≤ P.natDegree ∧ P.natDegree ≤ bTop) ∨
  (∃ P ∈ irredSuppK f, aMid ≤ P.natDegree ∧ P.natDegree ≤ bMid)

set_option maxHeartbeats 1600000 in
/-- **Step 1 Good-Row General-Λ VdC Bound**: for any good row polynomial `v₁` of degree `≤ m`,
the average over `a₀ : α₀` is at most `vdcPowConst (8 * k) 1 (4 * k) / m^3`. -/
theorem good_row_step1_avg_le {k m B m₀ : ℕ} (hk : 1 ≤ k) (_hm10k : 10000 * k ^ 2 ≤ m)
    (hB2 : 2 ≤ B) (hB_le_m : 50 * k ^ 2 * B ≤ m) (hm₀ : m₀ = m ∨ m₀ = m + 1)
    (P : SemiprimeParamsK K k m) {Q₁ Q₂ : K[X]} (hQ1m : Q₁.Monic) (hQ2m : Q₂.Monic)
    (hQ1B : Q₁.natDegree = B) (hQ2B : Q₂.natDegree = B)
    (Eof Dof : Bool × Fin k → K[X]) (hE_deg : ∀ ri, (Eof ri).natDegree ≤ m + B + 1)
    (hD_deg : ∀ ri, (Dof ri).natDegree ≤ m + B)
    {α₀ : Type*} [Fintype α₀] (val₀ : α₀ → K[X])
    (hpart₀ : ∀ f : K[X] → ℤ,
      letI : Fintype (Polynomial.degreeLT K P.K_top) := fintypeDegreeLTK K P.K_top
      (∑ a₀ : α₀, f (val₀ a₀)) =
        ∑ top : Polynomial.degreeLT K P.K_top,
          ∑ x ∈ subBoxK ((m₀ - P.K_top + 1) / 2) ((m₀ - P.K_top) / 2) 0,
            f ((if m₀ = m then Polynomial.X ^ m₀ else 0) + top.1 * Polynomial.X ^ (m₀ - P.K_top) + frobNormMapK x))
    (v₁ : K[X]) (hv₁_deg : v₁.natDegree ≤ m)
    (hgood_s : ∀ ri : Bool × Fin k, ¬ isBadSingleCondK (m + B - P.κ₀) (m + B) P.j₀ P.hstar P.D₀
      (m₀ - P.K_top - P.j₀) (m + B) ((m₀ - P.K_top - P.j₀) / 2) ((m₀ - P.K_top + 1) / 2)
      ((if ri.1 then Q₂ else Q₁) * v₁ + Dof ri))
    (hgood_g : ∀ ri₁ ri₂ : Bool × Fin k, ri₁ ≠ ri₂ →
      (monicGcdK ((if ri₁.1 then Q₂ else Q₁) * v₁ + Dof ri₁)
        ((if ri₂.1 then Q₂ else Q₁) * v₁ + Dof ri₂)).natDegree ≤ P.D_gcd) :
    let Qof : Bool × Fin k → K[X] := fun ri => if ri.1 then Q₂ else Q₁
    |∑ a₀ : α₀, (∏ ri : Bool × Fin k,
        (muK ((Qof ri * val₀ a₀ + Eof ri) ^ 2 + Polynomial.X * (Qof ri * v₁ + Dof ri) ^ 2) : ℤ) : ℝ)| /
      (qK K : ℝ) ^ m₀ ≤
      vdcPowConst (8 * k) 1 (4 * k) / (m : ℝ) ^ 3 := by
  intro Qof
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K))
  have hfit_lin : 200 * (P.j₀ + P.κ₀ + P.hstar + P.j₁ + 10) ≤ m := by have := P.hfit; nlinarith
  have hB_lin : 50 * B ≤ m := (Nat.mul_le_mul_right B (show 50 ≤ 50 * k ^ 2 by nlinarith)).trans hB_le_m
  have hkh_lin : 200 * (2 * k * P.hstar) ≤ m := by
    calc 200 * (2 * k * P.hstar) = (200 * (2 * k)) * P.hstar := by ring
      _ ≤ (200 * (k ^ 2 + 1)) * (P.j₀ + P.κ₀ + P.hstar + P.j₁ + 10) := Nat.mul_le_mul (by nlinarith) (by omega)
      _ ≤ m := P.hfit
  have hQm_ri : ∀ ri, (Qof ri).Monic := fun ri => by dsimp only [Qof]; split_ifs <;> assumption
  have hQB_ri : ∀ ri, (Qof ri).natDegree = B := fun ri => by dsimp only [Qof]; split_ifs <;> assumption
  set mBox₀ := m₀ - P.K_top
  let f_row : K[X] → ℤ := fun z =>
    ∏ ri : Bool × Fin k, muK ((Qof ri * z + Eof ri) ^ 2 + Polynomial.X * (Qof ri * v₁ + Dof ri) ^ 2)
  have hsum_row : (∑ a₀ : α₀, (∏ ri : Bool × Fin k,
      (muK ((Qof ri * val₀ a₀ + Eof ri) ^ 2 + Polynomial.X * (Qof ri * v₁ + Dof ri) ^ 2) : ℤ) : ℝ)) =
      ((∑ a₀ : α₀, f_row (val₀ a₀) : ℤ) : ℝ) := by
    rw [Int.cast_sum]; exact Finset.sum_congr rfl (fun _ _ => by dsimp only [f_row]; rw [Int.cast_prod])
  rw [hsum_row, hpart₀ f_row]
  let _ : Fintype (Polynomial.degreeLT K P.K_top) := fintypeDegreeLTK K P.K_top
  refine avg_top_subBox_le (m_d := m₀) (K_top := P.K_top) (by have := P.hK_top; omega) _ (fun top => ?_)
  set z_base : K[X] := (if m₀ = m then Polynomial.X ^ m₀ else 0) + top.1 * Polynomial.X ^ mBox₀
  have hzbase_deg : z_base.natDegree ≤ m₀ := by
    dsimp only [z_base]; refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · split_ifs
      · rw [Polynomial.natDegree_X_pow]
      · rw [Polynomial.natDegree_zero]; exact Nat.zero_le _
    · by_cases ht0 : top.1 = 0
      · rw [ht0, zero_mul, Polynomial.natDegree_zero]; exact Nat.zero_le _
      · have htlt := natDegree_lt_of_mem_degreeLTK top.2 ht0
        rw [Polynomial.natDegree_mul ht0 (pow_ne_zero mBox₀ Polynomial.X_ne_zero), Polynomial.natDegree_X_pow]
        have := P.hK_top; dsimp only [mBox₀]; omega
  let Vof : Bool × Fin k → K[X] := fun ri => Qof ri * v₁ + Dof ri
  have hV_ne : ∀ ri, Vof ri ≠ 0 := fun ri h0 => hgood_s ri (Or.inl h0)
  have hV_deg_lo : ∀ ri, m + B - P.κ₀ ≤ (Vof ri).natDegree := fun ri => by
    by_contra hlt; push Not at hlt; exact hgood_s ri (Or.inr (Or.inl hlt))
  have hV_deg_hi : ∀ ri, (Vof ri).natDegree ≤ m + B := fun ri =>
    (Polynomial.natDegree_add_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans (by rw [hQB_ri ri]; omega)) (hD_deg ri))
  let Mof : Bool × Fin k → K[X] := fun ri => Polynomial.C (Vof ri).leadingCoeff⁻¹ * Vof ri
  let Λof : Bool × Fin k → K[X] := fun ri => Polynomial.C (Vof ri).leadingCoeff⁻¹ * Qof ri
  let caffOf : Bool × Fin k → K[X] × K[X] := fun ri =>
    splitPairK (Polynomial.C (Vof ri).leadingCoeff⁻¹ * (Qof ri * z_base + Eof ri))
  have hMm : ∀ ri, (Mof ri).Monic := fun ri => by
    dsimp only [Mof]; rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr (hV_ne ri))]
  have hMd : ∀ ri, (Mof ri).natDegree = (Vof ri).natDegree := fun ri =>
    Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hV_ne ri)))
  have hcrt_all : ∀ ri : Bool × Fin k, ∃ ε : ℤ, |ε| = 1 ∧
      ∀ x ∈ subBoxK ((mBox₀ + 1) / 2) (mBox₀ / 2) 0,
        muK ((Qof ri * (z_base + frobNormMapK x) + Eof ri) ^ 2 + Polynomial.X * (Vof ri) ^ 2) =
          ε * chiSingleHcanK (Mof ri) 0 (genLamAffineK (Λof ri) (caffOf ri) x) *
            ∏ p ∈ irredSuppK (sqfreePartK (Mof ri)), chiMultiPK_genLam (Λof ri) (caffOf ri) (Mof ri) {0} p x := fun ri => by
    have hQzE : (Qof ri * z_base + Eof ri).natDegree ≤ m + B + 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by rw [hQB_ri ri]; omega)) (hE_deg ri))
    have hVlo := hV_deg_lo ri; have hfit := P.hfit; have hKt := P.hK_top
    have hdeg_ok :
        ((Qof ri * z_base + Eof ri).natDegree ≤ (Vof ri).natDegree ∧ B + mBox₀ ≤ (Vof ri).natDegree + 1) ∨
        ((Vof ri).natDegree < (Qof ri * z_base + Eof ri).natDegree ∧
          (Qof ri * z_base + Eof ri).natDegree + B + mBox₀ ≤ 2 * (Vof ri).natDegree + 1) := by
      by_cases hle : (Qof ri * z_base + Eof ri).natDegree ≤ (Vof ri).natDegree
      · left; exact ⟨hle, by dsimp only [mBox₀]; omega⟩
      · right; exact ⟨by omega, by dsimp only [mBox₀]; omega⟩
    exact genLam_single_crt_split_K (α := (mBox₀ + 1) / 2) (β := mBox₀ / 2) (B := B) (m' := mBox₀)
      (by omega) (by omega) (by dsimp only [mBox₀]; omega) (hQm_ri ri) (hQB_ri ri) (hV_ne ri) (by omega) hdeg_ok
  choose εof hε_abs hε_eq using hcrt_all
  set εtot : ℤ := ∏ ri : Bool × Fin k, εof ri
  have hεtot : |εtot| = 1 := by dsimp only [εtot]; rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun ri _ => hε_abs ri)
  have hsum_fac : ((∑ x ∈ subBoxK ((mBox₀ + 1) / 2) (mBox₀ / 2) 0, f_row (z_base + frobNormMapK x) : ℤ) : ℝ) =
      (εtot : ℝ) * ∑ x ∈ subBoxK ((mBox₀ + 1) / 2) (mBox₀ / 2) 0,
        (∏ ri : Bool × Fin k,
          ((1 : ℤ) * chiSingleHcanK (Mof ri) 0 (genLamAffineK (Λof ri) (caffOf ri) x) *
            ∏ p ∈ irredSuppK (sqfreePartK (Mof ri)), chiMultiPK_genLam (Λof ri) (caffOf ri) (Mof ri) {0} p x) : ℝ) := by
    rw [Int.cast_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun x hx => ?_)
    have hpt_z : f_row (z_base + frobNormMapK x) = εtot * ∏ ri : Bool × Fin k,
        ((1 : ℤ) * chiSingleHcanK (Mof ri) 0 (genLamAffineK (Λof ri) (caffOf ri) x) *
          ∏ p ∈ irredSuppK (sqfreePartK (Mof ri)), chiMultiPK_genLam (Λof ri) (caffOf ri) (Mof ri) {0} p x) := by
      dsimp only [f_row, εtot]; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun ri _ => by rw [hε_eq ri x hx]; ring)
    exact_mod_cast hpt_z
  rw [hsum_fac, abs_mul, show |(εtot : ℝ)| = 1 by exact_mod_cast hεtot, one_mul]
  set R₁ := buildBadModK Q₁ Q₂ P.j₀ Mof
  have hR1m : R₁.Monic := buildBadModK_monic hQ1m hQ2m P.j₀ Mof
  have hM_dvd_V : ∀ ri, Mof ri ∣ Vof ri := fun ri => ⟨Polynomial.C (Vof ri).leadingCoeff, by
    dsimp only [Mof]; rw [mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr (hV_ne ri)), map_one, one_mul]⟩
  have hM_gcd_le : ∀ ri₁ ri₂ : Bool × Fin k, ri₁ ≠ ri₂ → (monicGcdK (Mof ri₁) (Mof ri₂)).natDegree ≤ P.D_gcd := fun ri₁ ri₂ hne => by
    have hdg := dvd_monicGcdK (Or.inl (hV_ne ri₁))
      (dvd_trans (monicGcdK_dvd_left (Or.inl (hMm ri₁).ne_zero)) (hM_dvd_V ri₁))
      (dvd_trans (monicGcdK_dvd_right (Or.inl (hMm ri₁).ne_zero)) (hM_dvd_V ri₂))
    exact (Polynomial.natDegree_le_of_dvd hdg (monicGcdK_monic _ _).ne_zero).trans (hgood_g ri₁ ri₂ hne)
  have hM_sqf_le : ∀ ri, (sqfullPartK (Mof ri)).natDegree ≤ P.hstar := fun ri => by
    rw [sqfullPartK_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hV_ne ri)))]
    by_contra hgt; push Not at hgt; exact hgood_s ri (Or.inr (Or.inr (Or.inl hgt)))
  have hM_sm_le : ∀ ri, (j0SmoothSqfK P.j₀ (Mof ri)).natDegree ≤ P.D₀ := fun ri => by
    rw [j0SmoothSqfK_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hV_ne ri)))]
    by_contra hgt; push Not at hgt; exact hgood_s ri (Or.inr (Or.inr (Or.inr (Or.inl hgt))))
  have hR1_deg : R₁.natDegree ≤ 1 + 2 * B + (2 * k) ^ 2 * P.D_gcd + (2 * k) * P.hstar + (2 * k) * P.D₀ :=
    buildBadModK_natDegree_le (M_cnt := 2 * k) (by simp) hQ1m hQ2m hQ1B hQ2B Mof hM_gcd_le hM_sqf_le hM_sm_le
  have hR1_small : 4 * R₁.natDegree ≤ mBox₀ := by
    have h2 := P.hD0_def; have h3 := P.hDgcd_def; have h4 := P.hK_top
    have hd0 : (2 * k) * P.D₀ ≤ m / 50 := by
      rw [h2]; have := Nat.mul_div_le m (100 * k); exact (Nat.le_div_iff_mul_le (by decide : 0 < 50)).mpr (by nlinarith)
    have hdg : (2 * k) ^ 2 * P.D_gcd ≤ m / 25 := by
      rw [h3]; have := Nat.mul_div_le m (100 * k ^ 2); exact (Nat.le_div_iff_mul_le (by decide : 0 < 25)).mpr (by nlinarith)
    dsimp only [mBox₀]; omega
  have hE1_le : vdcExpThreshold (4 * (2 * k)) 3 ≤ vdcExpThreshold (16 * k) 4 := by
    unfold vdcExpThreshold
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 * (4 * (2 * k)) + 1 ≤ 3 * (16 * k) + 1)
    omega
  have hqmb16' : (qK K : ℝ) ^ (-((mBox₀ / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(vdcExpThreshold (16 * k) 4 : ℤ)) := by
    refine le_trans ?_ P.hqmb16
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.div_le_div_right (by dsimp only [mBox₀]; omega)))
  have hsum_ge : (mBox₀ + 1) / 2 ≤ ∑ p ∈ (Finset.univ : Finset (Bool × Fin k)).biUnion
      (fun ri => (irredSuppK (sqfreePartK (Mof ri))).filter (fun p => ¬ (p ∣ R₁))), p.natDegree := by
    have h1 := large_primes_deg_ge_of_one hR1m Mof (false, ⟨0, hk⟩) (hMm _)
    have h2 := hMd (false, ⟨0, hk⟩); have h3 := hV_deg_lo (false, ⟨0, hk⟩)
    have h4 := hM_sqf_le (false, ⟨0, hk⟩); have h5 := P.hfit; have h6 := P.hK_top
    dsimp only [mBox₀] at hR1_small ⊢; omega
  have hpack1 : (4 * (2 * k) + 1) * (m - mBox₀ + P.j₀) ≤ m := by
    have hK := P.hK_top
    calc (4 * (2 * k) + 1) * (m - mBox₀ + P.j₀)
        ≤ (4 * (2 * k) + 1) * (2 * (P.j₀ + P.κ₀ + P.hstar + P.j₁ + 10)) :=
          Nat.mul_le_mul_left _ (by dsimp only [mBox₀]; omega)
      _ = (2 * (4 * (2 * k) + 1)) * (P.j₀ + P.κ₀ + P.hstar + P.j₁ + 10) := by ring
      _ ≤ (200 * (k ^ 2 + 1)) * (P.j₀ + P.κ₀ + P.hstar + P.j₁ + 10) :=
          Nat.mul_le_mul_right _ (by have : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k; omega)
      _ ≤ m := P.hfit
  have hvdc := subBox_genLam_prod_avg_le_pow (M_cnt := 2 * k) (A := 3)
    (E_A := vdcExpThreshold (16 * k) 4) (m := m) (mBox := mBox₀) (j₀ := P.j₀) (d_max := m + B)
    (by omega) (by simp) (by nlinarith) (by have := P.hK_top; dsimp only [mBox₀]; omega)
    P.hj0_1 (by have := P.hK_top; dsimp only [mBox₀]; omega)
    (by omega) hE1_le hpack1
    (by simpa [show 4 * (2 * k) = 8 * k by ring] using P.hW16_1)
    P.hqj0 hqmb16' hR1m (by omega) (by omega) Mof Λof caffOf (fun _ _ => 1) hMm
    (fun ri => by rw [hMd ri]; exact hV_deg_hi ri)
    (fun _ _ => by norm_num) (fun _ _ _ _ => rfl)
    (fun ri => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ ri)) _) _)
    (fun ri₁ ri₂ hne => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun p : (Bool × Fin k) × (Bool × Fin k) => monicGcdK (Mof p.1) (Mof p.2))
        (a := (ri₁, ri₂)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)) _) _) _)
    (fun ri p _ hpnr hplam => by
      have hu : IsUnit (Polynomial.C (Vof ri).leadingCoeff⁻¹) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hV_ne ri))))
      have hQR : Qof ri ∣ R₁ := by
        cases h1 : ri.1
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (by dsimp only [Qof]; rw [h1]; exact dvd_rfl) _) _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (by dsimp only [Qof]; rw [h1]; exact dvd_rfl) _) _) _) _
      exact hpnr (dvd_trans ((hu.dvd_mul_left).mp hplam) hQR))
    (fun ri p hp hple => dvd_mul_of_dvd_right
      (dvd_trans (Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hp, hple⟩))
        (Finset.dvd_prod_of_mem (j0SmoothSqfK P.j₀ ∘ Mof) (Finset.mem_univ ri))) _)
    hsum_ge
    (fun ri p hp _ htop => by
      have hpV : p ∈ irredSuppK (Vof ri) := by
        have := (mem_irredSuppK_sqfreePartK.mp hp).1
        rwa [irredSuppK_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hV_ne ri)))] at this
      exact hgood_s ri (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hpV, htop⟩))))))
    (fun ri p hp _ hmid => by
      have hpV : p ∈ irredSuppK (Vof ri) := by
        have := (mem_irredSuppK_sqfreePartK.mp hp).1
        rwa [irredSuppK_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hV_ne ri)))] at this
      exact hgood_s ri (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hpV, hmid⟩))))))
  simpa [show 4 * (2 * k) = 8 * k by ring, show 2 * (2 * k) = 4 * k by ring] using hvdc

set_option maxHeartbeats 1600000 in
/-- **Step 2 `T`-Dual Cross-Good Column-Pair General-Λ VdC Bound**: for any cross-good pair `(v₀, v₀')`
of degree `≤ m₀`, the column inner product over `a₁ : α₁` has average `≤ vdcPowConst (16 * k) 1 (8 * k) / m^4`. -/
theorem good_col_step2_pair_le {k m B m₁ m₀ : ℕ} (hk : 1 ≤ k) (hm10k : 10000 * k ^ 2 ≤ m)
    (hB2 : 2 ≤ B) (hB_le_m : 50 * k ^ 2 * B ≤ m) (hm₁ : m₁ = m) (hm₀ : m₀ = m ∨ m₀ = m + 1)
    (P : SemiprimeParamsK K k m) {Q₁ Q₂ : K[X]} (hQ1m : Q₁.Monic) (hQ2m : Q₂.Monic)
    (hQ1B : Q₁.natDegree = B) (hQ2B : Q₂.natDegree = B)
    (Eof Dof : Bool × Fin k → K[X]) (hE_deg : ∀ ri, (Eof ri).natDegree ≤ m + B + 1)
    (hD_deg : ∀ ri, (Dof ri).natDegree ≤ m + B)
    {α₁ : Type*} [Fintype α₁] (val₁ : α₁ → K[X])
    (hpart₁ : ∀ f : K[X] → ℤ,
      letI : Fintype (Polynomial.degreeLT K P.K_top) := fintypeDegreeLTK K P.K_top
      (∑ a₁ : α₁, f (val₁ a₁)) =
        ∑ top : Polynomial.degreeLT K P.K_top,
          ∑ x ∈ subBoxK ((m₁ - P.K_top + 1) / 2) ((m₁ - P.K_top) / 2) 0,
            f ((if m₀ = m then 0 else Polynomial.X ^ m₁) + top.1 * Polynomial.X ^ (m₁ - P.K_top) + frobNormMapK x))
    (v₀ v₀' : K[X]) (hv₀_deg : v₀.natDegree ≤ m₀) (hv₀'_deg : v₀'.natDegree ≤ m₀)
    (hg0 : ∀ ri : Bool × Fin k, ¬ isBadSingleCondK (m + B - P.κ₀) (m + B + 1) P.j₀ P.hstar P.D₀
      (m₁ - P.K_top - P.j₀) (m + B + 1) ((m₁ - P.K_top - P.j₀) / 2) ((m₁ - P.K_top + 1) / 2)
      ((if ri.1 then Q₂ else Q₁) * v₀ + Eof ri))
    (hg0' : ∀ ri : Bool × Fin k, ¬ isBadSingleCondK (m + B - P.κ₀) (m + B + 1) P.j₀ P.hstar P.D₀
      (m₁ - P.K_top - P.j₀) (m + B + 1) ((m₁ - P.K_top - P.j₀) / 2) ((m₁ - P.K_top + 1) / 2)
      ((if ri.1 then Q₂ else Q₁) * v₀' + Eof ri))
    (hgcd0 : ∀ ri₁ ri₂ : Bool × Fin k, ri₁ ≠ ri₂ →
      (monicGcdK ((if ri₁.1 then Q₂ else Q₁) * v₀ + Eof ri₁)
        ((if ri₂.1 then Q₂ else Q₁) * v₀ + Eof ri₂)).natDegree ≤ P.D_gcd)
    (hgcd0' : ∀ ri₁ ri₂ : Bool × Fin k, ri₁ ≠ ri₂ →
      (monicGcdK ((if ri₁.1 then Q₂ else Q₁) * v₀' + Eof ri₁)
        ((if ri₂.1 then Q₂ else Q₁) * v₀' + Eof ri₂)).natDegree ≤ P.D_gcd)
    (hgp : ∀ ri₁ ri₂ : Bool × Fin k,
      (monicGcdK ((if ri₁.1 then Q₂ else Q₁) * v₀ + Eof ri₁)
        ((if ri₂.1 then Q₂ else Q₁) * v₀' + Eof ri₂)).natDegree ≤ P.D_gcd) :
    let Qof : Bool × Fin k → K[X] := fun ri => if ri.1 then Q₂ else Q₁
    |∑ a₁ : α₁,
        ((∏ ri : Bool × Fin k, muK ((Qof ri * v₀ + Eof ri) ^ 2 + Polynomial.X * (Qof ri * val₁ a₁ + Dof ri) ^ 2) : ℤ) : ℝ) *
        ((∏ ri : Bool × Fin k, muK ((Qof ri * v₀' + Eof ri) ^ 2 + Polynomial.X * (Qof ri * val₁ a₁ + Dof ri) ^ 2) : ℤ) : ℝ)| /
      (qK K : ℝ) ^ m₁ ≤
      vdcPowConst (16 * k) 1 (8 * k) / (m : ℝ) ^ 4 := by
  intro Qof
  have hfit_lin : 200 * (P.j₀ + P.κ₀ + P.hstar + P.j₁ + 10) ≤ m := by have := P.hfit; nlinarith
  have hB_lin : 50 * B ≤ m := (Nat.mul_le_mul_right B (show 50 ≤ 50 * k ^ 2 by nlinarith)).trans hB_le_m
  have hkh_lin : 100 * (4 * k * P.hstar) ≤ m := by
    calc 100 * (4 * k * P.hstar) = (200 * (2 * k)) * P.hstar := by ring
      _ ≤ (200 * (k ^ 2 + 1)) * (P.j₀ + P.κ₀ + P.hstar + P.j₁ + 10) := Nat.mul_le_mul (by nlinarith) (by omega)
      _ ≤ m := P.hfit
  have hk4_lin : 50 * (4 * k) ≤ m := by nlinarith
  have hQm_ri : ∀ ri, (Qof ri).Monic := fun ri => by dsimp only [Qof]; split_ifs <;> assumption
  have hQB_ri : ∀ ri, (Qof ri).natDegree = B := fun ri => by dsimp only [Qof]; split_ifs <;> assumption
  set mBox₁ := m₁ - P.K_top
  let f_col : K[X] → ℤ := fun z =>
    ∏ sri : Bool × Bool × Fin k,
      muK ((Qof sri.2 * (if sri.1 then v₀' else v₀) + Eof sri.2) ^ 2 + Polynomial.X * (Qof sri.2 * z + Dof sri.2) ^ 2)
  have hsum_col : (∑ a₁ : α₁,
      ((∏ ri : Bool × Fin k, muK ((Qof ri * v₀ + Eof ri) ^ 2 + Polynomial.X * (Qof ri * val₁ a₁ + Dof ri) ^ 2) : ℤ) : ℝ) *
      ((∏ ri : Bool × Fin k, muK ((Qof ri * v₀' + Eof ri) ^ 2 + Polynomial.X * (Qof ri * val₁ a₁ + Dof ri) ^ 2) : ℤ) : ℝ)) =
      ((∑ a₁ : α₁, f_col (val₁ a₁) : ℤ) : ℝ) := by
    rw [Int.cast_sum]; refine Finset.sum_congr rfl (fun a₁ _ => ?_)
    have heq : (∏ ri : Bool × Fin k, muK ((Qof ri * v₀ + Eof ri) ^ 2 + Polynomial.X * (Qof ri * val₁ a₁ + Dof ri) ^ 2)) *
        (∏ ri : Bool × Fin k, muK ((Qof ri * v₀' + Eof ri) ^ 2 + Polynomial.X * (Qof ri * val₁ a₁ + Dof ri) ^ 2)) =
        f_col (val₁ a₁) := by
      simp only [f_col, Fintype.prod_prod_type, Fintype.prod_bool, ↓reduceIte, Bool.false_eq_true]; ring
    exact_mod_cast heq
  rw [hsum_col, hpart₁ f_col]
  let _ : Fintype (Polynomial.degreeLT K P.K_top) := fintypeDegreeLTK K P.K_top
  refine avg_top_subBox_le (m_d := m₁) (K_top := P.K_top) (by have := P.hK_top; omega) _ (fun top => ?_)
  set z_base : K[X] := (if m₀ = m then 0 else Polynomial.X ^ m₁) + top.1 * Polynomial.X ^ mBox₁
  have hzbase_deg : z_base.natDegree ≤ m₁ := by
    dsimp only [z_base]; refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · split_ifs
      · rw [Polynomial.natDegree_zero]; exact Nat.zero_le _
      · rw [Polynomial.natDegree_X_pow]
    · by_cases ht0 : top.1 = 0
      · rw [ht0, zero_mul, Polynomial.natDegree_zero]; exact Nat.zero_le _
      · have htlt := natDegree_lt_of_mem_degreeLTK top.2 ht0
        rw [Polynomial.natDegree_mul ht0 (pow_ne_zero mBox₁ Polynomial.X_ne_zero), Polynomial.natDegree_X_pow]
        have := P.hK_top; dsimp only [mBox₁]; omega
  let Uof : Bool × Bool × Fin k → K[X] := fun sri => Qof sri.2 * (if sri.1 then v₀' else v₀) + Eof sri.2
  have hU_good : ∀ sri, ¬ isBadSingleCondK (m + B - P.κ₀) (m + B + 1) P.j₀ P.hstar P.D₀
      (mBox₁ - P.j₀) (m + B + 1) ((mBox₁ - P.j₀) / 2) ((mBox₁ + 1) / 2) (Uof sri) := fun sri => by
    rcases sri with ⟨b, ri⟩; cases b
    · simpa [Uof, Qof, mBox₁] using hg0 ri
    · simpa [Uof, Qof, mBox₁] using hg0' ri
  have hU_ne : ∀ sri, Uof sri ≠ 0 := fun sri h0 => hU_good sri (Or.inl h0)
  have hU_lo : ∀ sri, m + B - P.κ₀ ≤ (Uof sri).natDegree := fun sri => by
    by_contra hlt; push Not at hlt; exact hU_good sri (Or.inr (Or.inl hlt))
  have hU_hi : ∀ sri, (Uof sri).natDegree ≤ m + B + 1 := fun sri =>
    (Polynomial.natDegree_add_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans (by
        rw [hQB_ri sri.2]; rcases sri with ⟨b, ri⟩
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)) (hE_deg sri.2))
  let Mof : Bool × Bool × Fin k → K[X] := fun sri => tdualModK (Uof sri).leadingCoeff (Uof sri)
  let Λof : Bool × Bool × Fin k → K[X] := fun sri =>
    if Polynomial.X ∣ Uof sri then Polynomial.C (Uof sri).leadingCoeff⁻¹ * Qof sri.2
    else Polynomial.C (Uof sri).leadingCoeff⁻¹ * Polynomial.X * Qof sri.2
  let caffOf : Bool × Bool × Fin k → K[X] × K[X] := fun sri =>
    if Polynomial.X ∣ Uof sri then splitPairK (Polynomial.C (Uof sri).leadingCoeff⁻¹ * (Qof sri.2 * z_base + Dof sri.2))
    else splitPairK (Polynomial.C (Uof sri).leadingCoeff⁻¹ * Polynomial.X * (Qof sri.2 * z_base + Dof sri.2))
  let indOf : Bool × Bool × Fin k → (K[X] × K[X]) → ℤ := fun sri x =>
    if Polynomial.X ∣ Uof sri ∧ Polynomial.X ∣ Qof sri.2 * (z_base + frobNormMapK x) + Dof sri.2 then 0 else 1
  have hMm : ∀ sri, (Mof sri).Monic := fun sri => tdualModK_monic (Polynomial.leadingCoeff_ne_zero.mpr (hU_ne sri)) rfl
  have hMd : ∀ sri, (Mof sri).natDegree = if Polynomial.X ∣ Uof sri then (Uof sri).natDegree - 1 else (Uof sri).natDegree :=
    fun sri => tdualModK_natDegree (Polynomial.leadingCoeff_ne_zero.mpr (hU_ne sri)) rfl
  have hcrt_all : ∀ sri : Bool × Bool × Fin k, ∃ ε : ℤ, |ε| = 1 ∧
      ∀ x ∈ subBoxK ((mBox₁ + 1) / 2) (mBox₁ / 2) 0,
        muK ((Uof sri) ^ 2 + Polynomial.X * (Qof sri.2 * (z_base + frobNormMapK x) + Dof sri.2) ^ 2) =
          ε * indOf sri x * chiSingleHcanK (Mof sri) 0 (genLamAffineK (Λof sri) (caffOf sri) x) *
            ∏ p ∈ irredSuppK (sqfreePartK (Mof sri)), chiMultiPK_genLam (Λof sri) (caffOf sri) (Mof sri) {0} p x := fun sri => by
    have hQzD : (Qof sri.2 * z_base + Dof sri.2).natDegree ≤ m + B :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by rw [hQB_ri sri.2]; omega)) (hD_deg sri.2))
    have hUlo := hU_lo sri; have hfit := P.hfit; have hKt := P.hK_top
    have hdeg_ok :
        ((Qof sri.2 * z_base + Dof sri.2).natDegree + 1 ≤ (Uof sri).natDegree - 1 ∧ B + mBox₁ + 1 ≤ (Uof sri).natDegree) ∨
        ((Uof sri).natDegree < (Qof sri.2 * z_base + Dof sri.2).natDegree + 1 ∧
          (Qof sri.2 * z_base + Dof sri.2).natDegree + 1 + B + mBox₁ + 1 ≤ 2 * ((Uof sri).natDegree - 1) + 1) ∨
        ((Qof sri.2 * z_base + Dof sri.2).natDegree + 1 = (Uof sri).natDegree ∧
          (Uof sri).natDegree + B + mBox₁ + 1 ≤ 2 * ((Uof sri).natDegree - 1) + 1) := by
      by_cases h1 : (Qof sri.2 * z_base + Dof sri.2).natDegree + 1 ≤ (Uof sri).natDegree - 1
      · left; exact ⟨h1, by dsimp only [mBox₁]; omega⟩
      · by_cases h2 : (Uof sri).natDegree < (Qof sri.2 * z_base + Dof sri.2).natDegree + 1
        · right; left; exact ⟨h2, by dsimp only [mBox₁]; omega⟩
        · right; right; exact ⟨by omega, by dsimp only [mBox₁]; omega⟩
    exact genLam_tdual_single_crt_split_K (α := (mBox₁ + 1) / 2) (β := mBox₁ / 2) (B := B) (m' := mBox₁)
      (by omega) (by omega) (by dsimp only [mBox₁]; omega) (hQm_ri sri.2) (hQB_ri sri.2) (hU_ne sri) (by omega) hdeg_ok
  choose εof hε_abs hε_eq using hcrt_all
  set εtot : ℤ := ∏ sri : Bool × Bool × Fin k, εof sri
  have hεtot : |εtot| = 1 := by dsimp only [εtot]; rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun sri _ => hε_abs sri)
  have hsum_fac : ((∑ x ∈ subBoxK ((mBox₁ + 1) / 2) (mBox₁ / 2) 0, f_col (z_base + frobNormMapK x) : ℤ) : ℝ) =
      (εtot : ℝ) * ∑ x ∈ subBoxK ((mBox₁ + 1) / 2) (mBox₁ / 2) 0,
        (∏ sri : Bool × Bool × Fin k,
          (indOf sri x * chiSingleHcanK (Mof sri) 0 (genLamAffineK (Λof sri) (caffOf sri) x) *
            ∏ p ∈ irredSuppK (sqfreePartK (Mof sri)), chiMultiPK_genLam (Λof sri) (caffOf sri) (Mof sri) {0} p x) : ℝ) := by
    rw [Int.cast_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun x hx => ?_)
    have hpt_z : f_col (z_base + frobNormMapK x) = εtot * ∏ sri : Bool × Bool × Fin k,
        (indOf sri x * chiSingleHcanK (Mof sri) 0 (genLamAffineK (Λof sri) (caffOf sri) x) *
          ∏ p ∈ irredSuppK (sqfreePartK (Mof sri)), chiMultiPK_genLam (Λof sri) (caffOf sri) (Mof sri) {0} p x) := by
      dsimp only [f_col, εtot]; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun sri _ => by rw [hε_eq sri x hx]; ring)
    exact_mod_cast hpt_z
  rw [hsum_fac, abs_mul, show |(εtot : ℝ)| = 1 by exact_mod_cast hεtot, one_mul]
  set R₂ := buildBadModK Q₁ Q₂ P.j₀ Mof
  have hR2m : R₂.Monic := buildBadModK_monic hQ1m hQ2m P.j₀ Mof
  have hXR2 : Polynomial.X ∣ R₂ := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd_rfl _) _) _) _) _
  have hM_dvd_U : ∀ sri, Mof sri ∣ Uof sri := fun sri => by
    have h1 := C_inv_mul_eq_tdualModK (Uof sri).leadingCoeff (G := Uof sri)
    have hc := Polynomial.leadingCoeff_ne_zero.mpr (hU_ne sri)
    exact ⟨Polynomial.C (Uof sri).leadingCoeff * (if Polynomial.X ∣ Uof sri then Polynomial.X else 1), by
      calc Uof sri = Polynomial.C (Uof sri).leadingCoeff * (Polynomial.C (Uof sri).leadingCoeff⁻¹ * Uof sri) := by
            rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
        _ = _ := by rw [h1]; ring⟩
  have hM_gcd_le : ∀ s₁ s₂ : Bool × Bool × Fin k, s₁ ≠ s₂ → (monicGcdK (Mof s₁) (Mof s₂)).natDegree ≤ P.D_gcd := fun s₁ s₂ hne => by
    have hle := Polynomial.natDegree_le_of_dvd (dvd_monicGcdK (Or.inl (hU_ne s₁))
      (dvd_trans (monicGcdK_dvd_left (Or.inl (hMm s₁).ne_zero)) (hM_dvd_U s₁))
      (dvd_trans (monicGcdK_dvd_right (Or.inl (hMm s₁).ne_zero)) (hM_dvd_U s₂))) (monicGcdK_monic _ _).ne_zero
    refine hle.trans ?_; rcases s₁ with ⟨b₁, ri₁⟩; rcases s₂ with ⟨b₂, ri₂⟩
    cases b₁ <;> cases b₂
    · exact hgcd0 ri₁ ri₂ (fun heq => hne (by rw [heq]))
    · exact hgp ri₁ ri₂
    · exact (Polynomial.natDegree_le_of_dvd (dvd_monicGcdK (Or.inl (hU_ne _))
        (monicGcdK_dvd_right (Or.inl (hU_ne _))) (monicGcdK_dvd_left (Or.inl (hU_ne _)))) (monicGcdK_monic _ _).ne_zero).trans (hgp ri₂ ri₁)
    · exact hgcd0' ri₁ ri₂ (fun heq => hne (by rw [heq]))
  have hM_sqf_le : ∀ sri, (sqfullPartK (Mof sri)).natDegree ≤ P.hstar := fun sri => by
    have hc := Polynomial.leadingCoeff_ne_zero.mpr (hU_ne sri)
    have hle := Polynomial.natDegree_le_of_dvd (sqfullPartK_tdualModK_dvd hc (hU_ne sri)) (sqfullPartK_monic _).ne_zero
    rw [sqfullPartK_C_mul (inv_ne_zero hc)] at hle
    have hng : (sqfullPartK (Uof sri)).natDegree ≤ P.hstar := by
      by_contra hgt; push Not at hgt; exact hU_good sri (Or.inr (Or.inr (Or.inl hgt)))
    exact hle.trans hng
  have hM_sm_le : ∀ sri, (j0SmoothSqfK P.j₀ (Mof sri)).natDegree ≤ P.D₀ + 1 := fun sri => by
    have hc := Polynomial.leadingCoeff_ne_zero.mpr (hU_ne sri)
    have hle_j : (j0SmoothSqfK P.j₀ (Mof sri)).natDegree ≤ (j0SmoothSqfK P.j₀ (Uof sri)).natDegree + 1 := by
      unfold j0SmoothSqfK
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1),
        Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)]
      set S1 := (irredSuppK (sqfreePartK (Mof sri))).filter (fun p => p.natDegree ≤ P.j₀)
      set S2 := (irredSuppK (sqfreePartK (Uof sri))).filter (fun p => p.natDegree ≤ P.j₀)
      have hsub : S1.erase Polynomial.X ⊆ S2 := fun p hp => by
        obtain ⟨hpneX, hpf⟩ := Finset.mem_erase.mp hp; obtain ⟨hpm, hple⟩ := Finset.mem_filter.mp hpf
        have h1 := (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X hc (hU_ne sri) hpneX).mp hpm
        rw [sqfreePartK_C_mul (inv_ne_zero hc)] at h1; exact Finset.mem_filter.mpr ⟨h1, hple⟩
      by_cases hX : Polynomial.X ∈ S1
      · rw [← Finset.add_sum_erase S1 Polynomial.natDegree hX, Polynomial.natDegree_X]
        have := Finset.sum_le_sum_of_subset (f := Polynomial.natDegree) hsub; omega
      · rw [← Finset.erase_eq_of_notMem hX]; have := Finset.sum_le_sum_of_subset (f := Polynomial.natDegree) hsub; omega
    have hng : (j0SmoothSqfK P.j₀ (Uof sri)).natDegree ≤ P.D₀ := by
      by_contra hgt; push Not at hgt; exact hU_good sri (Or.inr (Or.inr (Or.inr (Or.inl hgt))))
    omega
  have hR2_deg : R₂.natDegree ≤ 1 + 2 * B + (4 * k) ^ 2 * P.D_gcd + (4 * k) * P.hstar + (4 * k) * (P.D₀ + 1) :=
    buildBadModK_natDegree_le (M_cnt := 4 * k) (by simp; ring) hQ1m hQ2m hQ1B hQ2B Mof hM_gcd_le hM_sqf_le hM_sm_le
  have hR2_small : 3 * R₂.natDegree ≤ mBox₁ := by
    have h2 := P.hD0_def; have h3 := P.hDgcd_def; have h4 := P.hK_top
    have hd0 : (4 * k) * P.D₀ ≤ m / 25 := by
      rw [h2]; have := Nat.mul_div_le m (100 * k); exact (Nat.le_div_iff_mul_le (by decide : 0 < 25)).mpr (by nlinarith)
    have hdg : (4 * k) ^ 2 * P.D_gcd ≤ 4 * m / 25 := by
      rw [h3]; have := Nat.mul_div_le m (100 * k ^ 2); exact (Nat.le_div_iff_mul_le (by decide : 0 < 25)).mpr (by nlinarith)
    have hmul_D0 : (4 * k) * (P.D₀ + 1) = (4 * k) * P.D₀ + 4 * k := by ring
    dsimp only [mBox₁]; omega
  have hsum_ge2 : (mBox₁ + 1) / 2 ≤ ∑ p ∈ (Finset.univ : Finset (Bool × Bool × Fin k)).biUnion
      (fun sri => (irredSuppK (sqfreePartK (Mof sri))).filter (fun p => ¬ (p ∣ R₂))), p.natDegree := by
    have h1 := large_primes_deg_ge_of_one hR2m Mof (false, false, ⟨0, hk⟩) (hMm _)
    have h2 := hMd (false, false, ⟨0, hk⟩); have h3 := hU_lo (false, false, ⟨0, hk⟩)
    have h4 := hM_sqf_le (false, false, ⟨0, hk⟩); have h5 := P.hfit; have h6 := P.hK_top
    dsimp only [mBox₁] at hR2_small ⊢; split_ifs at h2 <;> omega
  have hind_inv2 : ∀ sri x t₁ t₂, indOf sri (x.1 + R₂ * t₁, x.2 + R₂ * t₂) = indOf sri x := fun sri x t₁ t₂ => by
    dsimp only [indOf]
    have hfn_diff : Polynomial.X ∣ frobNormMapK (x.1 + R₂ * t₁, x.2 + R₂ * t₂) - frobNormMapK x := by
      unfold frobNormMapK; dsimp only; rw [CharTwo.add_sq, CharTwo.add_sq, mul_pow, mul_pow]
      rw [show (x.1 ^ 2 + R₂ ^ 2 * t₁ ^ 2 + Polynomial.X * (x.2 ^ 2 + R₂ ^ 2 * t₂ ^ 2)) -
        (x.1 ^ 2 + Polynomial.X * x.2 ^ 2) = R₂ ^ 2 * (t₁ ^ 2 + Polynomial.X * t₂ ^ 2) by ring]
      exact dvd_mul_of_dvd_left (dvd_trans hXR2 ⟨R₂, sq R₂⟩) _
    have hiff : (Polynomial.X ∣ Qof sri.2 * (z_base + frobNormMapK (x.1 + R₂ * t₁, x.2 + R₂ * t₂)) + Dof sri.2) ↔
        (Polynomial.X ∣ Qof sri.2 * (z_base + frobNormMapK x) + Dof sri.2) := by
      have hdiff : Polynomial.X ∣ (Qof sri.2 * (z_base + frobNormMapK (x.1 + R₂ * t₁, x.2 + R₂ * t₂)) + Dof sri.2) -
          (Qof sri.2 * (z_base + frobNormMapK x) + Dof sri.2) := by
        rw [show (Qof sri.2 * (z_base + frobNormMapK (x.1 + R₂ * t₁, x.2 + R₂ * t₂)) + Dof sri.2) -
          (Qof sri.2 * (z_base + frobNormMapK x) + Dof sri.2) =
          Qof sri.2 * (frobNormMapK (x.1 + R₂ * t₁, x.2 + R₂ * t₂) - frobNormMapK x) by ring]
        exact dvd_mul_of_dvd_right hfn_diff _
      exact ⟨fun h => by have := dvd_sub h hdiff; rwa [sub_sub_cancel] at this,
        fun h => by have := dvd_add hdiff h; rwa [sub_add_cancel] at this⟩
    simp_rw [hiff]
  have hpack2 : (4 * (4 * k) + 1) * (m - mBox₁ + P.j₀) ≤ m := by
    have hK := P.hK_top
    calc (4 * (4 * k) + 1) * (m - mBox₁ + P.j₀)
        ≤ (4 * (4 * k) + 1) * (2 * (P.j₀ + P.κ₀ + P.hstar + P.j₁ + 10)) :=
          Nat.mul_le_mul_left _ (by dsimp only [mBox₁]; omega)
      _ = (2 * (4 * (4 * k) + 1)) * (P.j₀ + P.κ₀ + P.hstar + P.j₁ + 10) := by ring
      _ ≤ (200 * (k ^ 2 + 1)) * (P.j₀ + P.κ₀ + P.hstar + P.j₁ + 10) :=
          Nat.mul_le_mul_right _ (by have : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k; omega)
      _ ≤ m := P.hfit
  have hvdc := subBox_genLam_prod_avg_le_pow (M_cnt := 4 * k) (A := 4)
    (E_A := vdcExpThreshold (16 * k) 4) (m := m) (mBox := mBox₁) (j₀ := P.j₀) (d_max := m + B + 1)
    (by omega) (by simp; ring) (by nlinarith)
    (by have := P.hK_top; dsimp only [mBox₁]; omega)
    P.hj0_1 (by have := P.hK_top; dsimp only [mBox₁]; omega)
    (by omega) (by simp [show 4 * (4 * k) = 16 * k by ring])
    hpack2
    (by simpa [show 4 * (4 * k) = 16 * k by ring] using P.hW16_2)
    P.hqj0 (by simpa [mBox₁, hm₁] using P.hqmb16) hR2m (by omega) (by omega) Mof Λof caffOf indOf hMm
    (fun sri => by rw [hMd sri]; have := hU_hi sri; split_ifs <;> omega)
    (fun sri x => by dsimp only [indOf]; split_ifs <;> norm_num) hind_inv2
    (fun sri => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ sri)) _) _)
    (fun s₁ s₂ hne => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun p : (Bool × Bool × Fin k) × (Bool × Bool × Fin k) => monicGcdK (Mof p.1) (Mof p.2))
        (a := (s₁, s₂)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)) _) _) _)
    (fun sri p hp hpnr hplam => by
      have hPpr := prime_of_mem_irredSuppK hp
      have hu : IsUnit (Polynomial.C (Uof sri).leadingCoeff⁻¹) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hU_ne sri))))
      have hQR : Qof sri.2 ∣ R₂ := by
        cases h1 : sri.2.1
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (by dsimp only [Qof]; rw [h1]; exact dvd_rfl) _) _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (by dsimp only [Qof]; rw [h1]; exact dvd_rfl) _) _) _) _
      dsimp only [Λof] at hplam; split_ifs at hplam
      · exact hpnr (dvd_trans ((hu.dvd_mul_left).mp hplam) hQR)
      · rw [mul_assoc] at hplam
        rcases hPpr.dvd_or_dvd ((hu.dvd_mul_left).mp hplam) with hpX | hpQ
        · exact hpnr (dvd_trans hpX hXR2)
        · exact hpnr (dvd_trans hpQ hQR))
    (fun sri p hp hple => dvd_mul_of_dvd_right
      (dvd_trans (Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hp, hple⟩))
        (Finset.dvd_prod_of_mem (j0SmoothSqfK P.j₀ ∘ Mof) (Finset.mem_univ sri))) _)
    hsum_ge2
    (fun sri p hp hpnr htop => by
      have hpneX : p ≠ Polynomial.X := fun h => hpnr (h ▸ hXR2)
      have hc := Polynomial.leadingCoeff_ne_zero.mpr (hU_ne sri)
      have h1 := (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X hc (hU_ne sri) hpneX).mp hp
      rw [sqfreePartK_C_mul (inv_ne_zero hc)] at h1
      exact hU_good sri (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, (mem_irredSuppK_sqfreePartK.mp h1).1, htop⟩))))))
    (fun sri p hp hpnr hmid => by
      have hpneX : p ≠ Polynomial.X := fun h => hpnr (h ▸ hXR2)
      have hc := Polynomial.leadingCoeff_ne_zero.mpr (hU_ne sri)
      have h1 := (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X hc (hU_ne sri) hpneX).mp hp
      rw [sqfreePartK_C_mul (inv_ne_zero hc)] at h1
      exact hU_good sri (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, (mem_irredSuppK_sqfreePartK.mp h1).1, hmid⟩))))))
  simpa [show 4 * (4 * k) = 16 * k by ring, show 2 * (4 * k) = 8 * k by ring] using hvdc

set_option maxHeartbeats 1600000 in
/-- **Single-Conductor AP Bad-Set Density Bound** on `Polynomial.degreeLT K m_d` (`m_d ∈ {m, m+1}`):
combines degree-drop (`Part33b`), squarefull tail, `j₀`-smooth Rankin tail, top band (via 1D Selberg),
and mid band (`Part33a`) into `O((B + log m) / m)`. -/
theorem density_isBadSingleCondK_degLT_le {k m B m_d d_max mBox_d : ℕ}
    (hk : 1 ≤ k) (hm10k : 10000 * k ^ 2 ≤ m) (hB2 : 2 ≤ B) (hB_le_m : 50 * k ^ 2 * B ≤ m)
    (P : SemiprimeParamsK K k m)
    (hm_d : m_d = m ∨ m_d = m + 1) (hd_max : d_max = m + B ∨ d_max = m + B + 1)
    (hmB : mBox_d = m - P.K_top ∨ mBox_d = m + 1 - P.K_top)
    {Q C : K[X]} (hQm : Q.Monic) (hQirr : Irreducible Q) (hQB : Q.natDegree = B) (hnd : ¬ (Q ∣ C))
    (hdeg_le : ∀ t : Polynomial.degreeLT K m_d, Q * t.1 + C ≠ 0 → (Q * t.1 + C).natDegree ≤ d_max) :
    letI : Fintype (Polynomial.degreeLT K m_d) := fintypeDegreeLTK K m_d
    let Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
    let B_log : ℝ := ((vdcExpThreshold (16 * k) 4 : ℝ) + 20) / Real.log (qK K : ℝ) +
      (16 * (3 * (16 * k) + 2 + 1) + 20 : ℝ) + 2 * (5 / Real.log (qK K : ℝ) + 2) + 20
    (((Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter
      (fun t => isBadSingleCondK (m + B - P.κ₀) d_max P.j₀ P.hstar P.D₀
        (mBox_d - P.j₀) d_max ((mBox_d - P.j₀) / 2) ((mBox_d + 1) / 2) (Q * t.1 + C))).card : ℝ) /
      (qK K : ℝ) ^ m_d ≤
      (4 + 2 * Csqf + 6 * B_log + 512) * ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
  let _ : Fintype (Polynomial.degreeLT K m_d) := fintypeDegreeLTK K m_d
  intro Csqf B_log
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by linarith
  have hlogq : 0 < Real.log (qK K : ℝ) := Real.log_pos (by linarith)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by nlinarith : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ m)
  have hlogm1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
    have h3 : Real.exp 1 ≤ (m : ℝ) := by
      have := Real.exp_one_lt_d9; have : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by nlinarith : 10000 ≤ m)
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  set F0 := (Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter
    (fun t => Q * t.1 + C = 0 ∨ (Q * t.1 + C).natDegree < m_d + B - P.κ₀)
  set F1 := (Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter
    (fun t => Q * t.1 + C ≠ 0 ∧ (Q * t.1 + C).natDegree ≤ d_max ∧ P.hstar < (sqfullPartK (Q * t.1 + C)).natDegree)
  set F2 := (Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter
    (fun t => Q * t.1 + C ≠ 0 ∧ P.D₀ < (j0SmoothSqfK P.j₀ (Q * t.1 + C)).natDegree)
  set F3 := (Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter
    (fun t => Q * t.1 + C ≠ 0 ∧ (Q * t.1 + C).natDegree ≤ d_max ∧
      ∃ p ∈ irredSuppK (Q * t.1 + C), mBox_d - P.j₀ ≤ p.natDegree ∧ p.natDegree ≤ d_max)
  set F4 := (Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter
    (fun t => ∃ p ∈ irredSuppK (Q * t.1 + C), (mBox_d - P.j₀) / 2 ≤ p.natDegree ∧ p.natDegree ≤ (mBox_d + 1) / 2)
  set Fbad := (Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter
    (fun t => isBadSingleCondK (m + B - P.κ₀) d_max P.j₀ P.hstar P.D₀
      (mBox_d - P.j₀) d_max ((mBox_d - P.j₀) / 2) ((mBox_d + 1) / 2) (Q * t.1 + C))
  have hcov : Fbad ⊆ F0 ∪ F1 ∪ F2 ∪ F3 ∪ F4 := by
    intro t ht; have hb := (Finset.mem_filter.mp ht).2; unfold isBadSingleCondK at hb
    by_cases h0 : Q * t.1 + C = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h0⟩))))
    · rcases hb with h0' | hlt | hsq | hsm | htop | hmid
      · exact absurd h0' h0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by omega)⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hdeg_le t h0, hsq⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hsm⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hdeg_le t h0, htop⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmid⟩)
  have hcard_u : (Fbad.card : ℝ) ≤
      (F0.card : ℝ) + (F1.card : ℝ) + (F2.card : ℝ) + (F3.card : ℝ) + (F4.card : ℝ) := by
    have hnat : Fbad.card ≤
        F0.card + F1.card + F2.card + F3.card + F4.card :=
      (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)) _))
    exact_mod_cast hnat
  have hfit := P.hfit; have hKt := P.hK_top; have hD0d := P.hD0_def
  have hfit_lin : 200 * (P.j₀ + P.κ₀ + P.hstar + P.j₁ + 10) ≤ m := by nlinarith
  have hB_lin : 50 * B ≤ m := (Nat.mul_le_mul_right B (show 50 ≤ 50 * k ^ 2 by nlinarith)).trans hB_le_m
  have hd0 : (F0.card : ℝ) / (qK K : ℝ) ^ m_d ≤ ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
    refine (density_degDrop_apModQ_le (m := m_d) (B := B) (ρ := P.κ₀) (by omega) hQm hQB (C := C)).trans (P.hqκ0.trans ?_)
    rw [div_le_div_iff₀ (by positivity) hm_pos]
    have : (1 : ℝ) ≤ (B : ℝ) + Real.log (m : ℝ) := by linarith [show (0 : ℝ) ≤ (B : ℝ) by positivity]
    nlinarith [pow_le_pow_right₀ hm1R (by decide : 1 ≤ 5)]
  have hd1 : (F1.card : ℝ) / (qK K : ℝ) ^ m_d ≤ (2 * Csqf) * ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
    have h1 := density_apModQ_sqfull_tail_le (m := m_d) (d_max := d_max) (hstar := P.hstar) hQm hQirr hnd
    have h2 : (qK K : ℝ) ^ ((d_max : ℝ) / 2 - (m_d : ℝ)) ≤ 1 / (m : ℝ) ^ 2 := by
      refine (Real.rpow_le_rpow_of_exponent_le hqge1 ?_).trans P.hsqf_hi
      have hBdiv : B ≤ m / (50 * k ^ 2) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)
      have hle_R : (d_max : ℝ) ≤ ((m + m / (50 * k ^ 2) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d_max ≤ m + m / (50 * k ^ 2) + 1)
      have hm_R : (m : ℝ) ≤ (m_d : ℝ) := by exact_mod_cast (by omega : m ≤ m_d)
      linarith
    have h1m : 1 / (m : ℝ) ^ 2 ≤ ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hm_pos]; nlinarith [show (0 : ℝ) ≤ (B : ℝ) by positivity]
    have hCnn : 0 ≤ Csqf := by dsimp only [Csqf]; positivity
    refine h1.trans ?_
    calc Csqf * ((qK K : ℝ) ^ (-(P.hstar : ℝ) / 2) + (qK K : ℝ) ^ ((d_max : ℝ) / 2 - (m_d : ℝ)))
        ≤ Csqf * (1 / (m : ℝ) ^ 2 + 1 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (add_le_add P.hqhst h2) hCnn
      _ = 2 * Csqf * (1 / (m : ℝ) ^ 2) := by ring
      _ ≤ 2 * Csqf * (((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ)) := mul_le_mul_of_nonneg_left h1m (by positivity)
      _ = _ := by ring
  have hd2 : (F2.card : ℝ) / (qK K : ℝ) ^ m_d ≤ ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
    have hD0_le : P.D₀ ≤ m / 100 := by rw [hD0d]; exact Nat.div_le_div_left (by nlinarith) (by decide)
    have h1 := density_apModQ_j0_smooth_tail_le (m := m_d) (j₀ := P.j₀) (D₀ := P.D₀)
      (by omega)
      (by have := P.hj0_1; positivity : (0 : ℝ) < 1 / (2 * (P.j₀ : ℝ))) hQm hQirr hnd
    refine h1.trans (P.hrk_sm.trans ?_)
    rw [div_le_div_iff₀ (by positivity) hm_pos]; nlinarith [show (0 : ℝ) ≤ (B : ℝ) by positivity]
  have hnum_le : ((P.K_top + P.j₀ + 4 : ℕ) : ℝ) ≤ B_log * Real.log (m : ℝ) := by
    rw [hKt]; push_cast; have := P.hj0_log; have := P.hκ0_log; dsimp only [B_log]; nlinarith
  have hd3 : (F3.card : ℝ) / (qK K : ℝ) ^ m_d ≤ (3 * B_log + 512) * ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
    refine (density_apModQ_topBand_le (m := m_d) (aTop := mBox_d - P.j₀) (d_max := d_max)
      (by omega) (by omega) (by omega) (by omega) hQm hQirr hnd).trans ?_
    have ha1 : ((m_d + 1 - (mBox_d - P.j₀) : ℕ) : ℝ) / ((mBox_d - P.j₀ : ℕ) : ℝ) ≤ 3 * B_log * Real.log (m : ℝ) / (m : ℝ) := by
      have hden_pos : (0 : ℝ) < ((mBox_d - P.j₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < mBox_d - P.j₀)
      have hden_ge : (m : ℝ) ≤ 3 * ((mBox_d - P.j₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 3 * (mBox_d - P.j₀))
      have hnum : ((m_d + 1 - (mBox_d - P.j₀) : ℕ) : ℝ) ≤ B_log * Real.log (m : ℝ) := by
        refine le_trans ?_ hnum_le; exact_mod_cast (by omega : m_d + 1 - (mBox_d - P.j₀) ≤ P.K_top + P.j₀ + 4)
      rw [div_le_div_iff₀ hden_pos hm_pos]
      nlinarith [mul_le_mul hnum hden_ge hm_pos.le (by dsimp only [B_log]; positivity)]
    have ha2 : 128 * ((d_max - m_d : ℕ) : ℝ) / (m_d : ℝ) ≤ 512 * (B : ℝ) / (m : ℝ) := by
      have hmd_pos : (0 : ℝ) < (m_d : ℝ) := by exact_mod_cast (by omega : 0 < m_d)
      have hnum : ((d_max - m_d : ℕ) : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast (by omega : d_max - m_d ≤ 2 * B)
      have hmle : (m : ℝ) ≤ (m_d : ℝ) := by exact_mod_cast (by omega : m ≤ m_d)
      rw [div_le_div_iff₀ hmd_pos hm_pos]; nlinarith [show (0 : ℝ) ≤ (B : ℝ) by positivity]
    have hBnn : (0 : ℝ) ≤ B_log := by dsimp only [B_log]; positivity
    have h1' : 3 * B_log * Real.log (m : ℝ) / (m : ℝ) + 512 * (B : ℝ) / (m : ℝ) ≤
        (3 * B_log + 512) * ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by nlinarith [show (0 : ℝ) ≤ (B : ℝ) by positivity]) hm_pos.le
    linarith
  have hd4 : (F4.card : ℝ) / (qK K : ℝ) ^ m_d ≤ (3 * B_log) * ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
    refine (density_apModQ_prime_band_le (m := m_d) (aBand := (mBox_d - P.j₀) / 2) (bBand := (mBox_d + 1) / 2)
      (by omega) (by omega) hQm hQirr hnd).trans ?_
    have hden_pos : (0 : ℝ) < (((mBox_d - P.j₀) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (mBox_d - P.j₀) / 2)
    have hden_ge : (m : ℝ) ≤ 3 * (((mBox_d - P.j₀) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 3 * ((mBox_d - P.j₀) / 2))
    have hnum : (((mBox_d + 1) / 2 + 1 - (mBox_d - P.j₀) / 2 : ℕ) : ℝ) ≤ B_log * Real.log (m : ℝ) := by
      refine le_trans ?_ hnum_le
      exact_mod_cast (by omega : (mBox_d + 1) / 2 + 1 - (mBox_d - P.j₀) / 2 ≤ P.K_top + P.j₀ + 4)
    have hBnn : (0 : ℝ) ≤ B_log := by dsimp only [B_log]; positivity
    rw [div_le_div_iff₀ hden_pos hm_pos]
    have h2 : (((mBox_d + 1) / 2 + 1 - (mBox_d - P.j₀) / 2 : ℕ) : ℝ) * (m : ℝ) ≤
        3 * B_log * Real.log (m : ℝ) * (((mBox_d - P.j₀) / 2 : ℕ) : ℝ) := by
      nlinarith [mul_le_mul hnum hden_ge hm_pos.le (by positivity)]
    have h3 : 3 * B_log * Real.log (m : ℝ) * (((mBox_d - P.j₀) / 2 : ℕ) : ℝ) ≤
        3 * B_log * ((B : ℝ) + Real.log (m : ℝ)) * (((mBox_d - P.j₀) / 2 : ℕ) : ℝ) := by
      have hB0 : (0 : ℝ) ≤ (B : ℝ) := by positivity
      have hBd : 0 ≤ 3 * B_log * (((mBox_d - P.j₀) / 2 : ℕ) : ℝ) := by positivity
      nlinarith
    linarith
  calc (Fbad.card : ℝ) / (qK K : ℝ) ^ m_d
      ≤ ((F0.card : ℝ) + (F1.card : ℝ) + (F2.card : ℝ) + (F3.card : ℝ) + (F4.card : ℝ)) / (qK K : ℝ) ^ m_d :=
        div_le_div_of_nonneg_right hcard_u (by positivity)
    _ = (F0.card : ℝ) / (qK K : ℝ) ^ m_d + (F1.card : ℝ) / (qK K : ℝ) ^ m_d + (F2.card : ℝ) / (qK K : ℝ) ^ m_d +
        (F3.card : ℝ) / (qK K : ℝ) ^ m_d + (F4.card : ℝ) / (qK K : ℝ) ^ m_d := by ring
    _ ≤ _ := by
        have hnn : 0 ≤ ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by positivity
        have hsum := add_le_add (add_le_add (add_le_add (add_le_add hd0 hd1) hd2) hd3) hd4
        refine hsum.trans ?_
        have heq : ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) + 2 * Csqf * ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) +
            ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) + (3 * B_log + 512) * ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) +
            3 * B_log * ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) =
            (2 + 2 * Csqf + 6 * B_log + 512) * (((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ)) := by ring
        rw [heq, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) hnn

end GeneralChar2Field

end SuperPolyChar2.Part33c1
