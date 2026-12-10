/-
Copyright (c) 2026 Changlong Du. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Depends on upstream `Char2Chowla` (`CappuChira/fq-char2-full-chowla-collapse`, MIT license).
-/
import SuperPolyChar2.Part34bDilatedAxisVdCAndSelberg

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Frontier 5A-1 — Part 34c1: Arbitrary-Polynomial & Super-Polynomial Liouville `λ`-Chowla Closure

Proves the unconditional (zero Weil RH) Liouville `λ`-Chowla collapse theorems over every
characteristic-2 finite field `K` (`q = 2^r ≥ 2`, down to fixed `𝔽₂[T]`):
1. `thm_arbitrary_poly_liouville_chowla_Fq` & `thm_arbitrary_poly_liouville_chowla_F2`:
   `|liouvilleFullSpaceCorrK K h n| ≤ C * (Real.log n)^d / n^d` for all `d ≥ 1`, `n ≥ 2`
   (zero `(ln ln n)^d` loss via Region A weighted series `∑ (δ+1)^{L+2d} 2^{-δ} < ∞`!).
2. `thm_superpoly_liouville_chowla_Fq` & `thm_superpoly_liouville_chowla_F2`:
   `|liouvilleFullSpaceCorrK K h n| ≤ C * Real.exp (-c * Real.log n * Real.log (Real.log n))`
   for all `c < 1 / Real.log 2`, `n ≥ 3` (sharp exponent `1 / ln 2`, zero `q^δ` loss, MF-4!).
-/

namespace SuperPolyChar2.Part34

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27b2D
open Char2Chowla.Part29c1
open SuperPolyChar2.Part32a
open SuperPolyChar2.Part32b
open SuperPolyChar2.Part32c
open SuperPolyChar2.Part32d
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n

/-! ## Section 1: Elementary Real-Analytic Helpers -/

omit [Field K] [Fintype K] [CharP K 2] in
theorem nat_log2_le_real_log_34 {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2pos]
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog := Real.log_le_log (by positivity) hpow
  rwa [Real.log_pow] at hlog

omit [Field K] [Fintype K] [CharP K 2] in
/-- For any `C > 0`, `α > 0`, `M : ℕ`, `C * (Real.log n)^M ≤ n^α` for all sufficiently large `n`. -/
theorem log_pow_le_rpow_of_ge_34 {C α : ℝ} {M : ℕ} (hC : 0 < C) (hα : 0 < α) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → C * (Real.log (n : ℝ)) ^ M ≤ (n : ℝ) ^ α := by
  set β : ℝ := α / ((M + 1 : ℕ) : ℝ)
  have hβpos : 0 < β := div_pos hα (by positivity)
  set K0 : ℝ := C * (β⁻¹) ^ M
  have hK0pos : 0 < K0 := by positivity
  set N₀ : ℕ := max 2 (Nat.ceil (K0 ^ β⁻¹) + 1)
  refine ⟨N₀, le_max_left _ _, fun n hn => ?_⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hn)
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hlin : Real.log (n : ℝ) ≤ β⁻¹ * (n : ℝ) ^ β := by
    have hexp : β * Real.log (n : ℝ) ≤ Real.exp (β * Real.log (n : ℝ)) := by
      linarith [Real.add_one_le_exp (β * Real.log (n : ℝ))]
    have hrp : Real.exp (β * Real.log (n : ℝ)) = (n : ℝ) ^ β := by rw [Real.rpow_def_of_pos hnpos, mul_comm]
    rw [hrp] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hβpos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hβpos.ne', one_mul] at hmul
  have hpowM : (Real.log (n : ℝ)) ^ M ≤ (β⁻¹) ^ M * (n : ℝ) ^ ((M : ℝ) * β) := by
    calc (Real.log (n : ℝ)) ^ M ≤ (β⁻¹ * (n : ℝ) ^ β) ^ M := pow_le_pow_left₀ hlog_nn hlin M
      _ = (β⁻¹) ^ M * ((n : ℝ) ^ β) ^ M := mul_pow _ _ M
      _ = (β⁻¹) ^ M * (n : ℝ) ^ ((M : ℝ) * β) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ β) M, ← Real.rpow_mul hnpos.le, mul_comm β]
  have hK0_le : K0 ≤ (n : ℝ) ^ β := by
    have hge : K0 ^ β⁻¹ ≤ (n : ℝ) := by
      have h1 : Nat.ceil (K0 ^ β⁻¹) ≤ n := by have := le_trans (le_max_right 2 _) hn; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hK0pos.le _) hge hβpos.le
    rwa [← Real.rpow_mul hK0pos.le, inv_mul_cancel₀ hβpos.ne', Real.rpow_one] at hr
  have hexp_sum : β + (M : ℝ) * β = α := by
    dsimp only [β]; push_cast
    have hne : ((M : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]; ring
  calc C * (Real.log (n : ℝ)) ^ M
      ≤ C * ((β⁻¹) ^ M * (n : ℝ) ^ ((M : ℝ) * β)) := mul_le_mul_of_nonneg_left hpowM hC.le
    _ = K0 * (n : ℝ) ^ ((M : ℝ) * β) := by dsimp only [K0]; ring
    _ ≤ (n : ℝ) ^ β * (n : ℝ) ^ ((M : ℝ) * β) := mul_le_mul_of_nonneg_right hK0_le (Real.rpow_nonneg hnpos.le _)
    _ = (n : ℝ) ^ α := by rw [← Real.rpow_add hnpos, hexp_sum]

omit [Field K] [Fintype K] [CharP K 2] in
theorem vdcExpThreshold_le_two_pow_34 {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    vdcExpThreshold (4 * (k * 2 ^ (d - 1))) (2 * d * 2 ^ (d - 1)) ≤ 2 ^ (7 * k * 2 ^ d + 4) := by
  unfold vdcExpThreshold
  have h2d : 2 * 2 ^ (d - 1) = 2 ^ d := by
    have : (d - 1) + 1 = d := by omega
    rw [← this, pow_succ, mul_comm]; rfl
  have h12 : 3 * (4 * (k * 2 ^ (d - 1))) + 1 = 6 * k * 2 ^ d + 1 := by
    have : 4 * (k * 2 ^ (d - 1)) = 2 * k * (2 * 2 ^ (d - 1)) := by ring
    rw [this, h2d]; ring
  have h2A : 2 * (2 * d * 2 ^ (d - 1)) ≤ 2 ^ (k * 2 ^ d) := by
    have hmul : 2 * (2 * d * 2 ^ (d - 1)) = 2 * d * 2 ^ d := by
      have : 2 * (2 * d * 2 ^ (d - 1)) = 2 * d * (2 * 2 ^ (d - 1)) := by ring
      rw [this, h2d]
    rw [hmul]
    have h2dle_gen : ∀ m : ℕ, 1 ≤ m → 2 * m ≤ 2 ^ m := by
      intro m; induction m with
      | zero => omega
      | succ m ih =>
        intro _; cases m with
        | zero => decide
        | succ m' =>
          have hih := ih (by omega)
          have h2 : 2 ≤ 2 ^ (m' + 1) := by calc 2 = 2 ^ 1 := by decide
                                              _ ≤ 2 ^ (m' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          rw [pow_succ]; omega
    have h2dle : 2 * d ≤ 2 ^ d := h2dle_gen d hd
    calc 2 * d * 2 ^ d ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul_right _ h2dle
      _ = 2 ^ (2 * d) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ (k * 2 ^ d) := Nat.pow_le_pow_right (by decide) (h2dle.trans (Nat.le_mul_of_pos_left _ hk))
  rw [h12]
  have hprod : 2 * (2 * d * 2 ^ (d - 1)) * 2 ^ (6 * k * 2 ^ d + 1) ≤ 2 ^ (7 * k * 2 ^ d + 1) := by
    calc _ ≤ 2 ^ (k * 2 ^ d) * 2 ^ (6 * k * 2 ^ d + 1) := Nat.mul_le_mul_right _ h2A
      _ = 2 ^ (7 * k * 2 ^ d + 1) := by rw [← pow_add]; congr 1; ring
  have h8 : 8 ≤ 2 ^ (7 * k * 2 ^ d + 3) := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (7 * k * 2 ^ d + 3) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsum : 2 ^ (7 * k * 2 ^ d + 1) + 2 ^ (7 * k * 2 ^ d + 3) ≤ 2 ^ (7 * k * 2 ^ d + 4) := by
    have h1 : 2 ^ (7 * k * 2 ^ d + 1) ≤ 2 ^ (7 * k * 2 ^ d + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (7 * k * 2 ^ d + 3) + 2 ^ (7 * k * 2 ^ d + 3) = 2 ^ (7 * k * 2 ^ d + 4) := by rw [pow_succ]; ring
    omega
  omega

/-! ## Section 2: Arbitrary-Polynomial Liouville `λ`-Chowla (`O((ln n)^d / n^d)`, Zero `(ln ln n)^d` Loss) -/

set_option maxHeartbeats 800000 in
/-- **HEADLINE THEOREM 5A-1a (Arbitrary-Polynomial Liouville `λ`-Chowla over Every Char-2 `K`)**:
Unconditional (zero Weil RH), for every `L ≥ 1`, every injective `h : Fin L → K[X]`, and every
`d ≥ 1`, there exists `C > 0` such that for all `n ≥ 2`,
`|liouvilleFullSpaceCorrK K h n| ≤ C * (Real.log n)^d / n^d` (with zero `(ln ln n)^d` loss!). -/
theorem thm_arbitrary_poly_liouville_chowla_Fq {L : ℕ} (hL : 1 ≤ L)
    (h : Fin L → K[X]) (hinj : Function.Injective h)
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |liouvilleFullSpaceCorrK K h n| ≤ C * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set Hmax := shiftMaxPolyDegK h
  have hH : ∀ i : Fin L, (h i).natDegree ≤ Hmax := fun i => natDegree_le_shiftMaxPolyDegK h i
  set B := pairOverlapBudgetK h
  set K_top := L * 2 ^ (d - 1)
  set A := 2 * d * 2 ^ (d - 1)
  set E_A := vdcExpThreshold (4 * K_top) A
  set r0_max := 4 * (Nat.log 2 (d * L + 1) + 1) + Hmax + 11
  set jMin := Nat.log 2 (2 * d) + 1
  set B_max := d ^ 3 * L ^ 3 * (5 * r0_max + Hmax + 1)
  set T_max := max jMin (Nat.log 2 (B_max + 1) + 1)
  set C_j := 16 * (3 * (4 * K_top) + 3) + 2 * r0_max + Hmax + 10
  -- Convergent weighted geometric series constants for Region A & Region B
  obtain ⟨A_regA, hAregA_pos, hAregA⟩ := sum_pow_mul_half_pow_le (L + 2 * d)
  obtain ⟨A_L, hAL_pos, hAL⟩ := sum_pow_mul_half_pow_le L
  -- Linear-in-`log n` envelope for `j₀(δ)` and `Kcut`
  set M_lin : ℝ := (2 * (E_A : ℝ) / Real.log 2 + (2 * E_A + C_j + r0_max + 3 : ℕ)) * 2
  set M_cut : ℝ := 2 * (d : ℝ) / Real.log 2 + (2 * d + 2 : ℕ)
  set M_jtot : ℝ := M_lin + M_cut
  have hMlin_pos : 0 < M_lin := by positivity
  have hMcut_pos : 0 < M_cut := by positivity
  have hMjtot_pos : 0 < M_jtot := by positivity
  set C_big : ℝ := max (max (64 * (d : ℝ) * M_jtot) (64 * (K_top : ℝ) * (4 * M_jtot + 4 * (qK K : ℝ) * M_jtot ^ 2 + 3 * M_cut)))
    (max (2048 * (E_A : ℝ) * (1 / Real.log 2 + 2))
      (max (32 * M_cut) (4 * (L : ℝ) * (2 * (d : ℝ) * (1 / Real.log 2 + 2) + 2))))
  have hCbig_pos : 0 < C_big := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨N1, hN1_2, hN1_bd⟩ := log_pow_le_rpow_of_ge_34 (C := C_big) (α := (1 : ℝ)) (M := 2) hCbig_pos one_pos
  -- Region B polynomial-in-`log n` factor `(Kcut + B + 1)^L ≤ n^d`
  set C_Bpoly : ℝ := (M_cut + (B + 1 : ℕ)) ^ L
  obtain ⟨N2, _, hN2_bd⟩ := log_pow_le_rpow_of_ge_34 (C := C_Bpoly) (α := (d : ℝ)) (M := L) (by positivity) (by positivity)
  set N₀ : ℕ := max (max (max N1 N2) 8192) (max (max (32 * d) (32 * r0_max)) (Hmax + 4))
  -- Constants for Regions A, B, C
  set C_t1 : ℝ := ((d : ℝ) * (2 : ℝ) ^ (24 * L + 11) + 25 * (d : ℝ) * (L : ℝ)) * (8 : ℝ) ^ (2 * d) / (Real.log 2) ^ d
  set C_t2 : ℝ := 2 * (32 * Real.exp 11 * (L : ℝ) * (d : ℝ) * (T_max : ℝ) * M_lin) ^ d
  set C_dil : ℝ := C_t1 + C_t2
  set C_regA : ℝ := (qK K : ℝ) ^ B * ((B + 1 : ℕ) : ℝ) ^ L * A_regA * C_dil
  set C_regB : ℝ := (qK K : ℝ) ^ B * A_L / (Real.log 2) ^ d
  set C_regC : ℝ := (L : ℝ) / (Real.log 2) ^ d
  set C_large : ℝ := C_regA + C_regB + C_regC
  set C_small : ℝ := (N₀ : ℝ) ^ d / (Real.log 2) ^ d
  set C : ℝ := max 1 (max C_large C_small)
  refine ⟨C, lt_of_lt_of_le one_pos (le_max_left _ _), fun n hn2 => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hlogn_ge
  by_cases hbig : N₀ ≤ n
  · have h8192 : 8192 ≤ n := le_trans (le_trans (le_max_right _ 8192) (le_max_left _ _)) hbig
    have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have h8 : (8192 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h8192
      have hexp : Real.exp 1 ≤ 8192 := by linarith [Real.exp_one_lt_d9]
      rw [Real.le_log_iff_exp_le hn_pos]; linarith
    have hlog_le_sq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_ge1]
    have hbig_n : C_big * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := by
      have h1 := hN1_bd n (le_trans (le_trans (le_trans (le_max_left N1 N2) (le_max_left _ _)) (le_max_left _ _)) hbig)
      rwa [Real.rpow_one] at h1
    have hnatlog : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := nat_log2_le_real_log_34 (by omega)
    set Kcut := 2 * d * (Nat.log 2 n + 1) + 1
    have hKcut_R : (Kcut : ℝ) ≤ M_cut * Real.log (n : ℝ) := by
      have h1 : (Kcut : ℝ) = 2 * (d : ℝ) * ((Nat.log 2 n : ℕ) : ℝ) + ((2 * d + 1 : ℕ) : ℝ) := by
        dsimp only [Kcut]; push_cast; ring
      rw [h1]
      have h2 : 2 * (d : ℝ) * ((Nat.log 2 n : ℕ) : ℝ) ≤ (2 * (d : ℝ) / Real.log 2) * Real.log (n : ℝ) := by
        rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hnatlog (by positivity)
      have h3 : ((2 * d + 1 : ℕ) : ℝ) ≤ ((2 * d + 2 : ℕ) : ℝ) * Real.log (n : ℝ) :=
        le_trans (by exact_mod_cast (by omega : 2 * d + 1 ≤ 2 * d + 2)) (le_mul_of_one_le_right (by positivity) hlogn_ge1)
      dsimp only [M_cut]; linarith only [h2, h3]
    have h32Kcut : 32 * Kcut ≤ n := by
      have hR : 32 * (Kcut : ℝ) ≤ (n : ℝ) := calc
        32 * (Kcut : ℝ) ≤ (32 * M_cut) * Real.log (n : ℝ) := by
          have := mul_le_mul_of_nonneg_left hKcut_R (by norm_num : (0 : ℝ) ≤ 32); linarith only [this]
        _ ≤ C_big * (Real.log (n : ℝ)) ^ 2 :=
          mul_le_mul (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlog_le_sq hlogn_pos.le (by positivity)
        _ ≤ (n : ℝ) := hbig_n
      exact_mod_cast hR
    set boundA : ℕ → ℝ := fun δ => C_dil * ((δ + 1 : ℕ) : ℝ) ^ (2 * d) * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d
    have hRegA : ∀ (d_tup : Fin L → K[X]) (hcomp : isCompatibleTupleK h d_tup),
        (tupleLcmK d_tup).natDegree < Kcut →
        let D := tupleLcmK d_tup
        let δ := D.natDegree
        let r₀ := Classical.choose hcomp.2 %ₘ D ^ 2
        |dilatedCorrK (fun i => D /ₘ d_tup i) (fun i => (r₀ + h i) /ₘ (d_tup i) ^ 2) (n - 2 * δ)| ≤ boundA δ := by
      intro d_tup hcomp hδlt D δ r_res
      have hδlt' : δ < Kcut := hδlt
      set n' := n - 2 * δ
      have hn'ge : n / 2 ≤ n' := by dsimp only [n']; omega
      have h2n'_ge : n ≤ 2 * n' := by dsimp only [n']; omega
      have hn'le : n' ≤ n := Nat.sub_le n (2 * δ)
      have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (by omega : 0 < n')
      obtain ⟨hdc, hda, hc_props, ha_deg, _⟩ := dilated_tuple_props hinj hcomp.1 (Classical.choose_spec hcomp.2)
      set r₀ := r0Target d L Hmax (decide (Even n'))
      have hr0_le : r₀ ≤ r0_max := r0Target_le_base_add_one d L Hmax (decide (Even n'))
      set j₀ := 2 * E_A * (Nat.log 2 n + 1) + C_j + δ
      have hj0_le_R : ((r₀ + δ + j₀ + 1 : ℕ) : ℝ) ≤ ((δ + 1 : ℕ) : ℝ) * (M_lin * Real.log (n : ℝ)) := by
        have h1 : r₀ + δ + j₀ + 1 ≤ (2 * E_A * Nat.log 2 n + (2 * E_A + C_j + r0_max + 1)) + 2 * δ := by
          dsimp only [j₀]; rw [mul_add, mul_one]; omega
        have hpart1 : ((2 * E_A * Nat.log 2 n + (2 * E_A + C_j + r0_max + 1) : ℕ) : ℝ) ≤
            (M_lin - 2) * Real.log (n : ℝ) := by
          push_cast
          have ha : 2 * (E_A : ℝ) * ((Nat.log 2 n : ℕ) : ℝ) ≤ (2 * (E_A : ℝ) / Real.log 2) * Real.log (n : ℝ) := by
            rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hnatlog (by positivity)
          have hb : ((2 * E_A + C_j + r0_max + 1 : ℕ) : ℝ) ≤ ((2 * E_A + C_j + r0_max + 1 : ℕ) : ℝ) * Real.log (n : ℝ) :=
            le_mul_of_one_le_right (Nat.cast_nonneg _) hlogn_ge1
          dsimp only [M_lin]; push_cast at hb ⊢; nlinarith only [ha, hb, hlogn_ge1, hlog2_pos]
        have h1R : ((r₀ + δ + j₀ + 1 : ℕ) : ℝ) ≤ (M_lin - 2) * Real.log (n : ℝ) + 2 * (δ : ℝ) := by
          have h1' : ((r₀ + δ + j₀ + 1 : ℕ) : ℝ) ≤
              ((2 * E_A * Nat.log 2 n + (2 * E_A + C_j + r0_max + 1) : ℕ) : ℝ) + 2 * (δ : ℝ) := by exact_mod_cast h1
          linarith only [h1', hpart1]
        have hδ1 : (1 : ℝ) ≤ ((δ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos δ
        have hM2 : (0 : ℝ) ≤ (M_lin - 2) * Real.log (n : ℝ) := by
          dsimp only [M_lin]; have : (0 : ℝ) ≤ 2 * (E_A : ℝ) / Real.log 2 := by positivity
          push_cast; nlinarith only [this, hlogn_ge1]
        have h2δ : 2 * (δ : ℝ) ≤ ((δ + 1 : ℕ) : ℝ) * (2 * Real.log (n : ℝ)) := by
          have hδ_le : (δ : ℝ) ≤ ((δ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ δ
          nlinarith only [hδ_le, hlogn_ge1]
        have h1m : (M_lin - 2) * Real.log (n : ℝ) ≤ ((δ + 1 : ℕ) : ℝ) * ((M_lin - 2) * Real.log (n : ℝ)) :=
          le_mul_of_one_le_left hM2 hδ1
        linarith only [h1R, h1m, h2δ]
      have hj0_tot_R : (j₀ : ℝ) ≤ M_jtot * Real.log (n : ℝ) := by
        have h1 : (j₀ : ℝ) ≤ ((2 * E_A * Nat.log 2 n + (2 * E_A + C_j) : ℕ) : ℝ) + (δ : ℝ) := by
          have : j₀ ≤ 2 * E_A * Nat.log 2 n + (2 * E_A + C_j) + δ := by dsimp only [j₀]; rw [mul_add, mul_one]; omega
          exact_mod_cast this
        have ha : ((2 * E_A * Nat.log 2 n + (2 * E_A + C_j) : ℕ) : ℝ) ≤ M_lin * Real.log (n : ℝ) := by
          push_cast
          have h2 : 2 * (E_A : ℝ) * ((Nat.log 2 n : ℕ) : ℝ) ≤ (2 * (E_A : ℝ) / Real.log 2) * Real.log (n : ℝ) := by
            rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hnatlog (by positivity)
          have h3 : ((2 * E_A + C_j : ℕ) : ℝ) ≤ ((2 * E_A + C_j + r0_max + 3 : ℕ) : ℝ) * Real.log (n : ℝ) :=
            le_trans (by exact_mod_cast (by omega : 2 * E_A + C_j ≤ 2 * E_A + C_j + r0_max + 3))
              (le_mul_of_one_le_right (by positivity) hlogn_ge1)
          dsimp only [M_lin]; push_cast at h3 ⊢; nlinarith only [h2, h3, hlogn_ge1, hlog2_pos]
        have hδ_R : (δ : ℝ) ≤ M_cut * Real.log (n : ℝ) := le_trans (by exact_mod_cast le_of_lt hδlt) hKcut_R
        dsimp only [M_jtot]; linarith only [h1, ha, hδ_R]
      have hδ_R : (δ : ℝ) ≤ M_cut * Real.log (n : ℝ) := le_trans (by exact_mod_cast le_of_lt hδlt) hKcut_R
      have h32dj0 : 32 * d * j₀ ≤ n' := by
        have hR : 64 * (d : ℝ) * (j₀ : ℝ) ≤ (n : ℝ) := calc
          64 * (d : ℝ) * (j₀ : ℝ) ≤ (64 * (d : ℝ) * M_jtot) * Real.log (n : ℝ) := by
            have := mul_le_mul_of_nonneg_left hj0_tot_R (by positivity : (0 : ℝ) ≤ 64 * (d : ℝ)); linarith only [this]
          _ ≤ C_big * (Real.log (n : ℝ)) ^ 2 :=
            mul_le_mul (le_trans (le_max_left _ _) (le_max_left _ _)) hlog_le_sq hlogn_pos.le (by positivity)
          _ ≤ (n : ℝ) := hbig_n
        have hnat : 64 * d * j₀ ≤ n := by exact_mod_cast hR
        rw [show 64 * d * j₀ = 2 * (32 * d * j₀) by ring] at hnat
        omega
      have h32R : 32 * K_top * (4 * j₀ + 4 * qK K * j₀ ^ 2 + 3 * δ) ≤ n' := by
        have hR : 64 * (K_top : ℝ) * (4 * (j₀ : ℝ) + 4 * (qK K : ℝ) * (j₀ : ℝ) ^ 2 + 3 * (δ : ℝ)) ≤ (n : ℝ) := calc
          _ ≤ 64 * (K_top : ℝ) * (4 * (M_jtot * Real.log (n : ℝ)) + 4 * (qK K : ℝ) * (M_jtot * Real.log (n : ℝ)) ^ 2 +
                3 * (M_cut * Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hj0_tot_R (by norm_num))
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hj0_tot_R 2) (by positivity)))
              (mul_le_mul_of_nonneg_left hδ_R (by norm_num))) (by positivity)
          _ ≤ (64 * (K_top : ℝ) * (4 * M_jtot + 4 * (qK K : ℝ) * M_jtot ^ 2 + 3 * M_cut)) * (Real.log (n : ℝ)) ^ 2 := by
              have h0 : (0 : ℝ) ≤ 64 * (K_top : ℝ) * (4 * M_jtot + 3 * M_cut) := by positivity
              nlinarith only [hlog_le_sq, h0]
          _ ≤ C_big * (Real.log (n : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (sq_nonneg _)
          _ ≤ (n : ℝ) := hbig_n
        have hnat : 64 * K_top * (4 * j₀ + 4 * qK K * j₀ ^ 2 + 3 * δ) ≤ n := by exact_mod_cast hR
        rw [show 64 * K_top * (4 * j₀ + 4 * qK K * j₀ ^ 2 + 3 * δ) =
          2 * (32 * K_top * (4 * j₀ + 4 * qK K * j₀ ^ 2 + 3 * δ)) by ring] at hnat
        omega
      have h1024E : 1024 * E_A * (Nat.log 2 n' + 1) ≤ n' := by
        have hlog_le : Nat.log 2 n' ≤ Nat.log 2 n := Nat.log_mono_right hn'le
        have hR : 2048 * (E_A : ℝ) * (((Nat.log 2 n : ℕ) : ℝ) + 1) ≤ (n : ℝ) := calc
          _ ≤ 2048 * (E_A : ℝ) * (Real.log (n : ℝ) / Real.log 2 + Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add hnatlog hlogn_ge1) (by positivity)
          _ ≤ (2048 * (E_A : ℝ) * (1 / Real.log 2 + 2)) * (Real.log (n : ℝ)) ^ 2 := by
            have : Real.log (n : ℝ) / Real.log 2 + Real.log (n : ℝ) ≤ (1 / Real.log 2 + 2) * (Real.log (n : ℝ)) ^ 2 := by
              rw [show Real.log (n : ℝ) / Real.log 2 + Real.log (n : ℝ) = (1 / Real.log 2 + 1) * Real.log (n : ℝ) by ring]
              have hinv0 : (0 : ℝ) ≤ 1 / Real.log 2 := by positivity
              nlinarith only [hlog_le_sq, hlogn_pos, hinv0]
            have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2048 * (E_A : ℝ))
            linarith only [this]
          _ ≤ C_big * (Real.log (n : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (sq_nonneg _)
          _ ≤ (n : ℝ) := hbig_n
        have hnat : 2048 * E_A * (Nat.log 2 n + 1) ≤ n := by exact_mod_cast hR
        have hnat' : 2048 * E_A * (Nat.log 2 n' + 1) ≤ 2048 * E_A * (Nat.log 2 n + 1) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog_le 1)
        have hnat2 : 2048 * E_A * (Nat.log 2 n' + 1) ≤ n := hnat'.trans hnat
        rw [show 2048 * E_A * (Nat.log 2 n' + 1) = 2 * (1024 * E_A * (Nat.log 2 n' + 1)) by ring] at hnat2
        omega
      have hδ_lcm : (lcmModK d_tup).natDegree = δ := rfl
      have hclean := abs_dilatedCorrK_le_clean (K := K) (j₀ := j₀) hL hd
        h d_tup (fun i => D /ₘ d_tup i) (fun i => (r_res + h i) /ₘ (d_tup i) ^ 2)
        hinj Hmax hH (lcmModK_monic d_tup) rfl hdc hda (fun i => (hc_props i).1) (fun i => (hc_props i).2) ha_deg
        (by omega)
        (by have := le_trans (le_trans (le_max_left (32 * d) _) (le_max_left _ _)) (le_trans (le_max_right _ _) hbig); omega)
        (by rw [hδ_lcm]; omega)
        (by have := le_trans (le_trans (le_max_right (32 * d) _) (le_max_left _ _)) (le_trans (le_max_right _ _) hbig); omega)
        (by
          have hlog_le : Nat.log 2 n' ≤ Nat.log 2 n := Nat.log_mono_right hn'le
          have h1 : 2 * E_A * (Nat.log 2 n' + 1) ≤ 2 * E_A * (Nat.log 2 n + 1) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog_le 1)
          change 2 * E_A * (Nat.log 2 n' + 1) + 16 * (3 * (4 * K_top) + 3) + 2 * r₀ + (lcmModK d_tup).natDegree + Hmax + 10 ≤ j₀
          rw [hδ_lcm]; dsimp only [j₀, C_j]; omega)
        h32dj0 h32R h1024E
      have hTdet_le : max jMin (Nat.log 2 (d ^ 3 * L ^ 3 * (5 * r₀ + Hmax + 1) + 1) + 1) ≤ T_max := by
        refine max_le (le_max_left _ _) (le_trans (Nat.add_le_add_right (Nat.log_mono_right ?_) 1) (le_max_right _ _))
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1
      have hinv_n'_le : (1 : ℝ) / (n' : ℝ) ≤ 2 / (n : ℝ) := by
        rw [div_le_div_iff₀ hn'_pos hn_pos, one_mul]; exact_mod_cast h2n'_ge
      have hδ1_ge1 : (1 : ℝ) ≤ ((δ + 1 : ℕ) : ℝ) ^ (2 * d) :=
        one_le_pow₀ (by exact_mod_cast Nat.succ_pos δ)
      have hbd1 : ((d : ℝ) * (2 : ℝ) ^ (24 * L + 11) + 25 * (d : ℝ) * (L : ℝ)) * (4 / (n' : ℝ)) ^ (2 * d) ≤
          C_t1 * ((δ + 1 : ℕ) : ℝ) ^ (2 * d) * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := by
        have h4n' : 4 / (n' : ℝ) ≤ 8 / (n : ℝ) := by
          rw [show (4 : ℝ) / (n' : ℝ) = 4 * (1 / (n' : ℝ)) by ring, show (8 : ℝ) / (n : ℝ) = 4 * (2 / (n : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_left hinv_n'_le (by norm_num)
        have hpow_le : (4 / (n' : ℝ)) ^ (2 * d) ≤ (8 : ℝ) ^ (2 * d) / (n : ℝ) ^ d := by
          calc (4 / (n' : ℝ)) ^ (2 * d) ≤ (8 / (n : ℝ)) ^ (2 * d) := pow_le_pow_left₀ (by positivity) h4n' (2 * d)
            _ = (8 : ℝ) ^ (2 * d) / (n : ℝ) ^ (2 * d) := div_pow _ _ _
            _ ≤ (8 : ℝ) ^ (2 * d) / (n : ℝ) ^ d := div_le_div_of_nonneg_left (by positivity) (pow_pos hn_pos d)
                (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega))
        have hlog_rat : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ d / (Real.log 2) ^ d := by
          rw [one_le_div (pow_pos hlog2_pos d)]; exact pow_le_pow_left₀ hlog2_pos.le hlogn_ge d
        calc _ ≤ ((d : ℝ) * (2 : ℝ) ^ (24 * L + 11) + 25 * (d : ℝ) * (L : ℝ)) * ((8 : ℝ) ^ (2 * d) / (n : ℝ) ^ d) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ ≤ (((d : ℝ) * (2 : ℝ) ^ (24 * L + 11) + 25 * (d : ℝ) * (L : ℝ)) * ((8 : ℝ) ^ (2 * d) / (n : ℝ) ^ d)) *
                ((Real.log (n : ℝ)) ^ d / (Real.log 2) ^ d) := le_mul_of_one_le_right (by positivity) hlog_rat
          _ = C_t1 * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := by dsimp only [C_t1]; ring
          _ ≤ (C_t1 * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d) * ((δ + 1 : ℕ) : ℝ) ^ (2 * d) :=
              le_mul_of_one_le_right (by positivity) hδ1_ge1
          _ = _ := by ring
      have hbd2 : 2 * (16 * Real.exp 11 * (L : ℝ) * (d : ℝ) *
            ((max jMin (Nat.log 2 (d ^ 3 * L ^ 3 * (5 * r₀ + Hmax + 1) + 1) + 1) : ℕ) : ℝ) *
            ((δ + 1 : ℕ) : ℝ) * ((r₀ + δ + j₀ + 1 : ℕ) : ℝ) / (n' : ℝ)) ^ d ≤
          C_t2 * ((δ + 1 : ℕ) : ℝ) ^ (2 * d) * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := by
        have hbase : 16 * Real.exp 11 * (L : ℝ) * (d : ℝ) *
            ((max jMin (Nat.log 2 (d ^ 3 * L ^ 3 * (5 * r₀ + Hmax + 1) + 1) + 1) : ℕ) : ℝ) *
            ((δ + 1 : ℕ) : ℝ) * ((r₀ + δ + j₀ + 1 : ℕ) : ℝ) / (n' : ℝ) ≤
            (32 * Real.exp 11 * (L : ℝ) * (d : ℝ) * (T_max : ℝ) * M_lin) *
              (((δ + 1 : ℕ) : ℝ) ^ 2 * Real.log (n : ℝ) / (n : ℝ)) := by
          have h1 : ((max jMin (Nat.log 2 (d ^ 3 * L ^ 3 * (5 * r₀ + Hmax + 1) + 1) + 1) : ℕ) : ℝ) *
              (((δ + 1 : ℕ) : ℝ) * ((r₀ + δ + j₀ + 1 : ℕ) : ℝ)) ≤
              (T_max : ℝ) * (((δ + 1 : ℕ) : ℝ) ^ 2 * (M_lin * Real.log (n : ℝ))) := by
            have hT : ((max jMin (Nat.log 2 (d ^ 3 * L ^ 3 * (5 * r₀ + Hmax + 1) + 1) + 1) : ℕ) : ℝ) ≤ (T_max : ℝ) := by
              exact_mod_cast hTdet_le
            have hδj : ((δ + 1 : ℕ) : ℝ) * ((r₀ + δ + j₀ + 1 : ℕ) : ℝ) ≤ ((δ + 1 : ℕ) : ℝ) ^ 2 * (M_lin * Real.log (n : ℝ)) := by
              rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left hj0_le_R (Nat.cast_nonneg _)
            exact mul_le_mul hT hδj (by positivity) (Nat.cast_nonneg _)
          have h2 : 16 * Real.exp 11 * (L : ℝ) * (d : ℝ) *
              ((max jMin (Nat.log 2 (d ^ 3 * L ^ 3 * (5 * r₀ + Hmax + 1) + 1) + 1) : ℕ) : ℝ) *
              ((δ + 1 : ℕ) : ℝ) * ((r₀ + δ + j₀ + 1 : ℕ) : ℝ) ≤
              16 * Real.exp 11 * (L : ℝ) * (d : ℝ) * (T_max : ℝ) * (((δ + 1 : ℕ) : ℝ) ^ 2 * (M_lin * Real.log (n : ℝ))) := by
            have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 16 * Real.exp 11 * (L : ℝ) * (d : ℝ))
            linarith only [this]
          calc _ = (16 * Real.exp 11 * (L : ℝ) * (d : ℝ) *
                  ((max jMin (Nat.log 2 (d ^ 3 * L ^ 3 * (5 * r₀ + Hmax + 1) + 1) + 1) : ℕ) : ℝ) *
                  ((δ + 1 : ℕ) : ℝ) * ((r₀ + δ + j₀ + 1 : ℕ) : ℝ)) * (1 / (n' : ℝ)) := by ring
            _ ≤ (16 * Real.exp 11 * (L : ℝ) * (d : ℝ) * (T_max : ℝ) * (((δ + 1 : ℕ) : ℝ) ^ 2 * (M_lin * Real.log (n : ℝ)))) *
                  (2 / (n : ℝ)) := mul_le_mul h2 hinv_n'_le (by positivity) (by positivity)
            _ = _ := by ring
        calc _ ≤ 2 * ((32 * Real.exp 11 * (L : ℝ) * (d : ℝ) * (T_max : ℝ) * M_lin) *
                (((δ + 1 : ℕ) : ℝ) ^ 2 * Real.log (n : ℝ) / (n : ℝ))) ^ d :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase d) (by norm_num)
          _ = C_t2 * ((δ + 1 : ℕ) : ℝ) ^ (2 * d) * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := by
              dsimp only [C_t2]; rw [mul_pow, div_pow, mul_pow (((δ + 1 : ℕ) : ℝ) ^ 2), ← pow_mul]; ring
      calc _ ≤ C_t1 * ((δ + 1 : ℕ) : ℝ) ^ (2 * d) * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d +
            C_t2 * ((δ + 1 : ℕ) : ℝ) ^ (2 * d) * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d :=
            hclean.trans (add_le_add hbd1 hbd2)
        _ = boundA δ := by dsimp only [boundA, C_dil]; ring
    -- Apply `liouville_three_region_bound`!
    have h3reg := liouville_three_region_bound hL h hinj
      (by have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hbig); dsimp only [Hmax] at this; omega)
      (by omega) boundA (fun δ => by dsimp only [boundA]; positivity) hRegA
    -- Region A bound
    have hA_bd : (qK K : ℝ) ^ B * (∑ δ ∈ Finset.range Kcut,
        (((δ + B + 1) ^ L : ℕ) : ℝ) * (1 / (qK K : ℝ)) ^ δ * boundA δ) ≤
        C_regA * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := by
      have hinv_le : (1 / (qK K : ℝ)) ≤ (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) (qK_cast_ge_two (K := K))
      have hsum_le : (∑ δ ∈ Finset.range Kcut, (((δ + B + 1) ^ L : ℕ) : ℝ) * (1 / (qK K : ℝ)) ^ δ * boundA δ) ≤
          (((B + 1 : ℕ) : ℝ) ^ L * C_dil * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d) * A_regA := by
        calc _ ≤ ∑ δ ∈ Finset.range Kcut,
              (((B + 1 : ℕ) : ℝ) ^ L * C_dil * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d) *
                (((δ + 1 : ℕ) : ℝ) ^ (L + 2 * d) * (1 / 2 : ℝ) ^ δ) := Finset.sum_le_sum (fun δ _ => by
              have hδB : δ + B + 1 ≤ (B + 1) * (δ + 1) := by nlinarith
              have hpow1 : (((δ + B + 1) ^ L : ℕ) : ℝ) ≤ ((B + 1 : ℕ) : ℝ) ^ L * ((δ + 1 : ℕ) : ℝ) ^ L := by
                push_cast; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hδB) L
              have hpow2 : (1 / (qK K : ℝ)) ^ δ ≤ (1 / 2 : ℝ) ^ δ := pow_le_pow_left₀ (by positivity) hinv_le δ
              have h12 := mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
              dsimp only [boundA]
              have hmul := mul_le_mul_of_nonneg_right h12 (by positivity : (0 : ℝ) ≤ C_dil * ((δ + 1 : ℕ) : ℝ) ^ (2 * d) * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d)
              refine hmul.trans_eq ?_
              rw [pow_add]; ring)
          _ = (((B + 1 : ℕ) : ℝ) ^ L * C_dil * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d) *
                ∑ δ ∈ Finset.range Kcut, ((δ + 1 : ℕ) : ℝ) ^ (L + 2 * d) * (1 / 2 : ℝ) ^ δ := (Finset.mul_sum _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (hAregA Kcut) (by positivity)
      calc _ ≤ (qK K : ℝ) ^ B * ((((B + 1 : ℕ) : ℝ) ^ L * C_dil * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d) * A_regA) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = C_regA * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := by dsimp only [C_regA]; ring
    -- Region B bound
    have hlog_rat : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ d / (Real.log 2) ^ d := by
      rw [one_le_div (pow_pos hlog2_pos d)]; exact pow_le_pow_left₀ hlog2_pos.le hlogn_ge d
    have hhalf_Kcut : (1 / 2 : ℝ) ^ Kcut ≤ 1 / (n : ℝ) ^ (2 * d) := by
      have hn_lt : n ≤ 2 ^ (Nat.log 2 n + 1) := le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
      have hpow : n ^ (2 * d) ≤ 2 ^ Kcut := by
        calc n ^ (2 * d) ≤ (2 ^ (Nat.log 2 n + 1)) ^ (2 * d) := Nat.pow_le_pow_left hn_lt (2 * d)
          _ = 2 ^ (2 * d * (Nat.log 2 n + 1)) := by rw [← pow_mul, mul_comm]
          _ ≤ 2 ^ Kcut := Nat.pow_le_pow_right (by decide) (by dsimp only [Kcut]; omega)
      rw [one_div_pow, one_div_le_one_div (by positivity) (pow_pos hn_pos _)]
      exact_mod_cast hpow
    have hB_bd : (qK K : ℝ) ^ B * (∑ δ ∈ (Finset.range (n / 2 + 1)).filter (fun δ => Kcut ≤ δ),
        (((δ + B + 1) ^ L : ℕ) : ℝ) * (1 / (qK K : ℝ)) ^ δ) ≤
        C_regB * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := by
      have hKB_le : ((Kcut + B + 1 : ℕ) : ℝ) ^ L ≤ (n : ℝ) ^ d := by
        have hlin : ((Kcut + B + 1 : ℕ) : ℝ) ≤ (M_cut + ((B + 1 : ℕ) : ℝ)) * Real.log (n : ℝ) := by
          push_cast; have hB1 : ((B : ℝ) + 1) ≤ ((B : ℝ) + 1) * Real.log (n : ℝ) := le_mul_of_one_le_right (by positivity) hlogn_ge1
          linarith only [hKcut_R, hB1]
        have hN2 := hN2_bd n (le_trans (le_trans (le_trans (le_max_right N1 N2) (le_max_left _ _)) (le_max_left _ _)) hbig)
        rw [Real.rpow_natCast] at hN2
        calc ((Kcut + B + 1 : ℕ) : ℝ) ^ L ≤ ((M_cut + ((B + 1 : ℕ) : ℝ)) * Real.log (n : ℝ)) ^ L :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hlin L
          _ = C_Bpoly * (Real.log (n : ℝ)) ^ L := by dsimp only [C_Bpoly]; rw [mul_pow]
          _ ≤ (n : ℝ) ^ d := hN2
      have hregB := regionB_general_tail_le (K := K) (L := L) (B := B) (Kcut := Kcut) (N := n / 2 + 1) hAL
      have hprod_le : ((Kcut + B + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ Kcut ≤ 1 / (n : ℝ) ^ d := by
        calc _ ≤ (n : ℝ) ^ d * (1 / (n : ℝ) ^ (2 * d)) := mul_le_mul hKB_le hhalf_Kcut (by positivity) (by positivity)
          _ = 1 / (n : ℝ) ^ d := by rw [two_mul, pow_add]; field_simp [hn_pos.ne']
      calc _ ≤ (qK K : ℝ) ^ B * (((Kcut + B + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ Kcut * A_L) :=
            mul_le_mul_of_nonneg_left hregB (by positivity)
        _ ≤ (qK K : ℝ) ^ B * ((1 / (n : ℝ) ^ d) * A_L) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod_le hAL_pos.le) (by positivity)
        _ ≤ ((qK K : ℝ) ^ B * ((1 / (n : ℝ) ^ d) * A_L)) * ((Real.log (n : ℝ)) ^ d / (Real.log 2) ^ d) :=
            le_mul_of_one_le_right (by positivity) hlog_rat
        _ = C_regB * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := by dsimp only [C_regB]; ring
    -- Region C bound
    have hC_bd : (L : ℝ) * (1 / 2 : ℝ) ^ (n / (2 * L)) ≤ C_regC * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := by
      have hK_le_div : Kcut ≤ n / (2 * L) := by
        refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
        have hR : 2 * (L : ℝ) * (Kcut : ℝ) ≤ (n : ℝ) := by
          have h1 : (Kcut : ℝ) ≤ 2 * (d : ℝ) * (1 / Real.log 2 + 2) * Real.log (n : ℝ) + 2 := by
            have hnl : ((Nat.log 2 n : ℕ) : ℝ) + 1 ≤ (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by
              rw [show Real.log (n : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (n : ℝ) by ring] at hnatlog
              linarith only [hnatlog, hlogn_ge1]
            have hKeq : (Kcut : ℝ) = 2 * (d : ℝ) * (((Nat.log 2 n : ℕ) : ℝ) + 1) + 1 := by dsimp only [Kcut]; push_cast; ring
            have := mul_le_mul_of_nonneg_left hnl (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
            linarith only [hKeq, this]
          have h2 : 2 * (L : ℝ) * (Kcut : ℝ) ≤ (4 * (L : ℝ) * (2 * (d : ℝ) * (1 / Real.log 2 + 2) + 2)) * (Real.log (n : ℝ)) ^ 2 := by
            have h1' : (Kcut : ℝ) ≤ (2 * (d : ℝ) * (1 / Real.log 2 + 2) + 2) * (Real.log (n : ℝ)) ^ 2 := by
              have h1sq : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_ge1]
              have h0 : (0 : ℝ) ≤ 2 * (d : ℝ) * (1 / Real.log 2 + 2) := by positivity
              nlinarith only [h1, hlog_le_sq, h1sq, h0]
            have hL0 : (0 : ℝ) ≤ 2 * (L : ℝ) := by positivity
            have := mul_le_mul_of_nonneg_left h1' hL0
            have hpos : (0 : ℝ) ≤ (2 * (d : ℝ) * (1 / Real.log 2 + 2) + 2) * (Real.log (n : ℝ)) ^ 2 := by positivity
            nlinarith only [this, hL0, hpos]
          calc _ ≤ (4 * (L : ℝ) * (2 * (d : ℝ) * (1 / Real.log 2 + 2) + 2)) * (Real.log (n : ℝ)) ^ 2 := h2
            _ ≤ C_big * (Real.log (n : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (sq_nonneg _)
            _ ≤ (n : ℝ) := hbig_n
        have hnat : 2 * L * Kcut ≤ n := by exact_mod_cast hR
        rw [mul_comm]; exact hnat
      have hhalf_le : (1 / 2 : ℝ) ^ (n / (2 * L)) ≤ 1 / (n : ℝ) ^ d := by
        calc (1 / 2 : ℝ) ^ (n / (2 * L)) ≤ (1 / 2 : ℝ) ^ Kcut :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) hK_le_div
          _ ≤ 1 / (n : ℝ) ^ (2 * d) := hhalf_Kcut
          _ ≤ 1 / (n : ℝ) ^ d := div_le_div_of_nonneg_left (by norm_num) (pow_pos hn_pos d)
              (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega))
      calc (L : ℝ) * (1 / 2 : ℝ) ^ (n / (2 * L)) ≤ (L : ℝ) * (1 / (n : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_left hhalf_le (Nat.cast_nonneg L)
        _ ≤ ((L : ℝ) * (1 / (n : ℝ) ^ d)) * ((Real.log (n : ℝ)) ^ d / (Real.log 2) ^ d) :=
            le_mul_of_one_le_right (by positivity) hlog_rat
        _ = C_regC * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := by dsimp only [C_regC]; ring
    have hCl_le : C_large ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
    calc |liouvilleFullSpaceCorrK K h n|
        ≤ C_regA * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d +
          C_regB * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d +
          C_regC * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d :=
          h3reg.trans (add_le_add (add_le_add hA_bd hB_bd) hC_bd)
      _ = C_large * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := by dsimp only [C_large]; ring
      _ ≤ C * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCl_le (pow_nonneg hlogn_pos.le d)) (pow_nonneg hn_pos.le d)
  · push Not at hbig
    have hCs_le : C_small ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
    have h1le : (1 : ℝ) ≤ C_small * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := by
      dsimp only [C_small]
      rw [div_mul_eq_mul_div, div_div, one_le_div (by positivity), mul_comm ((Real.log 2) ^ d)]
      exact mul_le_mul (pow_le_pow_left₀ hn_pos.le (by exact_mod_cast le_of_lt hbig) d)
        (pow_le_pow_left₀ hlog2_pos.le hlogn_ge d) (by positivity) (by positivity)
    calc |liouvilleFullSpaceCorrK K h n| ≤ 1 := abs_liouvilleFullSpaceCorrK_le_one h n
      _ ≤ C_small * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d := h1le
      _ ≤ C * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCs_le (pow_nonneg hlogn_pos.le d)) (pow_nonneg hn_pos.le d)

/-- **HEADLINE THEOREM 5A-1a over `𝔽₂[T]` (`ZMod 2`)**:
Unconditional (zero Weil RH) arbitrary-polynomial Liouville `λ`-Chowla over `𝔽₂[T]`. -/
theorem thm_arbitrary_poly_liouville_chowla_F2 {L : ℕ} (hL : 1 ≤ L)
    (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h)
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |liouvilleFullSpaceCorrK (ZMod 2) h n| ≤ C * (Real.log (n : ℝ)) ^ d / (n : ℝ) ^ d :=
  thm_arbitrary_poly_liouville_chowla_Fq (K := ZMod 2) hL h hinj d hd

/-! ## Section 3: Super-Polynomial Liouville `λ`-Chowla (`exp(-c (ln n)(ln ln n))`, Sharp `c < 1 / ln 2`) -/

set_option maxHeartbeats 800000 in
/-- Explicit three-region Liouville estimate at a prescribed depth and target
exponent. The final comparison against the target is shared by both logarithmic
closures. All four polynomial budget constants are independent of the degree. -/
theorem liouville_at_depth {L d n : ℕ} (hL : 1 ≤ L) (hd1 : 1 ≤ d)
    (h : Fin L → K[X]) (hinj : Function.Injective h) {ε t A_L : ℝ}
    (hAL_pos : 0 < A_L)
    (hAL : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ k ≤ A_L)
    (hεpos : 0 < ε) (hε10 : ε ≤ 1 / 10) (h8192 : 8192 ≤ n)
    (hHn : shiftMaxPolyDegK h + 4 ≤ n) (hLn : 4 * L * (Nat.log 2 L + 4) + 100 ≤ n)
    (hlogn_gt1 : 1 < Real.log (n : ℝ)) (hll_ge2 : 2 ≤ Real.log (Real.log (n : ℝ)))
    (hL1 : 32 * (L : ℝ) * Real.log 2 / ε ≤ Real.log (n : ℝ))
    (hL3 : Real.log 8 / ε ≤ Real.log (n : ℝ))
    (hL4 : 16 * (shiftMaxPolyDegK h : ℝ) + 1000 ≤ Real.log (n : ℝ))
    (hd_le_logn : (d : ℝ) ≤ Real.log (n : ℝ))
    (hpow : ((2 ^ d : ℕ) : ℝ) ≤ ε * Real.log (n : ℝ) / (16 * (L : ℝ) * Real.log 2))
    (hexp_final : (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) ≤ Real.exp t)
    (ht : -2 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ t) :
    let Hmax := shiftMaxPolyDegK h
    let B := pairOverlapBudgetK h
    let C_K : ℝ := 4 / Real.log 2 + 4
    let C_A : ℝ := 32 * (1 / Real.log 2 + 2) + 200 * (L : ℝ) + 20 * (Hmax : ℝ) + 4 * C_K + 400
    let C_B : ℝ := 128 * (L : ℝ) * (4 + 4 * (qK K : ℝ) + 3 * C_K) + 40000 * (1 / Real.log 2 + 2) + 64 * C_K + 8 * (L : ℝ) * C_K + 200
    let C_C : ℝ := 128 * Real.exp 11 * (L : ℝ) * (10 + (L : ℝ) + (Hmax : ℝ)) * (1 / Real.log 2 + 2) ^ 2 * (C_K + 2) + 2000
    let C_D : ℝ := (2 : ℝ) ^ (24 * L + 12) + 25 * (L : ℝ) + 100
    let C_Btail : ℝ := (qK K : ℝ) ^ B * (C_K + (B + 2 : ℕ)) ^ L * A_L
    let C_regA : ℝ := 3 * (qK K : ℝ) ^ B * ((B + 1 : ℕ) : ℝ) ^ L * A_L
    C_A * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (ε / 16) →
    C_B * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) →
    C_C * (Real.log (n : ℝ)) ^ 5 ≤ (n : ℝ) ^ (ε / 2) →
    C_D * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) →
    C_Btail * (Real.log (n : ℝ)) ^ (2 * L) ≤ (n : ℝ) →
    |liouvilleFullSpaceCorrK K h n| ≤ (C_regA + 2) * Real.exp t := by
  intro Hmax B C_K C_A C_B C_C C_D C_Btail C_regA hNA_n hNB_n hNC_n hND_n hNBtail_n
  have hH : ∀ i : Fin L, (h i).natDegree ≤ Hmax := natDegree_le_shiftMaxPolyDegK h
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  let X := ε * Real.log (n : ℝ) / (16 * (L : ℝ) * Real.log 2)
  have h2d_le_X : ((2 ^ d : ℕ) : ℝ) ≤ X := hpow
  have hll_le_logn : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hlogn_pos]
  have hlog_sq_le : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_gt1]
  have hnrpow_ge1 : ∀ α : ℝ, 0 ≤ α → (1 : ℝ) ≤ (n : ℝ) ^ α := fun α hα =>
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hα
  have hnrpow_half : (n : ℝ) ^ ((1 / 2 : ℝ) * ε) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith only [hε10])
  have hnrpow_eps : (n : ℝ) ^ ε ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith only [hε10])
  have hsqrt_sq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hsqrt_le_n : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
    conv_rhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  -- Super-polynomial cutoff `Kcut`
  set Kcut : ℕ := Nat.ceil (4 / Real.log 2 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) + 1
  have hKcut_ge : 4 / Real.log 2 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (Kcut : ℝ) := by
    have h1 : 4 / Real.log 2 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        (Nat.ceil (4 / Real.log 2 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) : ℝ) := Nat.le_ceil _
    dsimp only [Kcut]; push_cast; linarith
  have hKcut_le_sq : (Kcut : ℝ) ≤ C_K * (Real.log (n : ℝ)) ^ 2 := by
    have h1 : (Nat.ceil (4 / Real.log 2 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) : ℝ) <
        4 / Real.log 2 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : 4 / Real.log 2 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (4 / Real.log 2) * (Real.log (n : ℝ)) ^ 2 := by
      rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hll_le_logn hlogn_pos.le) (by positivity)
    have h1sq : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_gt1]
    dsimp only [Kcut, C_K]; push_cast; linarith only [h1, h2, h1sq]
  have h32Kcut : 32 * Kcut ≤ n := by
    have hR : 32 * (Kcut : ℝ) ≤ (n : ℝ) := by
      have hCB : 32 * C_K ≤ C_B := by
        dsimp only [C_B]
        linarith only [show (0 : ℝ) ≤ 128 * (L : ℝ) * (4 + 4 * (qK K : ℝ) + 3 * C_K) + 40000 * (1 / Real.log 2 + 2) + 32 * C_K + 8 * (L : ℝ) * C_K + 200 by positivity]
      calc 32 * (Kcut : ℝ) ≤ (32 * C_K) * (Real.log (n : ℝ)) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hKcut_le_sq (by norm_num : (0 : ℝ) ≤ 32); linarith only [this]
        _ ≤ C_B * (Real.log (n : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hCB (sq_nonneg _)
        _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := hNB_n
        _ ≤ (n : ℝ) := hsqrt_le_n
    exact_mod_cast hR
  -- Optimal depth `d` (independent of `δ`!)
  set K_top := L * 2 ^ (d - 1)
  set A := 2 * d * 2 ^ (d - 1)
  set E_A := vdcExpThreshold (4 * K_top) A
  have hEA_le_rpow : (E_A : ℝ) ≤ 16 * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) := by
    have h1 : (E_A : ℝ) ≤ (2 : ℝ) ^ (7 * L * 2 ^ d + 4) := by exact_mod_cast vdcExpThreshold_le_two_pow_34 hL hd1
    have h2 : (2 : ℝ) ^ (7 * L * 2 ^ d + 4) = 16 * Real.exp ((7 * (L : ℝ) * ((2 ^ d : ℕ) : ℝ)) * Real.log 2) := by
      rw [pow_add, show (2 : ℝ) ^ 4 = 16 by norm_num, mul_comm _ (16 : ℝ)]; congr 1
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]; congr 1; push_cast; ring
    have h3 : 7 * (L : ℝ) * ((2 ^ d : ℕ) : ℝ) * Real.log 2 ≤ (7 / 16 : ℝ) * ε * Real.log (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h2d_le_X (by positivity : (0 : ℝ) ≤ 7 * (L : ℝ) * Real.log 2)
      have hsimp : 7 * (L : ℝ) * Real.log 2 * X = (7 / 16 : ℝ) * ε * Real.log (n : ℝ) := by
        dsimp only [X]; field_simp [hlog2_pos.ne', (by positivity : (L : ℝ) ≠ 0)]
      linarith only [hmul, hsimp]
    rw [h2] at h1
    calc (E_A : ℝ) ≤ 16 * Real.exp ((7 / 16 : ℝ) * ε * Real.log (n : ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) (by norm_num))
      _ = 16 * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
  have hKtop_le_log : (K_top : ℝ) ≤ (L : ℝ) * Real.log (n : ℝ) := by
    have h1 : (K_top : ℝ) ≤ (L : ℝ) * ((2 ^ d : ℕ) : ℝ) := by
      dsimp only [K_top]; push_cast
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : d - 1 ≤ d)) (Nat.cast_nonneg _)
    have h2 : X ≤ Real.log (n : ℝ) := by
      dsimp only [X]; rw [div_le_iff₀ (by positivity)]
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have hl2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h16 : (1 : ℝ) ≤ 16 * (L : ℝ) * Real.log 2 := by nlinarith only [hL1, hl2]
      nlinarith only [hε10, h16, hlogn_pos]
    exact h1.trans (mul_le_mul_of_nonneg_left (h2d_le_X.trans h2) (Nat.cast_nonneg _))
  have h8_le_neps : (8 : ℝ) ≤ (n : ℝ) ^ ε := by
    have h1 : Real.log 8 ≤ ε * Real.log (n : ℝ) := by linarith only [(div_le_iff₀ hεpos).mp hL3]
    rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
    calc (8 : ℝ) = Real.exp (Real.log 8) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (ε * Real.log (n : ℝ)) := Real.exp_le_exp.mpr h1
  -- Uniform Region A bound: `∀ δ < Kcut, |dilatedCorrK ... (n - 2 * δ)| ≤ 3 * n^{-(1-ε)*d}`!
  set boundA : ℕ → ℝ := fun _ => 3 * (n : ℝ) ^ (-(1 - ε) * (d : ℝ))
  have hRegA : ∀ (d_tup : Fin L → K[X]) (hcomp : isCompatibleTupleK h d_tup),
      (tupleLcmK d_tup).natDegree < Kcut →
      let D := tupleLcmK d_tup
      let δ := D.natDegree
      let r₀ := Classical.choose hcomp.2 %ₘ D ^ 2
      |dilatedCorrK (fun i => D /ₘ d_tup i) (fun i => (r₀ + h i) /ₘ (d_tup i) ^ 2) (n - 2 * δ)| ≤ boundA δ := by
    intro d_tup hcomp hδlt D δ r_res
    have hδlt' : δ < Kcut := hδlt
    set n' := n - 2 * δ
    have hn'ge : n / 2 ≤ n' := by dsimp only [n']; omega
    have h2n'_ge : n ≤ 2 * n' := by dsimp only [n']; omega
    have hn'le : n' ≤ n := Nat.sub_le n (2 * δ)
    have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (by omega : 0 < n')
    obtain ⟨hdc, hda, hc_props, ha_deg, _⟩ := dilated_tuple_props hinj hcomp.1 (Classical.choose_spec hcomp.2)
    set r₀ := r0Target d L Hmax (decide (Even n'))
    set j₀ := 2 * E_A * (Nat.log 2 n' + 1) + 16 * (3 * (4 * K_top) + 3) + 2 * r₀ + δ + Hmax + 10
    have hr0_le_log : (r₀ : ℝ) ≤ 4 * (Real.log (n : ℝ) / Real.log 2 + 2) + (Hmax : ℝ) + 12 := by
      have h1 := r0Target_le_base_add_one d L Hmax (decide (Even n'))
      have hdL_le : d * L + 1 ≤ n := by
        have h1' : (d : ℝ) * (L : ℝ) ≤ (L : ℝ) * ((2 ^ d : ℕ) : ℝ) := by
          have hle : (d : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
          have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L; nlinarith only [hle, hL0]
        have h2' : (L : ℝ) * X ≤ Real.log (n : ℝ) := by
          dsimp only [X]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          have hl2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          have h1 : ε * Real.log (n : ℝ) ≤ 16 * Real.log 2 * Real.log (n : ℝ) := by nlinarith only [hε10, hl2, hlogn_pos]
          linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L)]
        have h3' : Real.log (n : ℝ) + 1 ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
        have h4' : (L : ℝ) * ((2 ^ d : ℕ) : ℝ) ≤ (L : ℝ) * X := mul_le_mul_of_nonneg_left h2d_le_X (Nat.cast_nonneg _)
        have h5' : ((d * L + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
        exact_mod_cast h5'
      have hlog_dL : Nat.log 2 (d * L + 1) ≤ Nat.log 2 n := Nat.log_mono_right hdL_le
      have h1R : (r₀ : ℝ) ≤ 4 * (((Nat.log 2 n : ℕ) : ℝ) + 1) + (Hmax : ℝ) + 11 := by
        exact_mod_cast (show r₀ ≤ 4 * (Nat.log 2 n + 1) + Hmax + 11 by omega)
      linarith [nat_log2_le_real_log_34 (n := n) (by omega)]
    have hδ_le_sq : (δ : ℝ) ≤ C_K * (Real.log (n : ℝ)) ^ 2 :=
      le_trans (by exact_mod_cast le_of_lt hδlt) hKcut_le_sq
    have hj0_le_rpow : ((r₀ + δ + j₀ + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) * ε) := by
      have hnl : ((Nat.log 2 n' : ℕ) : ℝ) + 1 ≤ (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by
        have h1 : ((Nat.log 2 n' : ℕ) : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := by exact_mod_cast Nat.log_mono_right hn'le
        have hnat := nat_log2_le_real_log_34 (n := n) (by omega)
        rw [show Real.log (n : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (n : ℝ) by ring] at hnat
        linarith only [h1, hnat, hlogn_gt1]
      have hpart1 : 2 * (E_A : ℝ) * (((Nat.log 2 n' : ℕ) : ℝ) + 1) ≤
          (32 * (1 / Real.log 2 + 2) * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) := by
        have hmul := mul_le_mul hEA_le_rpow hnl (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2)
        have hcoef : (0 : ℝ) ≤ 32 * (1 / Real.log 2 + 2) * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) := by positivity
        nlinarith only [h2, hlog_sq_le, hcoef]
      have hpart2 : (16 * (3 * (4 * (K_top : ℝ)) + 3) + 3 * (r₀ : ℝ) + 2 * (δ : ℝ) + (Hmax : ℝ) + 11) ≤
          (200 * (L : ℝ) + 20 * (Hmax : ℝ) + 4 * C_K + 400) * (Real.log (n : ℝ)) ^ 2 := by
        have hl2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
        have hr0' : (r₀ : ℝ) ≤ 12 * Real.log (n : ℝ) + (Hmax : ℝ) + 20 := by
          have h1 : Real.log (n : ℝ) / Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
            rw [div_le_iff₀ hlog2_pos]; nlinarith only [hl2, hlogn_pos]
          linarith only [hr0_le_log, h1, hlogn_pos]
        have h1sq : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_gt1]
        have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
        have hH0 : (0 : ℝ) ≤ (Hmax : ℝ) := Nat.cast_nonneg Hmax
        have hCK0 : (0 : ℝ) ≤ C_K := by positivity
        have hsq0 : (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
        nlinarith only [hKtop_le_log, hr0', hδ_le_sq, hlog_sq_le, h1sq, hL0, hH0, hCK0, hsq0]
      have hpart2' : (16 * (3 * (4 * (K_top : ℝ)) + 3) + 3 * (r₀ : ℝ) + 2 * (δ : ℝ) + (Hmax : ℝ) + 11) ≤
          ((200 * (L : ℝ) + 20 * (Hmax : ℝ) + 4 * C_K + 400) * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) :=
        le_trans hpart2 (le_mul_of_one_le_right (by positivity) (hnrpow_ge1 _ (by positivity)))
      have hsum_nat : ((r₀ + δ + j₀ + 1 : ℕ) : ℝ) =
          2 * (E_A : ℝ) * (((Nat.log 2 n' : ℕ) : ℝ) + 1) +
            (16 * (3 * (4 * (K_top : ℝ)) + 3) + 3 * (r₀ : ℝ) + 2 * (δ : ℝ) + (Hmax : ℝ) + 11) := by
        dsimp only [j₀]; push_cast; ring
      rw [hsum_nat]
      calc _ ≤ (C_A * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) := by
            dsimp only [C_A]; linarith only [hpart1, hpart2']
        _ ≤ (n : ℝ) ^ (ε / 16) * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) := mul_le_mul_of_nonneg_right hNA_n (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ ((1 / 2 : ℝ) * ε) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hj0_rpow : (j₀ : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) * ε) :=
      le_trans (by exact_mod_cast (by omega : j₀ ≤ r₀ + δ + j₀ + 1)) hj0_le_rpow
    have h16d : 16 * d ≤ n' := by
      have hR : 32 * (d : ℝ) ≤ (n : ℝ) := by
        have hCB : (32 : ℝ) ≤ C_B := by dsimp only [C_B]; linarith only [show (0 : ℝ) ≤ 128 * (L : ℝ) * (4 + 4 * (qK K : ℝ) + 3 * C_K) + 40000 * (1 / Real.log 2 + 2) + 64 * C_K + 8 * (L : ℝ) * C_K + 168 by positivity]
        have h1 : 32 * Real.log (n : ℝ) ≤ C_B * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hCB, hlogn_gt1]
        linarith only [hd_le_logn, h1, hNB_n, hsqrt_le_n]
      have hnat : 32 * d ≤ n := by exact_mod_cast hR
      omega
    have h16r0 : 16 * r₀ ≤ n' := by
      have hR : 32 * (r₀ : ℝ) ≤ (n : ℝ) := by
        have hl2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
        have hr0' : (r₀ : ℝ) ≤ 12 * Real.log (n : ℝ) + (Hmax : ℝ) + 20 := by
          have h1 : Real.log (n : ℝ) / Real.log 2 ≤ 2 * Real.log (n : ℝ) := by rw [div_le_iff₀ hlog2_pos]; nlinarith only [hl2, hlogn_pos]
          linarith only [hr0_le_log, h1, hlogn_pos]
        have h1 : 32 * (r₀ : ℝ) ≤ 200 * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hr0', hL4, hlogn_gt1]
        have h2 : (200 : ℝ) ≤ C_B := by dsimp only [C_B]; linarith only [show (0 : ℝ) ≤ 128 * (L : ℝ) * (4 + 4 * (qK K : ℝ) + 3 * C_K) + 40000 * (1 / Real.log 2 + 2) + 64 * C_K + 8 * (L : ℝ) * C_K by positivity]
        have hsq0 : (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
        nlinarith only [h1, h2, hNB_n, hsqrt_le_n, hsq0]
      have hnat : 32 * r₀ ≤ n := by exact_mod_cast hR
      omega
    have h32dj0 : 32 * d * j₀ ≤ n' := by
      have hR : 64 * (d : ℝ) * (j₀ : ℝ) ≤ (n : ℝ) := calc
        _ ≤ (64 * Real.log (n : ℝ)) * (n : ℝ) ^ ((1 / 2 : ℝ) * ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd_le_logn (by norm_num)) hj0_rpow (Nat.cast_nonneg _) (by positivity)
        _ ≤ (C_B * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul (by
            have hCB : (64 : ℝ) ≤ C_B := by dsimp only [C_B]; linarith only [show (0 : ℝ) ≤ 128 * (L : ℝ) * (4 + 4 * (qK K : ℝ) + 3 * C_K) + 40000 * (1 / Real.log 2 + 2) + 64 * C_K + 8 * (L : ℝ) * C_K + 136 by positivity]
            exact mul_le_mul hCB hlog_sq_le hlogn_pos.le (by positivity)) hnrpow_half (Real.rpow_nonneg hn_pos.le _) (by positivity)
        _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hNB_n (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) := hsqrt_sq
      have hnat : 64 * d * j₀ ≤ n := by exact_mod_cast hR
      rw [show 64 * d * j₀ = 2 * (32 * d * j₀) by ring] at hnat
      omega
    have h32R : 32 * K_top * (4 * j₀ + 4 * qK K * j₀ ^ 2 + 3 * δ) ≤ n' := by
      have hj0sq : (j₀ : ℝ) ^ 2 ≤ (n : ℝ) ^ ε := by
        calc (j₀ : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((1 / 2 : ℝ) * ε)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hj0_rpow 2
          _ = (n : ℝ) ^ ε := by rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hn_pos.le]; congr 1; push_cast; ring
      have hδ_neps : (δ : ℝ) ≤ C_K * (n : ℝ) ^ ε := by
        have h1 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ ε := by
          have hCB1 : (1 : ℝ) ≤ C_A := by dsimp only [C_A]; linarith only [show (0 : ℝ) ≤ 32 * (1 / Real.log 2 + 2) + 200 * (L : ℝ) + 20 * (Hmax : ℝ) + 4 * C_K + 399 by positivity]
          calc (Real.log (n : ℝ)) ^ 2 ≤ C_A * (Real.log (n : ℝ)) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hCB1
            _ ≤ (n : ℝ) ^ (ε / 16) := hNA_n
            _ ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith only [hεpos])
        exact hδ_le_sq.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      have hR : 64 * (K_top : ℝ) * (4 * (j₀ : ℝ) + 4 * (qK K : ℝ) * (j₀ : ℝ) ^ 2 + 3 * (δ : ℝ)) ≤ (n : ℝ) := calc
        _ ≤ 64 * ((L : ℝ) * Real.log (n : ℝ)) * ((4 + 4 * (qK K : ℝ) + 3 * C_K) * (n : ℝ) ^ ε) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hKtop_le_log (by norm_num)) ?_ (by positivity) (by positivity)
          have hj01 : (j₀ : ℝ) ≤ (n : ℝ) ^ ε :=
            hj0_rpow.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith only [hεpos]))
          have hq0 : (0 : ℝ) ≤ (qK K : ℝ) := by positivity
          nlinarith only [hj01, hj0sq, hδ_neps, hq0]
        _ = (64 * (L : ℝ) * (4 + 4 * (qK K : ℝ) + 3 * C_K) * Real.log (n : ℝ)) * (n : ℝ) ^ ε := by ring
        _ ≤ (C_B * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul (by
            have hCB : 64 * (L : ℝ) * (4 + 4 * (qK K : ℝ) + 3 * C_K) ≤ C_B := by
              dsimp only [C_B]; linarith only [show (0 : ℝ) ≤ 64 * (L : ℝ) * (4 + 4 * (qK K : ℝ) + 3 * C_K) + 40000 * (1 / Real.log 2 + 2) + 64 * C_K + 8 * (L : ℝ) * C_K + 200 by positivity]
            exact mul_le_mul hCB hlog_sq_le hlogn_pos.le (by positivity)) hnrpow_eps (Real.rpow_nonneg hn_pos.le _) (by positivity)
        _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hNB_n (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) := hsqrt_sq
      have hnat : 64 * K_top * (4 * j₀ + 4 * qK K * j₀ ^ 2 + 3 * δ) ≤ n := by exact_mod_cast hR
      rw [show 64 * K_top * (4 * j₀ + 4 * qK K * j₀ ^ 2 + 3 * δ) =
        2 * (32 * K_top * (4 * j₀ + 4 * qK K * j₀ ^ 2 + 3 * δ)) by ring] at hnat
      omega
    have h1024E : 1024 * E_A * (Nat.log 2 n' + 1) ≤ n' := by
      have hnl : ((Nat.log 2 n' : ℕ) : ℝ) + 1 ≤ (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by
        have h1 : ((Nat.log 2 n' : ℕ) : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := by exact_mod_cast Nat.log_mono_right hn'le
        have hnat := nat_log2_le_real_log_34 (n := n) (by omega)
        rw [show Real.log (n : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (n : ℝ) by ring] at hnat
        linarith only [h1, hnat, hlogn_gt1]
      have hR : 2048 * (E_A : ℝ) * (((Nat.log 2 n' : ℕ) : ℝ) + 1) ≤ (n : ℝ) := calc
        _ ≤ 2048 * (16 * (n : ℝ) ^ ((7 / 16 : ℝ) * ε)) * ((1 / Real.log 2 + 2) * Real.log (n : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hEA_le_rpow (by norm_num)) hnl (by positivity) (by positivity)
        _ = (32768 * (1 / Real.log 2 + 2) * Real.log (n : ℝ)) * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) := by ring
        _ ≤ (C_B * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul (by
            have hCB : 32768 * (1 / Real.log 2 + 2) ≤ C_B := by
              dsimp only [C_B]; linarith only [show (0 : ℝ) ≤ 128 * (L : ℝ) * (4 + 4 * (qK K : ℝ) + 3 * C_K) + 7232 * (1 / Real.log 2 + 2) + 64 * C_K + 8 * (L : ℝ) * C_K + 200 by positivity]
            exact mul_le_mul hCB hlog_sq_le hlogn_pos.le (by positivity))
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith only [hε10]))
            (Real.rpow_nonneg hn_pos.le _) (by positivity)
        _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hNB_n (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) := hsqrt_sq
      have hnat : 2048 * E_A * (Nat.log 2 n' + 1) ≤ n := by exact_mod_cast hR
      rw [show 2048 * E_A * (Nat.log 2 n' + 1) = 2 * (1024 * E_A * (Nat.log 2 n' + 1)) by ring] at hnat
      omega
    have hδ_lcm : (lcmModK d_tup).natDegree = δ := rfl
    have hclean := abs_dilatedCorrK_le_clean (K := K) (j₀ := j₀) hL hd1
      h d_tup (fun i => D /ₘ d_tup i) (fun i => (r_res + h i) /ₘ (d_tup i) ^ 2)
      hinj Hmax hH (lcmModK_monic d_tup) rfl hdc hda (fun i => (hc_props i).1) (fun i => (hc_props i).2) ha_deg
      (by omega) h16d (by rw [hδ_lcm]; omega) h16r0
      (by exact le_rfl)
      h32dj0 h32R h1024E
    have hinv_n'_le : (1 : ℝ) / (n' : ℝ) ≤ 2 / (n : ℝ) := by
      rw [div_le_div_iff₀ hn'_pos hn_pos, one_mul]; exact_mod_cast h2n'_ge
    have hbd1 : ((d : ℝ) * (2 : ℝ) ^ (24 * L + 11) + 25 * (d : ℝ) * (L : ℝ)) * (4 / (n' : ℝ)) ^ (2 * d) ≤
        (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) := by
      have hpref : (d : ℝ) * (2 : ℝ) ^ (24 * L + 11) + 25 * (d : ℝ) * (L : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        have hCD : (2 : ℝ) ^ (24 * L + 11) + 25 * (L : ℝ) ≤ C_D := by
          dsimp only [C_D]; have hp : (2 : ℝ) ^ (24 * L + 11) ≤ (2 : ℝ) ^ (24 * L + 12) := pow_le_pow_right₀ (by norm_num) (by omega); linarith only [hp]
        calc _ = ((2 : ℝ) ^ (24 * L + 11) + 25 * (L : ℝ)) * (d : ℝ) := by ring
          _ ≤ C_D * (Real.log (n : ℝ)) ^ 2 := mul_le_mul hCD (hd_le_logn.trans hlog_sq_le) (Nat.cast_nonneg d) (by positivity)
          _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := hND_n
      have h4n' : 4 / (n' : ℝ) ≤ 8 / (n : ℝ) := by
        rw [show (4 : ℝ) / (n' : ℝ) = 4 * (1 / (n' : ℝ)) by ring, show (8 : ℝ) / (n : ℝ) = 4 * (2 / (n : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left hinv_n'_le (by norm_num)
      have h2d_eq : (4 / (n' : ℝ)) ^ (2 * d) ≤ (n : ℝ) ^ (-2 * (1 - ε) * (d : ℝ)) := by
        calc (4 / (n' : ℝ)) ^ (2 * d) ≤ (8 / (n : ℝ)) ^ (2 * d) := pow_le_pow_left₀ (by positivity) h4n' (2 * d)
          _ = (8 : ℝ) ^ (2 * d) / (n : ℝ) ^ (2 * d) := div_pow _ _ _
          _ ≤ ((n : ℝ) ^ ε) ^ (2 * d) / (n : ℝ) ^ (2 * d) :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h8_le_neps (2 * d)) (pow_nonneg hn_pos.le _)
          _ = (n : ℝ) ^ (-2 * (1 - ε) * (d : ℝ)) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ ε), ← Real.rpow_mul hn_pos.le,
                ← Real.rpow_natCast (n : ℝ) (2 * d), ← Real.rpow_sub hn_pos]; congr 1; push_cast; ring
      have hexp_le : (1 / 2 : ℝ) + (-2 * (1 - ε) * (d : ℝ)) ≤ -(1 - ε) * (d : ℝ) := by
        have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        nlinarith only [hε10, hd1R]
      calc _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-2 * (1 - ε) * (d : ℝ)) :=
            mul_le_mul hpref h2d_eq (by positivity) (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ ((1 / 2 : ℝ) + (-2 * (1 - ε) * (d : ℝ))) := (Real.rpow_add hn_pos _ _).symm
        _ ≤ (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hexp_le
    set jMin := Nat.log 2 (2 * d) + 1
    set B_det := d ^ 3 * L ^ 3 * (5 * r₀ + Hmax + 1)
    set T_det := max jMin (Nat.log 2 (B_det + 1) + 1)
    have hTdet_le : (T_det : ℝ) ≤ (10 + (L : ℝ) + (Hmax : ℝ)) * (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by
      have hjM : (jMin : ℝ) ≤ (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by
        have h1 : 2 * d ≤ n := by omega
        have h2 : Nat.log 2 (2 * d) ≤ Nat.log 2 n := Nat.log_mono_right h1
        have h3 : ((Nat.log 2 n : ℕ) : ℝ) + 1 ≤ (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by
          have hnat := nat_log2_le_real_log_34 (n := n) (by omega)
          rw [show Real.log (n : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (n : ℝ) by ring] at hnat
          linarith only [hnat, hlogn_gt1]
        dsimp only [jMin]; exact le_trans (by exact_mod_cast (by omega : Nat.log 2 (2 * d) + 1 ≤ Nat.log 2 n + 1)) h3
      have hlogB : ((Nat.log 2 (B_det + 1) + 1 : ℕ) : ℝ) ≤
          (10 + (L : ℝ) + (Hmax : ℝ)) * (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by
        have hB_le : B_det + 1 ≤ n ^ (7 + L + Hmax) := by
          have hd_n : d ≤ n := by omega
          have hL_n : L ≤ n := by
            have hl2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
            have hL_le : (L : ℝ) ≤ 32 * (L : ℝ) * Real.log 2 / ε := by
              rw [le_div_iff₀ hεpos]; have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L; nlinarith only [hL0, hl2, hε10]
            have hLnR : (L : ℝ) ≤ (n : ℝ) := hL_le.trans (hL1.trans (by linarith only [Real.log_le_sub_one_of_pos hn_pos]))
            exact_mod_cast hLnR
          have hHlt_r0 : Hmax < r₀ := Hmax_lt_r0Target d L Hmax (decide (Even n'))
          have h1 : d ^ 3 * L ^ 3 * (5 * r₀ + Hmax + 1) + 1 ≤ n ^ 3 * n ^ 3 * n := by
            have ha : d ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hd_n 3
            have hb : L ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hL_n 3
            have hc : 5 * r₀ + Hmax + 1 < n := by omega
            have hmul : d ^ 3 * L ^ 3 * (5 * r₀ + Hmax + 1) < n ^ 3 * n ^ 3 * n :=
              Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hb)) (Nat.mul_lt_mul_of_pos_left hc (by positivity))
            omega
          rw [show n ^ 3 * n ^ 3 * n = n ^ 7 by ring] at h1
          exact h1.trans (Nat.pow_le_pow_right (by omega) (by omega))
        have hlog1 : ((Nat.log 2 (B_det + 1) : ℕ) : ℝ) ≤ (7 + (L : ℝ) + (Hmax : ℝ)) * (Real.log (n : ℝ) / Real.log 2) := by
          have h1 := nat_log2_le_real_log_34 (n := B_det + 1) (by omega)
          have h2 : Real.log ((B_det + 1 : ℕ) : ℝ) ≤ Real.log ((n ^ (7 + L + Hmax) : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast hB_le)
          rw [Nat.cast_pow, Real.log_pow] at h2
          have h3 : Real.log ((B_det + 1 : ℕ) : ℝ) / Real.log 2 ≤ ((7 + L + Hmax : ℕ) : ℝ) * (Real.log (n : ℝ) / Real.log 2) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h2 hlog2_pos.le
          push_cast at h1 h3; linarith only [h1, h3]
        push_cast
        have heq : Real.log (n : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (n : ℝ) := by ring
        have hinv0 : (0 : ℝ) ≤ 1 / Real.log 2 := by positivity
        have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
        have hH0 : (0 : ℝ) ≤ (Hmax : ℝ) := Nat.cast_nonneg Hmax
        nlinarith only [hlog1, heq, hlogn_gt1, hinv0, hL0, hH0]
      dsimp only [T_det]; push_cast at hlogB ⊢
      have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      have hH0 : (0 : ℝ) ≤ (Hmax : ℝ) := Nat.cast_nonneg Hmax
      have hterm0 : (0 : ℝ) ≤ (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by positivity
      exact max_le (hjM.trans (by nlinarith only [hL0, hH0, hterm0])) hlogB
    have hbd2 : 2 * (16 * Real.exp 11 * (L : ℝ) * (d : ℝ) * (T_det : ℝ) *
          ((δ + 1 : ℕ) : ℝ) * ((r₀ + δ + j₀ + 1 : ℕ) : ℝ) / (n' : ℝ)) ^ d ≤
        2 * (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) := by
      have hnum : 32 * Real.exp 11 * (L : ℝ) * (d : ℝ) * (T_det : ℝ) *
          ((δ + 1 : ℕ) : ℝ) * ((r₀ + δ + j₀ + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ε := by
        have hδ1_sq : ((δ + 1 : ℕ) : ℝ) ≤ (C_K + 2) * (Real.log (n : ℝ)) ^ 2 := by
          push_cast; have h1sq : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_gt1]
          linarith only [hδ_le_sq, h1sq]
        have hpref : 32 * Real.exp 11 * (L : ℝ) * (d : ℝ) * (T_det : ℝ) * ((δ + 1 : ℕ) : ℝ) ≤
            C_C * (Real.log (n : ℝ)) ^ 5 := by
          have h1 : (d : ℝ) * (T_det : ℝ) ≤ (10 + (L : ℝ) + (Hmax : ℝ)) * (1 / Real.log 2 + 2) * (Real.log (n : ℝ)) ^ 2 := by
            have := mul_le_mul hd_le_logn hTdet_le (Nat.cast_nonneg _) hlogn_pos.le; linarith only [this]
          have h2 : ((d : ℝ) * (T_det : ℝ)) * ((δ + 1 : ℕ) : ℝ) ≤
              (10 + (L : ℝ) + (Hmax : ℝ)) * (1 / Real.log 2 + 2) * (C_K + 2) * (Real.log (n : ℝ)) ^ 4 := by
            have := mul_le_mul h1 hδ1_sq (Nat.cast_nonneg _) (by positivity)
            linarith only [this]
          have h45 : (Real.log (n : ℝ)) ^ 4 ≤ (Real.log (n : ℝ)) ^ 5 := by
            have : (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ 4 := by positivity
            rw [pow_succ]; nlinarith only [hlogn_gt1, this]
          have h1le : (1 : ℝ) ≤ 1 / Real.log 2 + 2 := by linarith only [show (0 : ℝ) ≤ 1 / Real.log 2 by positivity]
          have hCC : 32 * Real.exp 11 * (L : ℝ) * (10 + (L : ℝ) + (Hmax : ℝ)) * (1 / Real.log 2 + 2) * (C_K + 2) ≤ C_C := by
            dsimp only [C_C]
            have hsq_ge : (1 / Real.log 2 + 2) ≤ (1 / Real.log 2 + 2) ^ 2 := by nlinarith only [h1le]
            have hm := mul_le_mul_of_nonneg_left hsq_ge
              (by positivity : (0 : ℝ) ≤ 32 * Real.exp 11 * (L : ℝ) * (10 + (L : ℝ) + (Hmax : ℝ)) * (C_K + 2))
            have hp : (0 : ℝ) ≤ 96 * Real.exp 11 * (L : ℝ) * (10 + (L : ℝ) + (Hmax : ℝ)) * (1 / Real.log 2 + 2) ^ 2 * (C_K + 2) := by positivity
            linarith only [hm, hp]
          calc 32 * Real.exp 11 * (L : ℝ) * (d : ℝ) * (T_det : ℝ) * ((δ + 1 : ℕ) : ℝ)
              = 32 * Real.exp 11 * (L : ℝ) * (((d : ℝ) * (T_det : ℝ)) * ((δ + 1 : ℕ) : ℝ)) := by ring
            _ ≤ (32 * Real.exp 11 * (L : ℝ) * (10 + (L : ℝ) + (Hmax : ℝ)) * (1 / Real.log 2 + 2) * (C_K + 2)) * (Real.log (n : ℝ)) ^ 4 := by
                have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 32 * Real.exp 11 * (L : ℝ)); linarith only [this]
            _ ≤ C_C * (Real.log (n : ℝ)) ^ 5 := mul_le_mul hCC h45 (by positivity) (by positivity)
        calc _ ≤ (C_C * (Real.log (n : ℝ)) ^ 5) * (n : ℝ) ^ ((1 / 2 : ℝ) * ε) :=
              mul_le_mul hpref hj0_le_rpow (Nat.cast_nonneg _) (by positivity)
          _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ ((1 / 2 : ℝ) * ε) := mul_le_mul_of_nonneg_right hNC_n (Real.rpow_nonneg hn_pos.le _)
          _ = (n : ℝ) ^ ε := by rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hbase : 16 * Real.exp 11 * (L : ℝ) * (d : ℝ) * (T_det : ℝ) *
          ((δ + 1 : ℕ) : ℝ) * ((r₀ + δ + j₀ + 1 : ℕ) : ℝ) / (n' : ℝ) ≤ (n : ℝ) ^ (-(1 - ε)) := by
        calc _ = (16 * Real.exp 11 * (L : ℝ) * (d : ℝ) * (T_det : ℝ) *
                ((δ + 1 : ℕ) : ℝ) * ((r₀ + δ + j₀ + 1 : ℕ) : ℝ)) * (1 / (n' : ℝ)) := by ring
          _ ≤ (16 * Real.exp 11 * (L : ℝ) * (d : ℝ) * (T_det : ℝ) *
                ((δ + 1 : ℕ) : ℝ) * ((r₀ + δ + j₀ + 1 : ℕ) : ℝ)) * (2 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hinv_n'_le (by positivity)
          _ = (32 * Real.exp 11 * (L : ℝ) * (d : ℝ) * (T_det : ℝ) *
                ((δ + 1 : ℕ) : ℝ) * ((r₀ + δ + j₀ + 1 : ℕ) : ℝ)) / (n : ℝ) := by ring
          _ ≤ (n : ℝ) ^ ε / (n : ℝ) := div_le_div_of_nonneg_right hnum hn_pos.le
          _ = (n : ℝ) ^ (-(1 - ε)) := by
              rw [show (n : ℝ) ^ ε / (n : ℝ) = (n : ℝ) ^ ε / (n : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
                ← Real.rpow_sub hn_pos]; congr 1; ring
      calc _ ≤ 2 * ((n : ℝ) ^ (-(1 - ε))) ^ d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase d) (by norm_num)
        _ = 2 * (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) := by rw [← Real.rpow_natCast ((n : ℝ) ^ _) d, ← Real.rpow_mul hn_pos.le]
    calc _ ≤ (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) + 2 * (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) := hclean.trans (add_le_add hbd1 hbd2)
      _ = boundA δ := by dsimp only [boundA]; ring
  -- Apply `liouville_three_region_bound`!
  have h3reg := liouville_three_region_bound hL h hinj
    (by dsimp only [Hmax] at *; omega)
    (by omega) boundA (fun _ => by dsimp only [boundA]; positivity) hRegA
  -- Region A bound
  have hA_bd : (qK K : ℝ) ^ B * (∑ δ ∈ Finset.range Kcut,
      (((δ + B + 1) ^ L : ℕ) : ℝ) * (1 / (qK K : ℝ)) ^ δ * boundA δ) ≤
      C_regA * Real.exp t := by
    have hinv_le : (1 / (qK K : ℝ)) ≤ (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) (qK_cast_ge_two (K := K))
    have hsum_le : (∑ δ ∈ Finset.range Kcut, (((δ + B + 1) ^ L : ℕ) : ℝ) * (1 / (qK K : ℝ)) ^ δ) ≤
        ((B + 1 : ℕ) : ℝ) ^ L * A_L := by
      calc _ ≤ ∑ δ ∈ Finset.range Kcut, ((B + 1 : ℕ) : ℝ) ^ L * (((δ + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ δ) :=
            Finset.sum_le_sum (fun δ _ => by
              have hδB : δ + B + 1 ≤ (B + 1) * (δ + 1) := by nlinarith
              have h1 : (((δ + B + 1) ^ L : ℕ) : ℝ) ≤ ((B + 1 : ℕ) : ℝ) ^ L * ((δ + 1 : ℕ) : ℝ) ^ L := by
                push_cast; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hδB) L
              have h2 : (1 / (qK K : ℝ)) ^ δ ≤ (1 / 2 : ℝ) ^ δ := pow_le_pow_left₀ (by positivity) hinv_le δ
              exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring))
        _ = ((B + 1 : ℕ) : ℝ) ^ L * ∑ δ ∈ Finset.range Kcut, ((δ + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ δ := (Finset.mul_sum _ _ _).symm
        _ ≤ ((B + 1 : ℕ) : ℝ) ^ L * A_L := mul_le_mul_of_nonneg_left (hAL Kcut) (by positivity)
    rw [← Finset.sum_mul]
    calc _ ≤ (qK K : ℝ) ^ B * (((B + 1 : ℕ) : ℝ) ^ L * A_L * (3 * (n : ℝ) ^ (-(1 - ε) * (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_le (by positivity)) (by positivity)
      _ = C_regA * (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) := by dsimp only [C_regA]; ring
      _ ≤ C_regA * Real.exp t :=
          mul_le_mul_of_nonneg_left hexp_final (by positivity)
  -- Shared super-exponential bound `(1 / 2) ^ Kcut ≤ exp(-4 * log n * log(log n))`
  have hhalf_Kcut : (1 / 2 : ℝ) ^ Kcut ≤ Real.exp (-4 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    have h1 : (1 / 2 : ℝ) ^ Kcut = Real.exp (-(Kcut : ℝ) * Real.log 2) := by
      rw [one_div_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), one_div, ← Real.exp_neg]
      congr 1; ring
    rw [h1]; refine Real.exp_le_exp.mpr ?_
    have hm := mul_le_mul_of_nonneg_right hKcut_ge hlog2_pos.le
    have hsimp : 4 / Real.log 2 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) * Real.log 2 =
        4 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by field_simp [hlog2_pos.ne']
    linarith only [hm, hsimp]
  -- Region B bound: `≤ exp(-c * log n * log(log n))`
  have hB_bd : (qK K : ℝ) ^ B * (∑ δ ∈ (Finset.range (n / 2 + 1)).filter (fun δ => Kcut ≤ δ),
      (((δ + B + 1) ^ L : ℕ) : ℝ) * (1 / (qK K : ℝ)) ^ δ) ≤
      Real.exp t := by
    have hregB := regionB_general_tail_le (K := K) (L := L) (B := B) (Kcut := Kcut) (N := n / 2 + 1) hAL
    have hpoly_le : (qK K : ℝ) ^ B * ((Kcut + B + 1 : ℕ) : ℝ) ^ L * A_L ≤ (n : ℝ) := by
      have hlin : ((Kcut + B + 1 : ℕ) : ℝ) ≤ (C_K + ((B + 2 : ℕ) : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by
        push_cast; have h1sq : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_gt1]
        have hB2 : ((B : ℝ) + 1) ≤ ((B : ℝ) + 2) * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [h1sq, Nat.cast_nonneg (α := ℝ) B]
        linarith only [hKcut_le_sq, hB2]
      have hpowL : ((Kcut + B + 1 : ℕ) : ℝ) ^ L ≤ (C_K + ((B + 2 : ℕ) : ℝ)) ^ L * (Real.log (n : ℝ)) ^ (2 * L) := by
        calc _ ≤ ((C_K + ((B + 2 : ℕ) : ℝ)) * (Real.log (n : ℝ)) ^ 2) ^ L := pow_le_pow_left₀ (Nat.cast_nonneg _) hlin L
          _ = (C_K + ((B + 2 : ℕ) : ℝ)) ^ L * (Real.log (n : ℝ)) ^ (2 * L) := by rw [mul_pow, ← pow_mul]
      calc _ ≤ (qK K : ℝ) ^ B * ((C_K + ((B + 2 : ℕ) : ℝ)) ^ L * (Real.log (n : ℝ)) ^ (2 * L)) * A_L :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowL (by positivity)) hAL_pos.le
        _ = C_Btail * (Real.log (n : ℝ)) ^ (2 * L) := by dsimp only [C_Btail]; push_cast; ring
        _ ≤ (n : ℝ) := hNBtail_n
    calc _ ≤ (qK K : ℝ) ^ B * (((Kcut + B + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ Kcut * A_L) :=
          mul_le_mul_of_nonneg_left hregB (by positivity)
      _ = ((qK K : ℝ) ^ B * ((Kcut + B + 1 : ℕ) : ℝ) ^ L * A_L) * (1 / 2 : ℝ) ^ Kcut := by ring
      _ ≤ (n : ℝ) * Real.exp (-4 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
          mul_le_mul hpoly_le hhalf_Kcut (by positivity) hn_pos.le
      _ = Real.exp (Real.log (n : ℝ) + (-4 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
          rw [Real.exp_add, Real.exp_log hn_pos]
      _ ≤ Real.exp t := by
          refine Real.exp_le_exp.mpr ?_
          have hll_prod : 2 * Real.log (n : ℝ) ≤ Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
            nlinarith only [hlogn_pos, hll_ge2]
          have hprod_pos : 0 < Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := mul_pos hlogn_pos hll_pos
          nlinarith only [hll_prod, hprod_pos, ht, hlogn_pos]
  -- Region C bound: `≤ exp(-c * log n * log(log n))`
  have hC_bd : (L : ℝ) * (1 / 2 : ℝ) ^ (n / (2 * L)) ≤
      Real.exp t := by
    have hK_le : Kcut + (Nat.log 2 L + 2) ≤ n / (2 * L) := by
      refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      have h1 : 2 * L * (Nat.log 2 L + 2) ≤ n / 2 := by
        have hle : 4 * L * (Nat.log 2 L + 2) ≤ 4 * L * (Nat.log 2 L + 4) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : 4 * L * (Nat.log 2 L + 2) ≤ n := by omega
        rw [show 4 * L * (Nat.log 2 L + 2) = 2 * (2 * L * (Nat.log 2 L + 2)) by ring] at h2
        omega
      have h2 : 2 * L * Kcut ≤ n / 2 := by
        have hR : 4 * (L : ℝ) * (Kcut : ℝ) ≤ (n : ℝ) := by
          have hCB : 4 * (L : ℝ) * C_K ≤ C_B := by
            dsimp only [C_B]; linarith only [show (0 : ℝ) ≤ 128 * (L : ℝ) * (4 + 4 * (qK K : ℝ) + 3 * C_K) + 40000 * (1 / Real.log 2 + 2) + 64 * C_K + 4 * (L : ℝ) * C_K + 200 by positivity]
          calc 4 * (L : ℝ) * (Kcut : ℝ) ≤ (4 * (L : ℝ) * C_K) * (Real.log (n : ℝ)) ^ 2 := by
                have := mul_le_mul_of_nonneg_left hKcut_le_sq (by positivity : (0 : ℝ) ≤ 4 * (L : ℝ)); linarith only [this]
            _ ≤ C_B * (Real.log (n : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hCB (sq_nonneg _)
            _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := hNB_n
            _ ≤ (n : ℝ) := hsqrt_le_n
        have hnat : 4 * L * Kcut ≤ n := by exact_mod_cast hR
        rw [show 4 * L * Kcut = 2 * (2 * L * Kcut) by ring] at hnat
        omega
      rw [mul_comm, mul_add]; omega
    have hL_le : (L : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 L + 2) := by
      exact_mod_cast le_trans (le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L))
        (Nat.pow_le_pow_right (by decide) (by omega : Nat.log 2 L + 1 ≤ Nat.log 2 L + 2))
    calc (L : ℝ) * (1 / 2 : ℝ) ^ (n / (2 * L))
        ≤ (2 : ℝ) ^ (Nat.log 2 L + 2) * (1 / 2 : ℝ) ^ (Kcut + (Nat.log 2 L + 2)) :=
          mul_le_mul hL_le (pow_le_pow_of_le_one (by positivity) (by norm_num) hK_le) (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) ^ Kcut := by
          rw [pow_add (1 / 2 : ℝ) Kcut, mul_comm ((1 / 2 : ℝ) ^ Kcut), ← mul_assoc, ← mul_pow]; norm_num
      _ ≤ Real.exp (-4 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := hhalf_Kcut
      _ ≤ Real.exp t := by
          refine Real.exp_le_exp.mpr ?_
          have hprod_pos : 0 < Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := mul_pos hlogn_pos hll_pos
          nlinarith only [hprod_pos, ht]
  calc |liouvilleFullSpaceCorrK K h n|
      ≤ C_regA * Real.exp t +
        Real.exp t +
        Real.exp t :=
        h3reg.trans (add_le_add (add_le_add hA_bd hB_bd) hC_bd)
    _ = (C_regA + 2) * Real.exp t := by ring

set_option maxHeartbeats 800000 in
/-- **HEADLINE THEOREM 5A-1b (Super-Polynomial Liouville `λ`-Chowla over Every Char-2 `K`)**:
Unconditional (zero Weil RH), for every `L ≥ 1`, every injective `h : Fin L → K[X]`, and every
`c < 1 / Real.log 2`, there exists `C > 0` such that for all `n ≥ 3`,
`|liouvilleFullSpaceCorrK K h n| ≤ C * Real.exp (-c * Real.log n * Real.log (Real.log n))`. -/
theorem thm_superpoly_liouville_chowla_Fq {L : ℕ} (hL : 1 ≤ L)
    (h : Fin L → K[X]) (hinj : Function.Injective h)
    {c : ℝ} (hc : c < 1 / Real.log 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      |liouvilleFullSpaceCorrK K h n| ≤
        C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  by_cases hc0 : c ≤ 0
  · refine ⟨1, one_pos, fun n hn3 => ?_⟩
    rw [one_mul]
    have hlogn_gt1 : 1 < Real.log (n : ℝ) := lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
    exact (abs_liouvilleFullSpaceCorrK_le_one h n).trans
      (Real.one_le_exp (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hll_pos.le))
  push Not at hc0
  set Hmax := shiftMaxPolyDegK h
  have hH : ∀ i : Fin L, (h i).natDegree ≤ Hmax := fun i => natDegree_le_shiftMaxPolyDegK h i
  set B := pairOverlapBudgetK h
  obtain ⟨A_L, hAL_pos, hAL⟩ := sum_pow_mul_half_pow_le L
  set δ_gap : ℝ := 1 - c * Real.log 2
  have hδpos : 0 < δ_gap := by have := (lt_div_iff₀ hlog2_pos).mp hc; linarith
  set ε : ℝ := min (1 / 10 : ℝ) (δ_gap / 4)
  have hεpos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε10 : ε ≤ 1 / 10 := min_le_left _ _
  have hε_gap : 0 < (1 - ε) / Real.log 2 - c := by
    have hεd : ε ≤ δ_gap / 4 := min_le_right _ _
    have h1 : c * Real.log 2 < 1 - ε := by linarith
    have h2 := (lt_div_iff₀ hlog2_pos).mpr h1; linarith
  set C_d : ℝ := Real.log (16 * (L : ℝ) * Real.log 2 / ε) / Real.log 2 + 1
  set C_K : ℝ := 4 / Real.log 2 + 4
  -- Explicit thresholds via `log_pow_le_rpow_of_ge_34` (including MF-4 `M = 5` & `Real.exp 11`)
  set C_A : ℝ := 32 * (1 / Real.log 2 + 2) + 200 * (L : ℝ) + 20 * (Hmax : ℝ) + 4 * C_K + 400
  obtain ⟨N_A, _, hN_A⟩ := log_pow_le_rpow_of_ge_34 (C := C_A) (α := ε / 16) (M := 2) (by positivity) (by positivity)
  set C_B : ℝ := 128 * (L : ℝ) * (4 + 4 * (qK K : ℝ) + 3 * C_K) + 40000 * (1 / Real.log 2 + 2) + 64 * C_K + 8 * (L : ℝ) * C_K + 200
  obtain ⟨N_B, _, hN_B⟩ := log_pow_le_rpow_of_ge_34 (C := C_B) (α := (1 / 2 : ℝ)) (M := 2) (by positivity) (by norm_num)
  set C_C : ℝ := 128 * Real.exp 11 * (L : ℝ) * (10 + (L : ℝ) + (Hmax : ℝ)) * (1 / Real.log 2 + 2) ^ 2 * (C_K + 2) + 2000
  obtain ⟨N_C, _, hN_C⟩ := log_pow_le_rpow_of_ge_34 (C := C_C) (α := ε / 2) (M := 5) (by positivity) (by positivity)
  set C_D : ℝ := (2 : ℝ) ^ (24 * L + 12) + 25 * (L : ℝ) + 100
  obtain ⟨N_D, _, hN_D⟩ := log_pow_le_rpow_of_ge_34 (C := C_D) (α := (1 / 2 : ℝ)) (M := 2) (by positivity) (by norm_num)
  set C_Btail : ℝ := (qK K : ℝ) ^ B * (C_K + (B + 2 : ℕ)) ^ L * A_L
  have hCBtail_pos : 0 < C_Btail := by
    dsimp only [C_Btail]; have : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K); positivity
  obtain ⟨N_Btail, _, hN_Btail⟩ := log_pow_le_rpow_of_ge_34 (C := C_Btail) (α := (1 : ℝ)) (M := 2 * L) hCBtail_pos one_pos
  set L_need : ℝ := max (32 * (L : ℝ) * Real.log 2 / ε)
    (max (Real.exp ((1 - ε) * max 0 C_d / ((1 - ε) / Real.log 2 - c)))
      (max (Real.log 8 / ε) (max (16 * (Hmax : ℝ) + 1000) (Real.exp 2))))
  set N_E : ℕ := max 8192 (max (Nat.ceil (Real.exp L_need) + 1) (max (Hmax + 4) (4 * L * (Nat.log 2 L + 4) + 100)))
  set N₀ : ℕ := max (max (max N_A N_B) (max N_C N_D)) (max N_Btail N_E)
  set C_regA : ℝ := 3 * (qK K : ℝ) ^ B * ((B + 1 : ℕ) : ℝ) ^ L * A_L
  set C_small : ℝ := Real.exp (c * Real.log (N₀ : ℝ) * Real.log (Real.log (N₀ : ℝ)))
  set C : ℝ := max (C_regA + 2) C_small
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun n hn3 => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  by_cases hbig : N₀ ≤ n
  · have hNE : N_E ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hbig
    have h8192 : 8192 ≤ n := le_trans (le_max_left _ _) hNE
    have hlogn_ge_L : L_need ≤ Real.log (n : ℝ) := by
      have h1 : Nat.ceil (Real.exp L_need) ≤ n := by
        have := le_trans (le_trans (le_max_left _ _) (le_max_right 8192 _)) hNE; omega
      rw [Real.le_log_iff_exp_le hn_pos]; exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hll_ge2 : (2 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
      have h1 : Real.exp 2 ≤ Real.log (n : ℝ) :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hlogn_ge_L
      rwa [Real.le_log_iff_exp_le hlogn_pos]
    have hNA_n : C_A * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (ε / 16) :=
      hN_A n (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hbig)
    have hNB_n : C_B * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      hN_B n (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hbig)
    have hNC_n : C_C * (Real.log (n : ℝ)) ^ 5 ≤ (n : ℝ) ^ (ε / 2) :=
      hN_C n (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hbig)
    have hND_n : C_D * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      hN_D n (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hbig)
    have hNBtail_n : C_Btail * (Real.log (n : ℝ)) ^ (2 * L) ≤ (n : ℝ) := by
      have h1 := hN_Btail n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hbig)
      rwa [Real.rpow_one] at h1
    set X : ℝ := ε * Real.log (n : ℝ) / (16 * (L : ℝ) * Real.log 2)
    have hX_ge2 : 2 ≤ X := by
      have hL1 : 32 * (L : ℝ) * Real.log 2 / ε ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlogn_ge_L
      dsimp only [X]; rw [le_div_iff₀ (by positivity)]
      have := (div_le_iff₀ hεpos).mp hL1; linarith
    have hX_pos : 0 < X := by linarith
    set d : ℕ := Nat.floor (Real.log X / Real.log 2)
    have hd1 : 1 ≤ d := Nat.le_floor ((one_le_div hlog2_pos).mpr (Real.log_le_log (by norm_num) hX_ge2))
    have hd_le_logX : (d : ℝ) ≤ Real.log X / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le)
    have h2d_le_X : ((2 ^ d : ℕ) : ℝ) ≤ X := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      have h1 : (2 : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      rw [h1]
      exact (Real.exp_le_exp.mpr ((le_div_iff₀ hlog2_pos).mp hd_le_logX)).trans_eq (Real.exp_log hX_pos)
    have hd_le_logn : (d : ℝ) ≤ Real.log (n : ℝ) := by
      have h1 : (d : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
      have h2 : X ≤ Real.log (n : ℝ) := by
        dsimp only [X]; rw [div_le_iff₀ (by positivity)]
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        have hl2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have h16 : (1 : ℝ) ≤ 16 * (L : ℝ) * Real.log 2 := by nlinarith only [hL1, hl2]
        nlinarith only [hε10, h16, hlogn_pos]
      linarith
    have hd_ge_ll : Real.log (Real.log (n : ℝ)) / Real.log 2 - C_d ≤ (d : ℝ) := by
      have hfl : Real.log X / Real.log 2 - 1 < (d : ℝ) := by linarith [Nat.lt_floor_add_one (Real.log X / Real.log 2)]
      have hlogX : Real.log X = Real.log (Real.log (n : ℝ)) - Real.log (16 * (L : ℝ) * Real.log 2 / ε) := by
        have hXeq : X = Real.log (n : ℝ) / (16 * (L : ℝ) * Real.log 2 / ε) := by
          dsimp only [X]; field_simp [hεpos.ne', hlog2_pos.ne', (by positivity : (L : ℝ) ≠ 0)]
        rw [hXeq, Real.log_div hlogn_pos.ne' (by positivity)]
      rw [hlogX, sub_div] at hfl; dsimp only [C_d]; linarith
    -- Final exponent comparison: `n^{-(1-ε)*d} ≤ exp(-c * log n * log(log n))`
    have hexp_final : (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) ≤
        Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
      rw [Real.rpow_def_of_pos hn_pos]; refine Real.exp_le_exp.mpr ?_
      have hL2 : Real.exp ((1 - ε) * max 0 C_d / ((1 - ε) / Real.log 2 - c)) ≤ Real.log (n : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogn_ge_L
      have hll_ge : (1 - ε) * max 0 C_d / ((1 - ε) / Real.log 2 - c) ≤ Real.log (Real.log (n : ℝ)) := by
        rwa [Real.le_log_iff_exp_le hlogn_pos]
      have hmul := (div_le_iff₀ hε_gap).mp hll_ge
      have hd_comb : c * Real.log (Real.log (n : ℝ)) ≤ (1 - ε) * (d : ℝ) := by
        have h1me : (0 : ℝ) ≤ 1 - ε := by linarith only [hε10]
        have h1 := mul_le_mul_of_nonneg_left hd_ge_ll h1me
        have h2 := mul_le_mul_of_nonneg_left (le_max_right 0 C_d) h1me
        have hdiv_eq : (1 - ε) * (Real.log (Real.log (n : ℝ)) / Real.log 2) =
            ((1 - ε) / Real.log 2) * Real.log (Real.log (n : ℝ)) := by ring
        linarith only [h1, h2, hmul, hdiv_eq]
      nlinarith only [hd_comb, hlogn_pos]
    have hc_lt2 : c < 2 := by
      have hl2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1 : 1 / Real.log 2 < 2 := by rw [div_lt_iff₀ hlog2_pos]; linarith
      linarith
    have ht : -2 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        -c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
      nlinarith only [mul_le_mul_of_nonneg_right hc_lt2.le (mul_pos hlogn_pos hll_pos).le]
    have hdepth := liouville_at_depth (K := K) hL hd1 h hinj hAL_pos hAL hεpos hε10 h8192
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hNE)))
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hNE)))
      hlogn_gt1 hll_ge2 ((le_max_left _ _).trans hlogn_ge_L)
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlogn_ge_L)))
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlogn_ge_L))))
      hd_le_logn h2d_le_X hexp_final ht hNA_n hNB_n hNC_n hND_n hNBtail_n
    have hCl_le : C_regA + 2 ≤ C := le_max_left _ _
    calc |liouvilleFullSpaceCorrK K h n|
        ≤ (C_regA + 2) * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := hdepth
      _ ≤ C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hCl_le (Real.exp_pos _).le
  · push Not at hbig
    have hCs_le : C_small ≤ C := le_max_right _ _
    have hmon : c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        c * Real.log (N₀ : ℝ) * Real.log (Real.log (N₀ : ℝ)) := by
      have hle : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_of_lt hbig
      have hl1 := Real.log_le_log hn_pos hle
      have hl2 := Real.log_le_log hlogn_pos hl1
      exact mul_le_mul (mul_le_mul_of_nonneg_left hl1 hc0.le) hl2 hll_pos.le (by positivity)
    have h1le : (1 : ℝ) ≤ C_small * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
      dsimp only [C_small]; rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc |liouvilleFullSpaceCorrK K h n| ≤ 1 := abs_liouvilleFullSpaceCorrK_le_one h n
      _ ≤ C_small * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := h1le
      _ ≤ C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hCs_le (Real.exp_pos _).le

/-- **HEADLINE THEOREM 5A-1b over `𝔽₂[T]` (`ZMod 2`)**:
Unconditional (zero Weil RH) super-polynomial Liouville `λ`-Chowla over `𝔽₂[T]` achieving the sharp
exponent `exp(-c (ln n)(ln ln n))` for every `c < 1 / ln 2`. -/
theorem thm_superpoly_liouville_chowla_F2 {L : ℕ} (hL : 1 ≤ L)
    (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h)
    {c : ℝ} (hc : c < 1 / Real.log 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      |liouvilleFullSpaceCorrK (ZMod 2) h n| ≤
        C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
  thm_superpoly_liouville_chowla_Fq (K := ZMod 2) hL h hinj hc

end SuperPolyChar2.Part34
