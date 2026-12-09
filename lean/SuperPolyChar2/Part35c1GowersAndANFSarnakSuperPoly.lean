/-
Released under the MIT license.
Depends on upstream `Char2Chowla` (MIT license).
-/
import SuperPolyChar2.Part35bMovingShiftWalshSuperPoly
import Char2Chowla.Part30cExp2BDHAndGowersUs

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 35c1: Super-Polynomial All-Order Gowers `U^s`, All-Degree ANF Sarnak, and Generalized von Neumann

Lifts the uniform moving-shift super-polynomial Walsh `L^∞` theorem (`Part35b`) to three headline
families of unconditional super-polynomial (and arbitrary-polynomial) theorems over every
characteristic-2 finite field `K = 𝔽_{2^r}` (`q = 2^r ≥ 2`, zero Weil RH):

1. **All-Order Gowers `U^s` Uniformity (`s ≥ 2`)**:
   - `thm_arbitrary_poly_gowers_Us_Fq`, `thm_superpoly_gowers_Us_Fq` (`c < 1 / (2^{s-1} log 2)`),
   - `thm_arbitrary_poly_gowers_Us_F2`, `thm_superpoly_gowers_Us_F2`,
   uniformly over all injective moving-shift tuples `h : Fin L → K[X]` with `deg (h i) < n`.
2. **All-Degree `D ≥ 1` ANF / Polynomial-Phase Sarnak Disjointness (Direct `(D - 1)`-Step Weyl Route)**:
   - `thm_arbitrary_poly_anf_sarnak_Fq`, `thm_superpoly_anf_sarnak_Fq` (`c < 1 / (2^{D-1} log 2)`),
   - `thm_arbitrary_poly_anf_sarnak_F2`, `thm_superpoly_anf_sarnak_F2`,
   achieving the sharp exponent `1 / (2^{D-1} log 2)` (twice as sharp as routing through `U^{D+1}`).
3. **Finite-Complexity Generalized von Neumann over `𝔽₂[X]` (`s ≥ 1`)**:
   - `thm_arbitrary_poly_gvn_F2`, `thm_superpoly_gvn_F2` (`c < 1 / (2^s log 2)`).

Every declaration depends strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace SuperPolyChar2.Part35

open Polynomial Finset
open Char2Chowla.Part1
open Char2Chowla.Part25b1
open Char2Chowla.Part25d1
open Char2Chowla.Part25d2
open Char2Chowla.Part25d3
open Char2Chowla.Part27a1
open Char2Chowla.Part30a
open Char2Chowla.Part30c
open scoped Classical

attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

/-! ## §1. Shared Exponential-Dominance, Root-Extraction, and General-`K` Shift Helpers -/

theorem inv_qpow_le_inv_pow_35 (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → 1 / (qK K : ℝ) ^ n ≤ C / (n : ℝ) ^ A := by
  have _ := hA
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hfac_pos : (0 : ℝ) < (A.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos A
  set C : ℝ := (A.factorial : ℝ) / (Real.log 2) ^ A
  refine ⟨C, by dsimp only [C]; positivity, fun n hn1 => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hq2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hqpow : (2 : ℝ) ^ n ≤ (qK K : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) hq2 n
  have hexp_eq : Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  have hpow_le : ((n : ℝ) * Real.log 2) ^ A / (A.factorial : ℝ) ≤ (2 : ℝ) ^ n := by
    rw [← hexp_eq]
    exact Real.pow_div_factorial_le_exp ((n : ℝ) * Real.log 2) (by positivity) A
  have hnA_le : (n : ℝ) ^ A ≤ C * (qK K : ℝ) ^ n := by
    rw [mul_pow] at hpow_le
    have h1 : (n : ℝ) ^ A * (Real.log 2) ^ A ≤ (A.factorial : ℝ) * (2 : ℝ) ^ n := by
      have := (div_le_iff₀ hfac_pos).mp hpow_le
      linarith
    have h2 : (n : ℝ) ^ A ≤ C * (2 : ℝ) ^ n := by
      dsimp only [C]
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlog2_pos A)]
      exact h1
    exact h2.trans (mul_le_mul_of_nonneg_left hqpow (by dsimp only [C]; positivity))
  rw [div_le_div_iff₀ (by positivity) (pow_pos hn_pos A), one_mul]
  linarith only [hnA_le]

theorem log_n_gt_one_of_ge_three_35 {n : ℕ} (hn3 : 3 ≤ n) :
    1 < Real.log (n : ℝ) := by
  have he : Real.exp 1 < (3 : ℝ) := by linarith only [Real.exp_one_lt_d9]
  have hn_gt : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le he (by exact_mod_cast hn3)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1) hn_gt

theorem inv_qpow_le_exp_superpoly_35 (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      1 / (qK K : ℝ) ^ n ≤ C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set a : ℝ := max c 0
  have ha_nn : 0 ≤ a := le_max_right c 0
  have hca : c ≤ a := le_max_left c 0
  set N₀ : ℕ := Nat.ceil ((16 * a / Real.log 2) ^ 2) + 3
  have hN0_ge3 : 3 ≤ N₀ := by dsimp only [N₀]; omega
  set C : ℝ := Real.exp (a * Real.log (N₀ : ℝ) * Real.log (Real.log (N₀ : ℝ)))
  refine ⟨C, Real.exp_pos _, fun n hn3 => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := log_n_gt_one_of_ge_three_35 hn3
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn_gt1]
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  have hq2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hqpow : (2 : ℝ) ^ n ≤ (qK K : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) hq2 n
  have hinv_le : 1 / (qK K : ℝ) ^ n ≤ 1 / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) hqpow
  have hexp_inv : 1 / (2 : ℝ) ^ n = Real.exp (-((n : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, ← one_div, mul_comm, Real.exp_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  by_cases hbig : N₀ ≤ n
  · have hC_ge1 : (1 : ℝ) ≤ C := by
      dsimp only [C]
      have hNlog1 : 1 < Real.log (N₀ : ℝ) := log_n_gt_one_of_ge_three_35 hN0_ge3
      have hNll : 0 < Real.log (Real.log (N₀ : ℝ)) := Real.log_pos hNlog1
      exact Real.one_le_exp (by positivity)
    have hlog_quarter : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos _)
      rw [Real.log_rpow hn_pos] at h1
      linarith only [h1]
    have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hlogn_pos
      linarith only [h1]
    have hprod_le : a * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        16 * a * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : (Real.log (n : ℝ)) ^ 2 ≤ 16 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        calc (Real.log (n : ℝ)) ^ 2 ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hlogn_pos.le hlog_quarter 2
          _ = 16 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by ring
          _ = 16 * (n : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
              norm_num
      calc a * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))
          ≤ a * Real.log (n : ℝ) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_left hll_le (mul_nonneg ha_nn hlogn_pos.le)
        _ = a * (Real.log (n : ℝ)) ^ 2 := by ring
        _ ≤ a * (16 * (n : ℝ) ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hsq ha_nn
        _ = 16 * a * (n : ℝ) ^ (1 / 2 : ℝ) := by ring
    have hn_ge_sq : (16 * a / Real.log 2) ^ 2 ≤ (n : ℝ) := by
      have hceil := Nat.le_ceil ((16 * a / Real.log 2) ^ 2)
      have hcast : (Nat.ceil ((16 * a / Real.log 2) ^ 2) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by dsimp only [N₀] at hbig; omega : Nat.ceil ((16 * a / Real.log 2) ^ 2) ≤ n)
      exact hceil.trans hcast
    have hsqrt_ge : 16 * a / Real.log 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (sq_nonneg _) hn_ge_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast (16 * a / Real.log 2) 2, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      exact h1
    have hdom : 16 * a * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) * Real.log 2 := by
      have h1 : 16 * a ≤ Real.log 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have := (div_le_iff₀ hlog2_pos).mp hsqrt_ge
        linarith only [this]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le (1 / 2 : ℝ))
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      calc 16 * a * (n : ℝ) ^ (1 / 2 : ℝ)
          ≤ Real.log 2 * (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := h2
        _ = Real.log 2 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ = (n : ℝ) * Real.log 2 := by rw [hsq]; ring
    have hexp_le : Real.exp (-((n : ℝ) * Real.log 2)) ≤
        Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hc_le : c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
          a * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hca hlogn_pos.le) hll_pos.le
      linarith only [hprod_le, hdom, hc_le]
    calc 1 / (qK K : ℝ) ^ n ≤ Real.exp (-((n : ℝ) * Real.log 2)) := hinv_le.trans_eq hexp_inv
      _ ≤ 1 * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by simpa using hexp_le
      _ ≤ C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hC_ge1 (Real.exp_pos _).le
  · push Not at hbig
    have h1 : 1 / (qK K : ℝ) ^ n ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by linarith only [hq2])
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (N₀ : ℝ) :=
      Real.log_le_log hn_pos (by exact_mod_cast le_of_lt hbig)
    have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (N₀ : ℝ)) :=
      Real.log_le_log hlogn_pos hlog_le
    have hprod : c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        a * Real.log (N₀ : ℝ) * Real.log (Real.log (N₀ : ℝ)) := by
      have hNlog_pos : 0 < Real.log (N₀ : ℝ) := lt_of_lt_of_le hlogn_pos hlog_le
      calc c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))
          ≤ a * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hca hlogn_pos.le) hll_pos.le
        _ ≤ a * Real.log (N₀ : ℝ) * Real.log (Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le ha_nn) hll_pos.le
        _ ≤ a * Real.log (N₀ : ℝ) * Real.log (Real.log (N₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hll_le (mul_nonneg ha_nn hNlog_pos.le)
    refine h1.trans ?_
    dsimp only [C]
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith only [hprod])

theorem rpow_exp_superpoly_extract_35 {X K_c a m : ℝ} {n : ℕ}
    (hX : 0 ≤ X) (hK : 0 < K_c) (hm : 0 < m)
    (hbd : X ≤ K_c * Real.exp (-a * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) :
    X ^ ((1 : ℝ) / m) ≤
      K_c ^ ((1 : ℝ) / m) * Real.exp (-(a / m) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have h1 := Real.rpow_le_rpow hX hbd (by positivity : (0 : ℝ) ≤ (1 : ℝ) / m)
  refine h1.trans_eq ?_
  rw [Real.mul_rpow hK.le (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2; ring

theorem rpow_inv_pow_extract_35 {X K_c : ℝ} {n A m : ℕ}
    (hX : 0 ≤ X) (hK : 0 < K_c) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hbd : X ≤ K_c / (n : ℝ) ^ (A * m)) :
    X ^ ((1 : ℝ) / (m : ℝ)) ≤ K_c ^ ((1 : ℝ) / (m : ℝ)) / (n : ℝ) ^ A := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1 := Real.rpow_le_rpow hX hbd (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (m : ℝ))
  refine h1.trans_eq ?_
  rw [Real.div_rpow hK.le (pow_nonneg hn_pos.le _), ← Real.rpow_natCast (n : ℝ) (A * m),
    ← Real.rpow_mul hn_pos.le]
  congr 1
  have hexp : ((A * m : ℕ) : ℝ) * ((1 : ℝ) / (m : ℝ)) = (A : ℝ) := by
    push_cast; field_simp [hm_pos.ne']
  rw [hexp, Real.rpow_natCast]

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] in
/-- Every element of `degreeLT K n` has additive order `2` in characteristic `2`. -/
theorem degreeLT_add_self_K (n : ℕ) (x : Polynomial.degreeLT K n) : x + x = 0 :=
  Subtype.ext (CharTwo.add_self_eq_zero x.1)

/-- Shifted Möbius product `f_h(F) = ∏_{i : Fin L} μ_K(F + h_i)` cast to `ℝ`. -/
noncomputable def prodMuK (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (F : K[X]) : ℝ :=
  ((∏ i : Fin L, muK (F + h i) : ℤ) : ℝ)

/-- Shifted Möbius product restricted to `X^n + V_n` on `V_n = degreeLT K n`. -/
noncomputable def prodMuOnVnK (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (n : ℕ) (g : Polynomial.degreeLT K n) : ℝ :=
  prodMuK K h (Polynomial.X ^ n + g.1)

/-- Single Möbius restricted to `X^n + V_n` on `V_n = degreeLT K n`. -/
noncomputable def muOnVnK (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (n : ℕ) (g : Polynomial.degreeLT K n) : ℝ :=
  (muK (Polynomial.X ^ n + g.1) : ℝ)

theorem prodMuOnVnK_single_eq (n : ℕ) (g : Polynomial.degreeLT K n) :
    prodMuOnVnK K (fun _ : Fin 1 => (0 : K[X])) n g = muOnVnK K n g := by
  simp [prodMuOnVnK, prodMuK, muOnVnK]

theorem abs_prodMuK_le_one {L : ℕ} (h : Fin L → K[X]) (F : K[X]) :
    |prodMuK K h F| ≤ 1 := by
  unfold prodMuK
  have aux : ∀ s : Finset (Fin L), |∏ i ∈ s, muK (F + h i)| ≤ 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, abs_mul]
      have h1 : |muK (F + h a)| ≤ 1 := by
        unfold muK; split_ifs <;> simp
      nlinarith [abs_nonneg (muK (F + h a)), abs_nonneg (∏ i ∈ s, muK (F + h i))]
  exact_mod_cast aux Finset.univ

theorem abs_prodMuOnVnK_le_one {L : ℕ} (h : Fin L → K[X]) (n : ℕ)
    (g : Polynomial.degreeLT K n) : |prodMuOnVnK K h n g| ≤ 1 :=
  abs_prodMuK_le_one h (Polynomial.X ^ n + g.1)

private theorem abs_finset_prod_le_one_35 {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    exact (mul_le_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- Extend any additive character `γ : degreeLT K n →+ ZMod 2` to `K[X] →+ ZMod 2` via `%ₘ X^n`. -/
noncomputable def extendCharFromDegreeLTK (n : ℕ) (γ : Polynomial.degreeLT K n →+ ZMod 2) :
    K[X] →+ ZMod 2 where
  toFun F := γ ⟨F %ₘ Polynomial.X ^ n, by
    rw [Polynomial.mem_degreeLT]
    have := Polynomial.degree_modByMonic_lt F (Polynomial.monic_X_pow n)
    rwa [Polynomial.degree_X_pow] at this⟩
  map_zero' := by
    have h0 : (⟨(0 : K[X]) %ₘ Polynomial.X ^ n, by
        rw [Polynomial.mem_degreeLT]
        have := Polynomial.degree_modByMonic_lt (0 : K[X]) (Polynomial.monic_X_pow n)
        rwa [Polynomial.degree_X_pow] at this⟩ : Polynomial.degreeLT K n) = 0 :=
      Subtype.ext (Polynomial.zero_modByMonic _)
    rw [h0, map_zero]
  map_add' F₁ F₂ := by
    have hadd : (⟨(F₁ + F₂) %ₘ Polynomial.X ^ n, by
        rw [Polynomial.mem_degreeLT]
        have := Polynomial.degree_modByMonic_lt (F₁ + F₂) (Polynomial.monic_X_pow n)
        rwa [Polynomial.degree_X_pow] at this⟩ : Polynomial.degreeLT K n) =
      ⟨F₁ %ₘ Polynomial.X ^ n, by
        rw [Polynomial.mem_degreeLT]
        have := Polynomial.degree_modByMonic_lt F₁ (Polynomial.monic_X_pow n)
        rwa [Polynomial.degree_X_pow] at this⟩ +
      ⟨F₂ %ₘ Polynomial.X ^ n, by
        rw [Polynomial.mem_degreeLT]
        have := Polynomial.degree_modByMonic_lt F₂ (Polynomial.monic_X_pow n)
        rwa [Polynomial.degree_X_pow] at this⟩ :=
      Subtype.ext (Polynomial.add_modByMonic F₁ F₂)
    rw [hadd, map_add]

omit [Fintype K] [CharP K 2] in
theorem extendCharFromDegreeLTK_eval_monic (n : ℕ) (γ : Polynomial.degreeLT K n →+ ZMod 2)
    (g : Polynomial.degreeLT K n) :
    extendCharFromDegreeLTK n γ (Polynomial.X ^ n + g.1) = γ g := by
  dsimp only [extendCharFromDegreeLTK, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  congr 1; apply Subtype.ext
  have hX0 : (Polynomial.X ^ n : K[X]) %ₘ Polynomial.X ^ n = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow n)).mpr dvd_rfl
  dsimp only
  rw [Polynomial.add_modByMonic, hX0, zero_add,
    (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow n)).mpr
      (by rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp g.2)]

private noncomputable def finBoolEquiv_35 (r : ℕ) : Fin (2 ^ r) ≃ (Fin r → Bool) :=
  ((Fintype.equivFin (Fin r → Bool)).trans (finCongr (by simp))).symm

/-- Flattened `(L * 2^r)`-tuple of shifts `h_i + ∑_{j} ω_j H'_j` over `K[X]`. -/
noncomputable def flatShiftsK {L r n : ℕ} (h : Fin L → K[X])
    (H' : Fin r → Polynomial.degreeLT K n) : Fin (L * 2 ^ r) → K[X] :=
  let e1 : Fin (L * 2 ^ r) ≃ Fin L × Fin (2 ^ r) := finProdFinEquiv.symm
  let e2 : Fin (2 ^ r) ≃ (Fin r → Bool) := finBoolEquiv_35 r
  fun idx =>
    let p := e1 idx
    h p.1 + ∑ j : Fin r, if e2 p.2 j then (H' j).1 else 0

omit [Fintype K] [CharP K 2] in
theorem flatShiftsK_natDegree_lt {L r n : ℕ} (hn1 : 1 ≤ n)
    {h : Fin L → K[X]} (hdeg : ∀ i, (h i).natDegree < n)
    (H' : Fin r → Polynomial.degreeLT K n) :
    ∀ idx : Fin (L * 2 ^ r), (flatShiftsK h H' idx).natDegree < n := fun idx => by
  dsimp only [flatShiftsK]
  set p := finProdFinEquiv.symm idx
  have hsum_mem : (∑ j : Fin r, if (finBoolEquiv_35 r) p.2 j then (H' j).1 else 0) ∈
      Polynomial.degreeLT K n :=
    Submodule.sum_mem _ (fun j _ => by split_ifs; exact (H' j).2; exact Submodule.zero_mem _)
  have hsum_lt : (∑ j : Fin r, if (finBoolEquiv_35 r) p.2 j then (H' j).1 else 0).natDegree < n := by
    by_cases h0 : (∑ j : Fin r, if (finBoolEquiv_35 r) p.2 j then (H' j).1 else 0) = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · have := Polynomial.mem_degreeLT.mp hsum_mem
      rw [Polynomial.degree_eq_natDegree h0] at this
      exact WithBot.coe_lt_coe.mp this
  exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt (hdeg p.1) hsum_lt)

/-- Density of `r`-tuples `H' ∈ (degreeLT K n)^r` for which `flatShiftsK h H'` fails to be
injective is at most `L^2 * 2^r / q^n`. -/
theorem bad_shift_tuple_density_le_K {L r n : ℕ} {h : Fin L → K[X]}
    (hinj : Function.Injective h) :
    (((Finset.univ : Finset (Fin r → Polynomial.degreeLT K n)).filter
      (fun H' => ¬ Function.Injective (flatShiftsK h H'))).card : ℝ) /
      ((qK K : ℝ) ^ n) ^ r ≤ ((L * L * 2 ^ r : ℕ) : ℝ) / (qK K : ℝ) ^ n := by
  let G := Polynomial.degreeLT K n
  have hGcard : Fintype.card G = qK K ^ n := card_degreeLTK (K := K) n
  have hq_pos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set Masks := (Finset.univ : Finset (Fin r → Bool)).filter (fun ν => ∃ j : Fin r, ν j = true)
  set Pairs := (Finset.univ : Finset (Fin L × Fin L))
  let BadSlice : (Fin L × Fin L) → (Fin r → Bool) → Finset (Fin r → G) := fun p ν =>
    Finset.univ.filter (fun H' => (∑ j : Fin r, if ν j then (H' j).1 else 0) = h p.1 + h p.2)
  have hcov : (Finset.univ : Finset (Fin r → G)).filter (fun H' => ¬ Function.Injective (flatShiftsK h H')) ⊆
      Pairs.biUnion (fun p => Masks.biUnion (fun ν => BadSlice p ν)) := by
    intro H' hH'
    have hnot := (Finset.mem_filter.mp hH').2
    unfold Function.Injective at hnot; push Not at hnot
    obtain ⟨idx₁, idx₂, heq, hne⟩ := hnot
    let e1 : Fin (L * 2 ^ r) ≃ Fin L × Fin (2 ^ r) := finProdFinEquiv.symm
    let e2 : Fin (2 ^ r) ≃ (Fin r → Bool) := finBoolEquiv_35 r
    set p₁ := e1 idx₁; set p₂ := e1 idx₂
    set ω₁ := e2 p₁.2; set ω₂ := e2 p₂.2
    have hω_ne : ω₁ ≠ ω₂ := by
      intro hω; apply hne
      have hp2 : p₁.2 = p₂.2 := e2.injective hω
      dsimp only [flatShiftsK] at heq
      have h1 : h p₁.1 = h p₂.1 := by
        have hsum_eq : (∑ j : Fin r, if ω₁ j then (H' j).1 else 0) =
            ∑ j : Fin r, if ω₂ j then (H' j).1 else 0 := by rw [hω]
        change h p₁.1 + (∑ j : Fin r, if ω₁ j then (H' j).1 else 0) =
          h p₂.1 + (∑ j : Fin r, if ω₂ j then (H' j).1 else 0) at heq
        rw [hsum_eq] at heq; exact add_right_cancel heq
      exact e1.injective (Prod.ext (hinj h1) hp2)
    let ν : Fin r → Bool := fun j => xor (ω₁ j) (ω₂ j)
    have hν_nz : ∃ j : Fin r, ν j = true := by
      by_contra hall; push Not at hall; apply hω_ne; funext j
      have hj := hall j; dsimp only [ν] at hj
      cases h1 : ω₁ j <;> cases h2 : ω₂ j <;> simp_all
    refine Finset.mem_biUnion.mpr ⟨(p₁.1, p₂.1), Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨ν, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hν_nz⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
    have hsum_xor : (∑ j : Fin r, if ν j then (H' j).1 else 0) =
        (∑ j : Fin r, if ω₁ j then (H' j).1 else 0) + ∑ j : Fin r, if ω₂ j then (H' j).1 else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [ν]
      have hxor_ite : ∀ (b₁ b₂ : Bool) (x : K[X]),
          (if xor b₁ b₂ then x else 0) = (if b₁ then x else 0) + (if b₂ then x else 0) := by
        intro b₁ b₂ x; cases b₁ <;> cases b₂ <;> simp [CharTwo.add_self_eq_zero]
      exact hxor_ite (ω₁ j) (ω₂ j) (H' j).1
    rw [hsum_xor]
    change h p₁.1 + (∑ j : Fin r, if ω₁ j then (H' j).1 else 0) =
      h p₂.1 + (∑ j : Fin r, if ω₂ j then (H' j).1 else 0) at heq
    calc (∑ j : Fin r, if ω₁ j then (H' j).1 else 0) + (∑ j : Fin r, if ω₂ j then (H' j).1 else 0)
        = (h p₁.1 + ∑ j : Fin r, if ω₁ j then (H' j).1 else 0) +
          (h p₂.1 + ∑ j : Fin r, if ω₂ j then (H' j).1 else 0) + (h p₁.1 + h p₂.1) := by
            calc _ = (∑ j : Fin r, if ω₁ j then (H' j).1 else 0) +
                (∑ j : Fin r, if ω₂ j then (H' j).1 else 0) +
                ((h p₁.1 + h p₁.1) + (h p₂.1 + h p₂.1)) := by simp [CharTwo.add_self_eq_zero]
              _ = _ := by ring
      _ = h p₁.1 + h p₂.1 := by rw [heq, CharTwo.add_self_eq_zero, zero_add]
  have hslice_card : ∀ p ∈ Pairs, ∀ ν ∈ Masks, (BadSlice p ν).card * qK K ^ n ≤ (qK K ^ n) ^ r := by
    intro p _ ν hν
    obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hν).2
    let rest : (Fin r → G) → (Fin r → G) := fun H' => Function.update H' j₀ 0
    have hinj_rest : Set.InjOn rest (BadSlice p ν) := by
      intro H₁ h1 H₂ h2 heq
      have h1e := (Finset.mem_filter.mp h1).2; have h2e := (Finset.mem_filter.mp h2).2
      funext j
      by_cases hj : j = j₀
      · subst j
        have hdiff : (H₁ j₀).1 = (H₂ j₀).1 := by
          have hsplit : ∀ H' : Fin r → G, (∑ i : Fin r, if ν i then (H' i).1 else 0) =
              (H' j₀).1 + ∑ i ∈ Finset.univ.erase j₀, if ν i then (H' i).1 else 0 := fun H' => by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀]; simp
          have h1' := hsplit H₁; have h2' := hsplit H₂
          have hrest_eq : (∑ i ∈ Finset.univ.erase j₀, if ν i then (H₁ i).1 else 0) =
              ∑ i ∈ Finset.univ.erase j₀, if ν i then (H₂ i).1 else 0 :=
            Finset.sum_congr rfl (fun i hi => by
              have hne : i ≠ j₀ := (Finset.mem_erase.mp hi).1
              have := congrFun heq i; simp [rest, hne] at this; rw [this])
          rw [h1e] at h1'; rw [h2e] at h2'; rw [hrest_eq] at h1'
          exact add_right_cancel (h1'.symm.trans h2')
        exact Subtype.ext hdiff
      · have := congrFun heq j; simpa [rest, Function.update, hj] using this
    have hcard_img : ((BadSlice p ν).image rest).card * qK K ^ n ≤ (qK K ^ n) ^ r := by
      have hmul : ((BadSlice p ν).image rest).card * Fintype.card G ≤ Fintype.card (Fin r → G) := by
        have hsub0 : (BadSlice p ν).image rest ⊆ (Finset.univ : Finset (Fin r → G)).filter (fun H => H j₀ = 0) := by
          intro H hH; obtain ⟨H', _, rfl⟩ := Finset.mem_image.mp hH
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [rest]⟩
        have hcard0 : ((Finset.univ : Finset (Fin r → G)).filter (fun H => H j₀ = 0)).card * Fintype.card G =
            Fintype.card (Fin r → G) := by
          rw [← Finset.card_univ, ← Finset.card_product]
          refine Finset.card_bij (fun q _ => Function.update q.1 j₀ q.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
            have ha1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
            have ha2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
            have hb : b₁ = b₂ := by have := congrFun heq j₀; simpa using this
            have ha : a₁ = a₂ := by
              funext i; by_cases hi : i = j₀
              · subst i; dsimp only at ha1 ha2; rw [ha1, ha2]
              · have := congrFun heq i; simpa [Function.update, hi] using this
            exact Prod.ext ha hb
          · intro H _
            exact ⟨(Function.update H j₀ 0, H j₀),
              Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Finset.mem_univ _⟩,
              by funext i; by_cases hi : i = j₀ <;> simp [Function.update, hi]⟩
        exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub0)).trans_eq hcard0
      simpa only [Fintype.card_fun, Fintype.card_fin, hGcard] using hmul
    rwa [Finset.card_image_of_injOn hinj_rest] at hcard_img
  have hnat : ((Finset.univ : Finset (Fin r → G)).filter (fun H' => ¬ Function.Injective (flatShiftsK h H'))).card * qK K ^ n ≤
      (L * L * 2 ^ r) * (qK K ^ n) ^ r := by
    have h1 : ((Finset.univ : Finset (Fin r → G)).filter (fun H' => ¬ Function.Injective (flatShiftsK h H'))).card ≤
        ∑ p ∈ Pairs, ∑ ν ∈ Masks, (BadSlice p ν).card :=
      ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans
        (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))
    calc _ ≤ (∑ p ∈ Pairs, ∑ ν ∈ Masks, (BadSlice p ν).card) * qK K ^ n := Nat.mul_le_mul_right _ h1
      _ = ∑ p ∈ Pairs, ∑ ν ∈ Masks, (BadSlice p ν).card * qK K ^ n := by simp_rw [Finset.sum_mul]
      _ ≤ ∑ _p ∈ Pairs, ∑ _ν ∈ Masks, (qK K ^ n) ^ r :=
          Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun ν hν => hslice_card p hp ν hν))
      _ = Pairs.card * Masks.card * (qK K ^ n) ^ r := by simp [mul_assoc]
      _ ≤ (L * L * 2 ^ r) * (qK K ^ n) ^ r := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul ?_ ?_)
          · simp [Pairs]
          · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hnat

/-- Exact Walsh–Fourier coefficient equality on `degreeLT K n`:
`walshHat (iterDelta H' (prodMuOnVnK K h n)) γ = fullSpaceWalshCorrK K (flatShiftsK h H') n (extendCharFromDegreeLTK n γ)`. -/
theorem walshHat_iterDelta_eq_fullSpaceWalshCorrK {L r n : ℕ} {h : Fin L → K[X]}
    (H' : Fin r → Polynomial.degreeLT K n) (γ : Polynomial.degreeLT K n →+ ZMod 2) :
    walshHat (iterDelta H' (prodMuOnVnK K h n)) γ =
      fullSpaceWalshCorrK K (flatShiftsK h H') n (extendCharFromDegreeLTK n γ) := by
  let G := Polynomial.degreeLT K n
  have hGcard : (Fintype.card G : ℝ) = (qK K : ℝ) ^ n := by exact_mod_cast card_degreeLTK (K := K) n
  rw [fullSpaceWalshCorrK_eq_avg_degLT]
  unfold walshHat walshCorrIntegrandK SuperPolyChar2.Part32d.corrIntegrandK
  rw [one_div_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [mul_comm]
  congr 1
  · unfold iterDelta prodMuOnVnK prodMuK
    rw [Int.cast_prod]
    let e1 : Fin L × Fin (2 ^ r) ≃ Fin (L * 2 ^ r) := finProdFinEquiv
    let e2 : Fin (2 ^ r) ≃ (Fin r → Bool) := finBoolEquiv_35 r
    rw [← Equiv.prod_comp e1, Fintype.prod_prod_type, Finset.prod_comm, ← Equiv.prod_comp e2]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    rw [Int.cast_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    congr 2
    simp only [flatShiftsK, e1, e2, Equiv.symm_apply_apply]
    have hadd : (g + ∑ j : Fin r, if e2 k j then H' j else 0).1 =
        g.1 + ∑ j : Fin r, if e2 k j then (H' j).1 else 0 := by
      rw [AddSubmonoid.coe_add]
      congr 1
      change (Polynomial.degreeLT K n).subtype (∑ j : Fin r, if e2 k j then H' j else 0) = _
      rw [map_sum]
      exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> rfl)
    have hmon : (SuperPolyChar2.Part32d.monicOfDegLT (K := K) n g).1 = Polynomial.X ^ n + g.1 := rfl
    rw [hadd, hmon]; dsimp only [e2]; ring
  · unfold walshSign signZ2
    have hmon : (SuperPolyChar2.Part32d.monicOfDegLT (K := K) n g).1 = Polynomial.X ^ n + g.1 := rfl
    rw [hmon, extendCharFromDegreeLTK_eval_monic]
    split_ifs <;> norm_num

/-! ## §2. All-Order Gowers `U^s` Uniformity (`s ≥ 2`) over Every `𝔽_{2^r}[X]` and `𝔽₂[X]` -/

private theorem gowersNormPow_two_le_one_35 {G : Type*} [AddCommGroup G] [Fintype G]
    {f : G → ℝ} (hf : ∀ g : G, |f g| ≤ 1) :
    gowersNormPow 2 f ≤ 1 := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  unfold gowersNormPow
  calc _ ≤ (1 / (Fintype.card G : ℝ) ^ (2 + 1)) *
        ∑ _x : G, ∑ _H : Fin 2 → G, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun H _ =>
        (le_abs_self _).trans (abs_finset_prod_le_one_35 Finset.univ _ (fun ω _ => hf _)))))
        (by positivity)
    _ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      push_cast; field_simp [hGpos.ne']

private theorem gowers_u2_iterDelta_good_le_K {L r n : ℕ} {h : Fin L → K[X]}
    (H' : Fin r → Polynomial.degreeLT K n) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ γ : K[X] →+ ZMod 2, |fullSpaceWalshCorrK K (flatShiftsK h H') n γ| ≤ B) :
    gowersNormPow 2 (iterDelta H' (prodMuOnVnK K h n)) ≤ B ^ 2 := by
  let G := Polynomial.degreeLT K n
  have hGcard : (Fintype.card G : ℝ) = (qK K : ℝ) ^ n := by exact_mod_cast card_degreeLTK (K := K) n
  have hq_pos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hlinf : walshLinfty (iterDelta H' (prodMuOnVnK K h n)) ≤ B := by
    unfold walshLinfty
    refine Finset.sup'_le _ _ (fun γ _ => ?_)
    rw [walshHat_iterDelta_eq_fullSpaceWalshCorrK]
    exact hB (extendCharFromDegreeLTK n γ)
  have hL2 : (1 / (Fintype.card G : ℝ)) * ∑ g : G, (iterDelta H' (prodMuOnVnK K h n) g) ^ 2 ≤ 1 := by
    calc _ ≤ (1 / (Fintype.card G : ℝ)) * ∑ _g : G, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun g _ => by
            rw [← sq_abs]
            exact pow_le_one₀ (abs_nonneg _) (by
              unfold iterDelta
              exact abs_finset_prod_le_one_35 Finset.univ _ (fun _ _ => abs_prodMuOnVnK_le_one h n _))))
            (by positivity)
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hGcard]
          field_simp [hq_pos.ne']
  have _ := hB_nn
  calc gowersNormPow 2 (iterDelta H' (prodMuOnVnK K h n))
      ≤ (walshLinfty (iterDelta H' (prodMuOnVnK K h n))) ^ 2 *
          ((1 / (Fintype.card G : ℝ)) * ∑ g : G, (iterDelta H' (prodMuOnVnK K h n) g) ^ 2) :=
        u2_parseval_linfty_bound (degreeLT_add_self_K n) _
    _ ≤ B ^ 2 * 1 := mul_le_mul (pow_le_pow_left₀ (walshLinfty_nonneg _) hlinf 2) hL2
        (by positivity) (by positivity)
    _ = B ^ 2 := mul_one _

/-- **Unified Gowers `U^s` Master Reduction (`s ≥ 2`) over Any Characteristic-2 Finite Field `K`**:
bounds `‖f_h‖_{U^s(V_n)}^{2^s}` by the colliding-tuple density `L^2 2^{s-2} / q^n` plus the square
of the uniform moving-shift Walsh `L^∞` bound at shift multiplicity `L * 2^{s-2}`. -/
theorem gowersNormPow_le_of_walsh_bound_K {s L n : ℕ} (hs : 2 ≤ s) (hn1 : 1 ≤ n)
    {h : Fin L → K[X]} (hinj : Function.Injective h) (hdeg : ∀ i, (h i).natDegree < n)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ shifts : Fin (L * 2 ^ (s - 2)) → K[X], Function.Injective shifts →
      (∀ i, (shifts i).natDegree < n) → ∀ γ : K[X] →+ ZMod 2,
        |fullSpaceWalshCorrK K shifts n γ| ≤ B) :
    gowersNormPow s (prodMuOnVnK K h n) ≤
      ((L * L * 2 ^ (s - 2) : ℕ) : ℝ) / (qK K : ℝ) ^ n + B ^ 2 := by
  set r := s - 2
  rw [gowers_inductive_u2_identity s hs]
  let G := Polynomial.degreeLT K n
  have hGcard : (Fintype.card G : ℝ) = (qK K : ℝ) ^ n := by exact_mod_cast card_degreeLTK (K := K) n
  have hq_pos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  rw [hGcard]
  set Bad := (Finset.univ : Finset (Fin r → G)).filter (fun H' => ¬ Function.Injective (flatShiftsK h H'))
  set Good := (Finset.univ : Finset (Fin r → G)).filter (fun H' => Function.Injective (flatShiftsK h H'))
  have hpart : (∑ H' : Fin r → G, gowersNormPow 2 (iterDelta H' (prodMuOnVnK K h n))) =
      (∑ H' ∈ Bad, gowersNormPow 2 (iterDelta H' (prodMuOnVnK K h n))) +
      (∑ H' ∈ Good, gowersNormPow 2 (iterDelta H' (prodMuOnVnK K h n))) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun H' => Function.Injective (flatShiftsK h H')) _).symm
  rw [hpart, mul_add]
  have hBad_b : (1 / ((qK K : ℝ) ^ n) ^ r) * ∑ H' ∈ Bad, gowersNormPow 2 (iterDelta H' (prodMuOnVnK K h n)) ≤
      ((L * L * 2 ^ r : ℕ) : ℝ) / (qK K : ℝ) ^ n := by
    have h1 : (1 / ((qK K : ℝ) ^ n) ^ r) * ∑ H' ∈ Bad, gowersNormPow 2 (iterDelta H' (prodMuOnVnK K h n)) ≤
        (Bad.card : ℝ) / ((qK K : ℝ) ^ n) ^ r := by
      rw [one_div_mul_eq_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc _ ≤ ∑ _H' ∈ Bad, (1 : ℝ) := Finset.sum_le_sum (fun H' _ =>
            gowersNormPow_two_le_one_35 (fun g => by
              unfold iterDelta
              exact abs_finset_prod_le_one_35 Finset.univ _ (fun _ _ => abs_prodMuOnVnK_le_one h n _)))
        _ = (Bad.card : ℝ) := by simp
    exact h1.trans (bad_shift_tuple_density_le_K hinj)
  have hGood_b : (1 / ((qK K : ℝ) ^ n) ^ r) * ∑ H' ∈ Good, gowersNormPow 2 (iterDelta H' (prodMuOnVnK K h n)) ≤
      B ^ 2 := by
    have hpt : ∀ H' ∈ Good, gowersNormPow 2 (iterDelta H' (prodMuOnVnK K h n)) ≤ B ^ 2 := fun H' hH' =>
      gowers_u2_iterDelta_good_le_K H' hB_nn
        (hB (flatShiftsK h H') (Finset.mem_filter.mp hH').2 (flatShiftsK_natDegree_lt hn1 hdeg H'))
    have hcard_le : (Good.card : ℝ) ≤ ((qK K : ℝ) ^ n) ^ r := by
      have hnat : Good.card ≤ Fintype.card (Fin r → G) := Finset.card_le_univ Good
      have hfc : Fintype.card (Fin r → G) = (qK K ^ n) ^ r := by
        rw [Fintype.card_fun, Fintype.card_fin]
        exact congrArg (· ^ r) (card_degreeLTK (K := K) n)
      rw [hfc] at hnat; exact_mod_cast hnat
    calc _ ≤ (1 / ((qK K : ℝ) ^ n) ^ r) * ∑ _H' ∈ Good, B ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ = ((Good.card : ℝ) / ((qK K : ℝ) ^ n) ^ r) * B ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * B ^ 2 := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard_le) (by positivity)
      _ = B ^ 2 := one_mul _
  exact add_le_add hBad_b hGood_b

/-- **Arbitrary-Polynomial All-Order Gowers `U^s` Uniformity over Every `𝔽_{2^r}[X]`**:
for all `s ≥ 2`, `L ≥ 1`, and `A ≥ 1`, uniformly over all injective moving shifts `deg (h i) < n`,
`‖f_h‖_{U^s(V_n)} ≤ C / n^A`. -/
theorem thm_arbitrary_poly_gowers_Us_Fq {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (s L : ℕ) (hs : 2 ≤ s) (hL : 1 ≤ L) (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ h : Fin L → K[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
        (gowersNormPow s (prodMuOnVnK K h n)) ^ ((1 : ℝ) / (2 ^ s : ℝ)) ≤
          C / (n : ℝ) ^ A := by
  have hk_pos : 1 ≤ L * 2 ^ (s - 2) := Nat.mul_pos hL (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
  have hAw_pos : 1 ≤ A * 2 ^ (s - 1) := Nat.mul_pos hA (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
  have hAq_pos : 1 ≤ A * 2 ^ s := Nat.mul_pos hA (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
  obtain ⟨C₁, hC₁pos, hC₁⟩ :=
    thm_uniform_moving_shift_walsh_poly_power_Fq (K := K) (k := L * 2 ^ (s - 2)) hk_pos
      (A * 2 ^ (s - 1)) hAw_pos
  obtain ⟨C₂, hC₂pos, hC₂⟩ := inv_qpow_le_inv_pow_35 K (A * 2 ^ s) hAq_pos
  set Ktot : ℝ := ((L * L * 2 ^ (s - 2) : ℕ) : ℝ) * C₂ + C₁ ^ 2
  have hKtot_pos : 0 < Ktot := by dsimp only [Ktot]; positivity
  refine ⟨Ktot ^ ((1 : ℝ) / (2 ^ s : ℝ)), Real.rpow_pos_of_pos hKtot_pos _, fun n hn2 h hinj hdeg => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hB := gowersNormPow_le_of_walsh_bound_K hs hn1 hinj hdeg (B := C₁ / (n : ℝ) ^ (A * 2 ^ (s - 1)))
    (by positivity) (fun shifts hsinj hsdeg γ => hC₁ n hn2 shifts hsinj hsdeg γ)
  have h2pow : 2 * (A * 2 ^ (s - 1)) = A * 2 ^ s := by
    have h2s : 2 * 2 ^ (s - 1) = 2 ^ s := by
      conv_rhs => rw [show s = (s - 1) + 1 by omega, pow_succ, mul_comm]
    calc 2 * (A * 2 ^ (s - 1)) = A * (2 * 2 ^ (s - 1)) := by ring
      _ = A * 2 ^ s := by rw [h2s]
  have hBsq : (C₁ / (n : ℝ) ^ (A * 2 ^ (s - 1))) ^ 2 = C₁ ^ 2 / (n : ℝ) ^ (A * 2 ^ s) := by
    rw [div_pow, ← pow_mul, mul_comm (A * 2 ^ (s - 1)) 2, h2pow]
  have hq_term : ((L * L * 2 ^ (s - 2) : ℕ) : ℝ) / (qK K : ℝ) ^ n ≤
      (((L * L * 2 ^ (s - 2) : ℕ) : ℝ) * C₂) / (n : ℝ) ^ (A * 2 ^ s) := by
    have hinv := hC₂ n hn1
    calc ((L * L * 2 ^ (s - 2) : ℕ) : ℝ) / (qK K : ℝ) ^ n
        = ((L * L * 2 ^ (s - 2) : ℕ) : ℝ) * (1 / (qK K : ℝ) ^ n) := by ring
      _ ≤ ((L * L * 2 ^ (s - 2) : ℕ) : ℝ) * (C₂ / (n : ℝ) ^ (A * 2 ^ s)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (((L * L * 2 ^ (s - 2) : ℕ) : ℝ) * C₂) / (n : ℝ) ^ (A * 2 ^ s) := by ring
  have hpow : gowersNormPow s (prodMuOnVnK K h n) ≤ Ktot / (n : ℝ) ^ (A * 2 ^ s) := by
    calc gowersNormPow s (prodMuOnVnK K h n)
        ≤ ((L * L * 2 ^ (s - 2) : ℕ) : ℝ) / (qK K : ℝ) ^ n +
            (C₁ / (n : ℝ) ^ (A * 2 ^ (s - 1))) ^ 2 := hB
      _ ≤ (((L * L * 2 ^ (s - 2) : ℕ) : ℝ) * C₂) / (n : ℝ) ^ (A * 2 ^ s) +
            C₁ ^ 2 / (n : ℝ) ^ (A * 2 ^ s) := by rw [hBsq]; exact add_le_add hq_term le_rfl
      _ = Ktot / (n : ℝ) ^ (A * 2 ^ s) := by dsimp only [Ktot]; rw [← add_div]
  have hgnn : 0 ≤ gowersNormPow s (prodMuOnVnK K h n) := gowersNormPow_nonneg s (by omega) _
  have hres := rpow_inv_pow_extract_35 (m := 2 ^ s) hgnn hKtot_pos hn1
    (Nat.pos_of_ne_zero (pow_ne_zero s (by decide))) hpow
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hres

/-- **Super-Polynomial All-Order Gowers `U^s` Uniformity over Every `𝔽_{2^r}[X]`**:
for every `s ≥ 2`, `L ≥ 1`, and every `c < 1 / (2^{s-1} log 2)`, uniformly over all injective
moving shifts `h : Fin L → K[X]` with `deg (h i) < n` and all `n ≥ 3`:
`‖f_h‖_{U^s(V_n)} ≤ C * exp(-c (log n) (log log n))`. -/
theorem thm_superpoly_gowers_Us_Fq {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (s L : ℕ) (hs : 2 ≤ s) (hL : 1 ≤ L) {c : ℝ}
    (hc : c < 1 / ((2 ^ (s - 1) : ℝ) * Real.log 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∀ h : Fin L → K[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
        (gowersNormPow s (prodMuOnVnK K h n)) ^ ((1 : ℝ) / (2 ^ s : ℝ)) ≤
          C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hk_pos : 1 ≤ L * 2 ^ (s - 2) := Nat.mul_pos hL (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2sm1_pos : (0 : ℝ) < (2 : ℝ) ^ (s - 1) := by positivity
  set c₀ : ℝ := c * (2 : ℝ) ^ (s - 1)
  have hc₀ : c₀ < 1 / Real.log 2 := by
    dsimp only [c₀]
    have h1 := (lt_div_iff₀ (mul_pos h2sm1_pos hlog2_pos)).mp hc
    rw [lt_div_iff₀ hlog2_pos]
    linarith only [h1]
  obtain ⟨C₁, hC₁pos, hC₁⟩ :=
    thm_uniform_moving_shift_walsh_superpoly_Fq (K := K) (k := L * 2 ^ (s - 2)) hk_pos hc₀
  obtain ⟨C₂, hC₂pos, hC₂⟩ := inv_qpow_le_exp_superpoly_35 K (c * (2 : ℝ) ^ s)
  set Ktot : ℝ := ((L * L * 2 ^ (s - 2) : ℕ) : ℝ) * C₂ + C₁ ^ 2
  have hKtot_pos : 0 < Ktot := by dsimp only [Ktot]; positivity
  refine ⟨Ktot ^ ((1 : ℝ) / (2 ^ s : ℝ)), Real.rpow_pos_of_pos hKtot_pos _, fun n hn3 h hinj hdeg => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hB := gowersNormPow_le_of_walsh_bound_K hs hn1 hinj hdeg
    (B := C₁ * Real.exp (-c₀ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))))
    (by positivity) (fun shifts hsinj hsdeg γ => hC₁ n hn3 shifts hsinj hsdeg γ)
  have h2s_eq : 2 * c₀ = c * (2 : ℝ) ^ s := by
    dsimp only [c₀]
    have h2s : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ, mul_comm]
    rw [h2s]; ring
  have hBsq : (C₁ * Real.exp (-c₀ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) ^ 2 =
      C₁ ^ 2 * Real.exp (-(c * (2 : ℝ) ^ s) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; rw [← h2s_eq]; ring
  have hpow : gowersNormPow s (prodMuOnVnK K h n) ≤
      Ktot * Real.exp (-(c * (2 : ℝ) ^ s) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    have hinv := hC₂ n hn3
    calc gowersNormPow s (prodMuOnVnK K h n)
        ≤ ((L * L * 2 ^ (s - 2) : ℕ) : ℝ) / (qK K : ℝ) ^ n +
            (C₁ * Real.exp (-c₀ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) ^ 2 := hB
      _ ≤ ((L * L * 2 ^ (s - 2) : ℕ) : ℝ) *
            (C₂ * Real.exp (-(c * (2 : ℝ) ^ s) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) +
            C₁ ^ 2 * Real.exp (-(c * (2 : ℝ) ^ s) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
          rw [hBsq]
          refine add_le_add ?_ le_rfl
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = Ktot * Real.exp (-(c * (2 : ℝ) ^ s) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
          dsimp only [Ktot]; ring
  have hgnn : 0 ≤ gowersNormPow s (prodMuOnVnK K h n) := gowersNormPow_nonneg s (by omega) _
  have hres := rpow_exp_superpoly_extract_35 (m := (2 : ℝ) ^ s) hgnn hKtot_pos (by positivity) hpow
  have hdiv : c * (2 : ℝ) ^ s / (2 : ℝ) ^ s = c := mul_div_cancel_right₀ c (by positivity)
  rwa [hdiv] at hres

theorem prodMuOnVnK_ZMod2_eq_prodMuOnVn {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n : ℕ) :
    prodMuOnVnK (ZMod 2) h n = Char2Chowla.Part25d2.prodMuOnVn h n := by
  funext g
  unfold prodMuOnVnK prodMuK Char2Chowla.Part25d2.prodMuOnVn
  congr 1
  exact Finset.prod_congr rfl (fun i _ => Char2Chowla.Part30c.muK_eq_muZMod2 _)

theorem muOnVnK_ZMod2_eq_muOnVn (n : ℕ) :
    muOnVnK (ZMod 2) n = Char2Chowla.Part25d2.muOnVn n := by
  funext g
  unfold muOnVnK Char2Chowla.Part25d2.muOnVn
  exact congrArg (Int.cast (R := ℝ)) (Char2Chowla.Part30c.muK_eq_muZMod2 _)

private theorem gowersNormPow_fintype_congr {G : Type*} [AddCommGroup G]
    (i₁ i₂ : Fintype G) (s : ℕ) (f : G → ℝ) :
    @gowersNormPow G _ i₁ s f = @gowersNormPow G _ i₂ s f := by
  rw [Subsingleton.elim i₁ i₂]

/-- **Arbitrary-Polynomial All-Order Gowers `U^s` Uniformity over `𝔽₂[X]`**. -/
theorem thm_arbitrary_poly_gowers_Us_F2 (s L : ℕ) (hs : 2 ≤ s) (hL : 1 ≤ L)
    (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ h : Fin L → (ZMod 2)[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
        (@gowersNormPow _ _ (inferInstance : Fintype (Polynomial.degreeLT (ZMod 2) n)) s
            (Char2Chowla.Part25d2.prodMuOnVn h n)) ^ ((1 : ℝ) / (2 ^ s : ℝ)) ≤
          C / (n : ℝ) ^ A := by
  obtain ⟨C, hCpos, hC⟩ := thm_arbitrary_poly_gowers_Us_Fq (K := ZMod 2) s L hs hL A hA
  refine ⟨C, hCpos, fun n hn2 h hinj hdeg => ?_⟩
  rw [← prodMuOnVnK_ZMod2_eq_prodMuOnVn,
    gowersNormPow_fintype_congr _ (fintypeDegreeLTK (ZMod 2) n)]
  exact hC n hn2 h hinj hdeg

/-- **Super-Polynomial All-Order Gowers `U^s` Uniformity over `𝔽₂[X]`**. -/
theorem thm_superpoly_gowers_Us_F2 (s L : ℕ) (hs : 2 ≤ s) (hL : 1 ≤ L) {c : ℝ}
    (hc : c < 1 / ((2 ^ (s - 1) : ℝ) * Real.log 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∀ h : Fin L → (ZMod 2)[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
        (@gowersNormPow _ _ (inferInstance : Fintype (Polynomial.degreeLT (ZMod 2) n)) s
            (Char2Chowla.Part25d2.prodMuOnVn h n)) ^ ((1 : ℝ) / (2 ^ s : ℝ)) ≤
          C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  obtain ⟨C, hCpos, hC⟩ := thm_superpoly_gowers_Us_Fq (K := ZMod 2) s L hs hL hc
  refine ⟨C, hCpos, fun n hn3 h hinj hdeg => ?_⟩
  rw [← prodMuOnVnK_ZMod2_eq_prodMuOnVn,
    gowersNormPow_fintype_congr _ (fintypeDegreeLTK (ZMod 2) n)]
  exact hC n hn3 h hinj hdeg

/-! ## §3. All-Degree `D ≥ 1` ANF Sarnak via Direct `(D - 1)`-Step Weyl Differencing -/

private def finSnocBoolEquiv_35 (r : ℕ) : (Fin (r + 1) → Bool) ≃ (Fin r → Bool) × Bool where
  toFun ω := (fun i => ω i.castSucc, ω (Fin.last r))
  invFun p := Fin.snoc (α := fun _ => Bool) p.1 p.2
  left_inv ω := by funext i; refine Fin.lastCases (by simp) (fun j => by simp) i
  right_inv p := by ext i <;> simp

private def finSnocGEquiv_35 {G : Type*} (r : ℕ) : (Fin (r + 1) → G) ≃ (Fin r → G) × G where
  toFun H := (fun i => H i.castSucc, H (Fin.last r))
  invFun p := Fin.snoc (α := fun _ => G) p.1 p.2
  left_inv H := by funext i; refine Fin.lastCases (by simp) (fun j => by simp) i
  right_inv p := by ext i <;> simp

private theorem iterDelta_snoc {G : Type*} [AddCommGroup G] {r : ℕ}
    (H' : Fin r → G) (h : G) (f : G → ℝ) (x : G) :
    iterDelta (Fin.snoc (α := fun _ => G) H' h) f x =
      iterDelta H' f x * iterDelta H' f (x + h) := by
  unfold iterDelta
  rw [← Equiv.prod_comp (finSnocBoolEquiv_35 r).symm, Fintype.prod_prod_type, Finset.prod_comm,
    Fintype.prod_bool, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl (fun ω' _ => ?_)
    congr 1; simp only [finSnocBoolEquiv_35, Equiv.coe_fn_symm_mk]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, add_zero]
  · refine Finset.prod_congr rfl (fun ω' _ => ?_)
    congr 1; simp only [finSnocBoolEquiv_35, Equiv.coe_fn_symm_mk]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte]; abel

/-- **Direct `r`-step Weyl Cauchy–Schwarz inequality** on any finite additive abelian group `G`:
`|𝔼_{x ∈ G} f(x)|^{2^r} ≤ 𝔼_{H' ∈ G^r} |𝔼_{x ∈ G} (iterDelta H' f)(x)|`. -/
theorem iter_weyl_cs_avg_le {G : Type*} [AddCommGroup G] [Fintype G]
    (r : ℕ) (f : G → ℝ) :
    |(1 / (Fintype.card G : ℝ)) * ∑ x : G, f x| ^ (2 ^ r) ≤
      (1 / (Fintype.card G : ℝ) ^ r) *
        ∑ H' : Fin r → G, |(1 / (Fintype.card G : ℝ)) * ∑ x : G, iterDelta H' f x| := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  induction r with
  | zero =>
    simp only [pow_zero, pow_one, div_one, one_mul]
    have huniq : (∑ H' : Fin 0 → G, |(1 / (Fintype.card G : ℝ)) * ∑ x : G, iterDelta H' f x|) =
        |(1 / (Fintype.card G : ℝ)) * ∑ x : G, iterDelta Fin.elim0 f x| := by
      rw [Finset.sum_eq_single Fin.elim0]
      · intro H' _ hne; exact absurd (funext (fun i => Fin.elim0 i)) hne
      · intro h; exact absurd (Finset.mem_univ Fin.elim0) h
    rw [huniq]
    have hidel : ∀ x : G, iterDelta (Fin.elim0 : Fin 0 → G) f x = f x := fun x => by
      unfold iterDelta
      rw [Finset.prod_eq_single (Fin.elim0 : Fin 0 → Bool)]
      · simp
      · intro ω _ hne; exact absurd (funext (fun i => Fin.elim0 i)) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hidel]; exact le_rfl
  | succ r ih =>
    have hsq := pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) ih 2
    rw [← pow_mul, ← pow_succ] at hsq
    have hcs_H : ((1 / (Fintype.card G : ℝ) ^ r) *
          ∑ H' : Fin r → G, |(1 / (Fintype.card G : ℝ)) * ∑ x : G, iterDelta H' f x|) ^ 2 ≤
        (1 / (Fintype.card G : ℝ) ^ r) *
          ∑ H' : Fin r → G, ((1 / (Fintype.card G : ℝ)) * ∑ x : G, iterDelta H' f x) ^ 2 := by
      rw [mul_pow, _root_.one_div_pow]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r → G))
        (fun _ => (1 : ℝ))
        (fun H' => |(1 / (Fintype.card G : ℝ)) * ∑ x : G, iterDelta H' f x|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs] at hcs
      have hcard_cast : ((Fintype.card G ^ r : ℕ) : ℝ) = (Fintype.card G : ℝ) ^ r := by push_cast; rfl
      rw [hcard_cast] at hcs
      calc (1 / ((Fintype.card G : ℝ) ^ r) ^ 2) *
            (∑ H' : Fin r → G, |(1 / (Fintype.card G : ℝ)) * ∑ x : G, iterDelta H' f x|) ^ 2
          ≤ (1 / ((Fintype.card G : ℝ) ^ r) ^ 2) *
            ((Fintype.card G : ℝ) ^ r *
              ∑ H' : Fin r → G, ((1 / (Fintype.card G : ℝ)) * ∑ x : G, iterDelta H' f x) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (1 / (Fintype.card G : ℝ) ^ r) *
            ∑ H' : Fin r → G, ((1 / (Fintype.card G : ℝ)) * ∑ x : G, iterDelta H' f x) ^ 2 := by
            field_simp [hGpos.ne']
    have hstep_each : ∀ H' : Fin r → G,
        ((1 / (Fintype.card G : ℝ)) * ∑ x : G, iterDelta H' f x) ^ 2 ≤
        (1 / (Fintype.card G : ℝ)) * ∑ h : G,
          |(1 / (Fintype.card G : ℝ)) * ∑ x : G, iterDelta (Fin.snoc (α := fun _ => G) H' h) f x| := fun H' => by
      have hid : ((1 / (Fintype.card G : ℝ)) * ∑ x : G, iterDelta H' f x) ^ 2 =
          (1 / (Fintype.card G : ℝ)) * ∑ h : G,
            ((1 / (Fintype.card G : ℝ)) * ∑ x : G, iterDelta (Fin.snoc (α := fun _ => G) H' h) f x) := by
        rw [mul_pow, _root_.one_div_pow, sq (∑ x : G, iterDelta H' f x), Finset.sum_mul]
        have hshift : (∑ x : G, iterDelta H' f x * ∑ y : G, iterDelta H' f y) =
            ∑ h : G, ∑ x : G, iterDelta (Fin.snoc (α := fun _ => G) H' h) f x := by
          have h1 : ∀ x : G, iterDelta H' f x * ∑ y : G, iterDelta H' f y =
              ∑ h : G, iterDelta (Fin.snoc (α := fun _ => G) H' h) f x := fun x => by
            rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft x)]
            exact Finset.sum_congr rfl (fun h _ => (iterDelta_snoc H' h f x).symm)
          simp_rw [h1]; exact Finset.sum_comm
        rw [hshift, ← Finset.mul_sum, ← mul_assoc, one_div_mul_one_div, sq]
      rw [hid]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun h _ => le_abs_self _)) (by positivity)
    refine (hsq.trans hcs_H).trans ?_
    calc (1 / (Fintype.card G : ℝ) ^ r) *
          ∑ H' : Fin r → G, ((1 / (Fintype.card G : ℝ)) * ∑ x : G, iterDelta H' f x) ^ 2
        ≤ (1 / (Fintype.card G : ℝ) ^ r) *
          ∑ H' : Fin r → G, (1 / (Fintype.card G : ℝ)) * ∑ h : G,
            |(1 / (Fintype.card G : ℝ)) * ∑ x : G, iterDelta (Fin.snoc (α := fun _ => G) H' h) f x| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun H' _ => hstep_each H')) (by positivity)
      _ = (1 / (Fintype.card G : ℝ) ^ (r + 1)) *
          ∑ H' : Fin r → G, ∑ h : G,
            |(1 / (Fintype.card G : ℝ)) * ∑ x : G, iterDelta (Fin.snoc (α := fun _ => G) H' h) f x| := by
          rw [← Finset.mul_sum, ← mul_assoc, one_div_mul_one_div, pow_succ]
      _ = (1 / (Fintype.card G : ℝ) ^ (r + 1)) *
          ∑ H : Fin (r + 1) → G, |(1 / (Fintype.card G : ℝ)) * ∑ x : G, iterDelta H f x| := by
          congr 1
          rw [← Equiv.sum_comp (finSnocGEquiv_35 r).symm, Fintype.sum_prod_type]
          rfl

/-- Iterated additive Boolean difference `Δ_{H'} Ψ(x) = ∑_{ω : Fin r → Bool} Ψ(x + ∑ ω_i H'_i)`. -/
def iterDiffZ2 {G : Type*} [AddCommGroup G] {r : ℕ} (H' : Fin r → G)
    (Ψ : G → ZMod 2) (x : G) : ZMod 2 :=
  ∑ ω : Fin r → Bool, Ψ (x + ∑ i : Fin r, if ω i then H' i else 0)

private theorem iterDiffZ2_snoc {G : Type*} [AddCommGroup G] {r : ℕ}
    (H' : Fin r → G) (h : G) (Ψ : G → ZMod 2) (x : G) :
    iterDiffZ2 (Fin.snoc (α := fun _ => G) H' h) Ψ x =
      iterDiffZ2 H' (fun y => Ψ (y + h) - Ψ y) x := by
  unfold iterDiffZ2
  rw [← Equiv.sum_comp (finSnocBoolEquiv_35 r).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun ω' _ => ?_)
  rw [Fintype.sum_bool]
  dsimp only
  have hsub : ∀ a b : ZMod 2, a - b = a + b := by decide
  rw [hsub]
  congr 1
  · congr 1; simp only [finSnocBoolEquiv_35, Equiv.coe_fn_symm_mk]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte]; abel
  · congr 1; simp only [finSnocBoolEquiv_35, Equiv.coe_fn_symm_mk]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, add_zero]

private theorem iterDiffZ2_anf_deg_le_one {G : Type*} [AddCommGroup G] :
    ∀ {r : ℕ} (H' : Fin r → G) {Ψ : G → ZMod 2},
      ANFDegreeLe (r + 1) Ψ → ANFDegreeLe 1 (iterDiffZ2 H' Ψ)
  | 0, H', Ψ, hΨ => by
    have heq : iterDiffZ2 H' Ψ = Ψ := by
      funext x; unfold iterDiffZ2
      rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Bool)]
      · simp
      · intro ω _ hne; exact absurd (funext (fun i => Fin.elim0 i)) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    rwa [heq]
  | r + 1, H', Ψ, hΨ => by
    have hsnoc : H' = Fin.snoc (α := fun _ => G) (fun i => H' i.castSucc) (H' (Fin.last r)) := by
      funext i; refine Fin.lastCases (by simp) (fun j => by simp) i
    rw [hsnoc]
    have heq : iterDiffZ2 (Fin.snoc (α := fun _ => G) (fun i => H' i.castSucc) (H' (Fin.last r))) Ψ =
        iterDiffZ2 (fun i => H' i.castSucc) (fun y => Ψ (y + H' (Fin.last r)) - Ψ y) := by
      funext x; exact iterDiffZ2_snoc _ _ _ _
    rw [heq]
    exact iterDiffZ2_anf_deg_le_one (fun i => H' i.castSucc)
      (Char2Chowla.Part25b1.anf_diff_step_decreases_deg hΨ (H' (Fin.last r)))

/-- Any function `Ψ : G → ZMod 2` with `ANFDegreeLe 1 Ψ` is affine: `x ↦ Ψ x - Ψ 0` is an
`AddMonoidHom G (ZMod 2)`. -/
def addHomOfANFDegLeOne {G : Type*} [AddCommGroup G] {Ψ : G → ZMod 2}
    (hΨ : ANFDegreeLe 1 Ψ) : G →+ ZMod 2 where
  toFun x := Ψ x - Ψ 0
  map_zero' := sub_self (Ψ 0)
  map_add' a b := by
    have h := hΨ (fun i : Fin 2 => if i = 0 then a else b) 0
    let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun f => (f 0, f 1),
        invFun := fun p i => if i = 0 then p.1 else p.2,
        left_inv := fun f => by funext i; fin_cases i <;> rfl,
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type] at h
    have h4 : Ψ (a + b) + Ψ a + (Ψ b + Ψ 0) = 0 := by
      simpa [e2, Fintype.sum_bool, Fin.sum_univ_two] using h
    generalize h0 : Ψ 0 = c0 at h4 ⊢
    generalize ha : Ψ a = ca at h4 ⊢
    generalize hb : Ψ b = cb at h4 ⊢
    generalize hab : Ψ (a + b) = cab at h4 ⊢
    fin_cases c0 <;> fin_cases ca <;> fin_cases cb <;> fin_cases cab <;>
      first | rfl | exact absurd h4 (by decide)

private theorem prod_signZ2_eq_walshSign_sum {ι : Type*} (S : Finset ι) (g : ι → ZMod 2) :
    (∏ i ∈ S, (signZ2 (g i) : ℝ)) = walshSign (∑ i ∈ S, g i) := by
  induction S using Finset.induction_on with
  | empty => simp [walshSign_zero]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, walshSign_add, ih]
    congr 1; unfold signZ2 walshSign; split_ifs <;> norm_num

/-- **Unified Direct `(D - 1)`-Step Weyl Master Reduction for ANF Sarnak (`D ≥ 1`) over Any `𝔽_{2^r}[X]`**:
bounds `|fullSpacePhaseCorrK K h n Φ|^{2^{D-1}}` directly by `L^2 2^{D-1} / q^n + B`, where `B` is
the uniform moving-shift Walsh `L^∞` bound at multiplicity `L * 2^{D-1}`. -/
theorem abs_fullSpacePhaseCorrK_pow_le_of_walsh_bound {D L n : ℕ} (hD : 1 ≤ D) (hn1 : 1 ≤ n)
    {h : Fin L → K[X]} (hinj : Function.Injective h) (hdeg : ∀ i, (h i).natDegree < n)
    {Φ : K[X] → ZMod 2} (hΦ : ANFDegreeLe D Φ)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ shifts : Fin (L * 2 ^ (D - 1)) → K[X], Function.Injective shifts →
      (∀ i, (shifts i).natDegree < n) → ∀ γ : K[X] →+ ZMod 2,
        |fullSpaceWalshCorrK K shifts n γ| ≤ B) :
    |fullSpacePhaseCorrK K h n Φ| ^ (2 ^ (D - 1)) ≤
      ((L * L * 2 ^ (D - 1) : ℕ) : ℝ) / (qK K : ℝ) ^ n + B := by
  set r := D - 1
  have hrD : r + 1 = D := by omega
  let G := Polynomial.degreeLT K n
  have hGcard : (Fintype.card G : ℝ) = (qK K : ℝ) ^ n := by exact_mod_cast card_degreeLTK (K := K) n
  have hq_pos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  let Ψ : G → ZMod 2 := fun g => Φ (Polynomial.X ^ n + g.1)
  have hΨ_anf : ANFDegreeLe (r + 1) Ψ := by
    rw [hrD]
    have hcomp : Ψ = (fun F => Φ (F + Polynomial.X ^ n)) ∘ (Polynomial.degreeLT K n).subtype.toAddMonoidHom := by
      funext g; exact congrArg Φ (add_comm _ _)
    rw [hcomp]
    exact Char2Chowla.Part25b1.anf_comp_addHom _ (Char2Chowla.Part25b1.anf_comp_add_const hΦ (Polynomial.X ^ n))
  let f : G → ℝ := fun g => (signZ2 (Ψ g) : ℝ) * prodMuOnVnK K h n g
  have hf_eq : fullSpacePhaseCorrK K h n Φ = (1 / (Fintype.card G : ℝ)) * ∑ g : G, f g := by
    rw [hGcard]
    unfold fullSpacePhaseCorrK
    congr 1
    rw [Int.cast_sum]
    symm
    refine Fintype.sum_equiv (SuperPolyChar2.Part32d.monicOfDegLT (K := K) n) _ _ (fun g => ?_)
    dsimp only [f, Ψ, prodMuOnVnK, prodMuK]
    have hmon : (SuperPolyChar2.Part32d.monicOfDegLT (K := K) n g).1 = Polynomial.X ^ n + g.1 := rfl
    rw [hmon, Int.cast_mul, mul_comm]
  rw [hf_eq]
  have hcs := iter_weyl_cs_avg_le r f
  refine hcs.trans ?_
  rw [hGcard]
  set Bad := (Finset.univ : Finset (Fin r → G)).filter (fun H' => ¬ Function.Injective (flatShiftsK h H'))
  set Good := (Finset.univ : Finset (Fin r → G)).filter (fun H' => Function.Injective (flatShiftsK h H'))
  have hpart : (∑ H' : Fin r → G, |(1 / (qK K : ℝ) ^ n) * ∑ x : G, iterDelta H' f x|) =
      (∑ H' ∈ Bad, |(1 / (qK K : ℝ) ^ n) * ∑ x : G, iterDelta H' f x|) +
      (∑ H' ∈ Good, |(1 / (qK K : ℝ) ^ n) * ∑ x : G, iterDelta H' f x|) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun H' => Function.Injective (flatShiftsK h H')) _).symm
  rw [hpart, mul_add]
  have hf_le1 : ∀ g : G, |f g| ≤ 1 := fun g => by
    dsimp only [f]; rw [abs_mul]
    have hs1 : |(signZ2 (Ψ g) : ℝ)| = 1 := by unfold signZ2; split_ifs <;> norm_num
    rw [hs1, one_mul]; exact abs_prodMuOnVnK_le_one h n g
  have hBad_b : (1 / ((qK K : ℝ) ^ n) ^ r) * ∑ H' ∈ Bad, |(1 / (qK K : ℝ) ^ n) * ∑ x : G, iterDelta H' f x| ≤
      ((L * L * 2 ^ r : ℕ) : ℝ) / (qK K : ℝ) ^ n := by
    have htriv : ∀ H' : Fin r → G, |(1 / (qK K : ℝ) ^ n) * ∑ x : G, iterDelta H' f x| ≤ 1 := fun H' => by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (qK K : ℝ) ^ n)]
      calc _ ≤ (1 / (qK K : ℝ) ^ n) * ∑ _x : G, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum (fun x _ => abs_finset_prod_le_one_35 Finset.univ _ (fun _ _ => hf_le1 _))))
              (by positivity)
        _ = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hGcard]
            field_simp [hq_pos.ne']
    have h1 : (1 / ((qK K : ℝ) ^ n) ^ r) * ∑ H' ∈ Bad, |(1 / (qK K : ℝ) ^ n) * ∑ x : G, iterDelta H' f x| ≤
        (Bad.card : ℝ) / ((qK K : ℝ) ^ n) ^ r := by
      rw [one_div_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact (Finset.sum_le_sum (fun H' _ => htriv H')).trans_eq (by simp)
    exact h1.trans (bad_shift_tuple_density_le_K hinj)
  have hGood_b : (1 / ((qK K : ℝ) ^ n) ^ r) * ∑ H' ∈ Good, |(1 / (qK K : ℝ) ^ n) * ∑ x : G, iterDelta H' f x| ≤ B := by
    have hpt : ∀ H' ∈ Good, |(1 / (qK K : ℝ) ^ n) * ∑ x : G, iterDelta H' f x| ≤ B := fun H' hH' => by
      have h1_anf : ANFDegreeLe 1 (iterDiffZ2 H' Ψ) := iterDiffZ2_anf_deg_le_one H' hΨ_anf
      let γ : G →+ ZMod 2 := addHomOfANFDegLeOne h1_anf
      have hdecomp : ∀ x : G, iterDelta H' f x =
          walshSign (iterDiffZ2 H' Ψ 0) * (walshSign (γ x) * iterDelta H' (prodMuOnVnK K h n) x) := fun x => by
        unfold iterDelta; dsimp only [f]
        rw [Finset.prod_mul_distrib, prod_signZ2_eq_walshSign_sum]
        change walshSign (iterDiffZ2 H' Ψ x) * _ = _
        have hlin : iterDiffZ2 H' Ψ x = iterDiffZ2 H' Ψ 0 + γ x := by
          dsimp only [γ, addHomOfANFDegLeOne, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          have : ∀ a b : ZMod 2, a = b + (a - b) := by decide
          exact this _ _
        rw [hlin, walshSign_add, mul_assoc]
      simp_rw [hdecomp, ← Finset.mul_sum]
      have hconst_abs : |walshSign (iterDiffZ2 H' Ψ 0)| = 1 := by
        unfold walshSign; split_ifs <;> norm_num
      rw [show (1 / (qK K : ℝ) ^ n) * (walshSign (iterDiffZ2 H' Ψ 0) *
            ∑ x : G, walshSign (γ x) * iterDelta H' (prodMuOnVnK K h n) x) =
          walshSign (iterDiffZ2 H' Ψ 0) *
            ((1 / (Fintype.card G : ℝ)) * ∑ x : G, walshSign (γ x) * iterDelta H' (prodMuOnVnK K h n) x) by
          rw [hGcard]; ring]
      rw [abs_mul, hconst_abs, one_mul]
      change |walshHat (iterDelta H' (prodMuOnVnK K h n)) γ| ≤ B
      rw [walshHat_iterDelta_eq_fullSpaceWalshCorrK]
      exact hB (flatShiftsK h H') (Finset.mem_filter.mp hH').2
        (flatShiftsK_natDegree_lt hn1 hdeg H') (extendCharFromDegreeLTK n γ)
    have hcard_le : (Good.card : ℝ) ≤ ((qK K : ℝ) ^ n) ^ r := by
      have hnat : Good.card ≤ Fintype.card (Fin r → G) := Finset.card_le_univ Good
      have hfc : Fintype.card (Fin r → G) = (qK K ^ n) ^ r := by
        rw [Fintype.card_fun, Fintype.card_fin]
        exact congrArg (· ^ r) (card_degreeLTK (K := K) n)
      rw [hfc] at hnat; exact_mod_cast hnat
    calc _ ≤ (1 / ((qK K : ℝ) ^ n) ^ r) * ∑ _H' ∈ Good, B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ = ((Good.card : ℝ) / ((qK K : ℝ) ^ n) ^ r) * B := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard_le) hB_nn
      _ = B := one_mul _
  exact add_le_add hBad_b hGood_b

/-- **Arbitrary-Polynomial All-Degree `D ≥ 1` ANF Sarnak over Every `𝔽_{2^r}[X]`**:
uniformly over all injective moving shifts `deg (h i) < n` and all `Φ : K[X] → ZMod 2` with
`ANFDegreeLe D Φ`, `|fullSpacePhaseCorrK K h n Φ| ≤ C / n^A`. -/
theorem thm_arbitrary_poly_anf_sarnak_Fq {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (D L : ℕ) (hD : 1 ≤ D) (hL : 1 ≤ L) (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ h : Fin L → K[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
      ∀ Φ : K[X] → ZMod 2, ANFDegreeLe D Φ →
        |fullSpacePhaseCorrK K h n Φ| ≤ C / (n : ℝ) ^ A := by
  have hk_pos : 1 ≤ L * 2 ^ (D - 1) := Nat.mul_pos hL (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
  have hAm_pos : 1 ≤ A * 2 ^ (D - 1) := Nat.mul_pos hA (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
  obtain ⟨C₁, hC₁pos, hC₁⟩ :=
    thm_uniform_moving_shift_walsh_poly_power_Fq (K := K) (k := L * 2 ^ (D - 1)) hk_pos
      (A * 2 ^ (D - 1)) hAm_pos
  obtain ⟨C₂, hC₂pos, hC₂⟩ := inv_qpow_le_inv_pow_35 K (A * 2 ^ (D - 1)) hAm_pos
  set Ktot : ℝ := ((L * L * 2 ^ (D - 1) : ℕ) : ℝ) * C₂ + C₁
  have hKtot_pos : 0 < Ktot := by dsimp only [Ktot]; positivity
  refine ⟨Ktot ^ ((1 : ℝ) / (2 ^ (D - 1) : ℝ)), Real.rpow_pos_of_pos hKtot_pos _,
    fun n hn2 h hinj hdeg Φ hΦ => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hB := abs_fullSpacePhaseCorrK_pow_le_of_walsh_bound hD hn1 hinj hdeg hΦ
    (B := C₁ / (n : ℝ) ^ (A * 2 ^ (D - 1))) (by positivity)
    (fun shifts hsinj hsdeg γ => hC₁ n hn2 shifts hsinj hsdeg γ)
  have hpow : |fullSpacePhaseCorrK K h n Φ| ^ (2 ^ (D - 1)) ≤
      Ktot / (n : ℝ) ^ (A * 2 ^ (D - 1)) := by
    have hinv := hC₂ n hn1
    calc |fullSpacePhaseCorrK K h n Φ| ^ (2 ^ (D - 1))
        ≤ ((L * L * 2 ^ (D - 1) : ℕ) : ℝ) / (qK K : ℝ) ^ n +
            C₁ / (n : ℝ) ^ (A * 2 ^ (D - 1)) := hB
      _ ≤ (((L * L * 2 ^ (D - 1) : ℕ) : ℝ) * C₂) / (n : ℝ) ^ (A * 2 ^ (D - 1)) +
            C₁ / (n : ℝ) ^ (A * 2 ^ (D - 1)) := by
          refine add_le_add ?_ le_rfl
          calc ((L * L * 2 ^ (D - 1) : ℕ) : ℝ) / (qK K : ℝ) ^ n
              = ((L * L * 2 ^ (D - 1) : ℕ) : ℝ) * (1 / (qK K : ℝ) ^ n) := by ring
            _ ≤ ((L * L * 2 ^ (D - 1) : ℕ) : ℝ) * (C₂ / (n : ℝ) ^ (A * 2 ^ (D - 1))) :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = (((L * L * 2 ^ (D - 1) : ℕ) : ℝ) * C₂) / (n : ℝ) ^ (A * 2 ^ (D - 1)) := by ring
      _ = Ktot / (n : ℝ) ^ (A * 2 ^ (D - 1)) := by dsimp only [Ktot]; rw [← add_div]
  have hroot := rpow_inv_pow_extract_35 (m := 2 ^ (D - 1))
    (pow_nonneg (abs_nonneg _) _) hKtot_pos hn1
    (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))) hpow
  rw [← Real.rpow_natCast |fullSpacePhaseCorrK K h n Φ| (2 ^ (D - 1)),
    ← Real.rpow_mul (abs_nonneg _),
    mul_one_div_cancel (by positivity : ((2 ^ (D - 1) : ℕ) : ℝ) ≠ 0),
    Real.rpow_one] at hroot
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hroot

/-- **Super-Polynomial All-Degree `D ≥ 1` ANF Sarnak over Every `𝔽_{2^r}[X]` (Direct `(D - 1)`-Step Weyl Route)**:
for every `D ≥ 1`, `L ≥ 1`, and every `c < 1 / (2^{D-1} log 2)`, uniformly over all injective
moving shifts `h : Fin L → K[X]` with `deg (h i) < n` and all `Φ : K[X] → ZMod 2` with
`ANFDegreeLe D Φ`:
`|fullSpacePhaseCorrK K h n Φ| ≤ C * exp(-c (log n) (log log n))` for all `n ≥ 3`. -/
theorem thm_superpoly_anf_sarnak_Fq {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (D L : ℕ) (hD : 1 ≤ D) (hL : 1 ≤ L) {c : ℝ}
    (hc : c < 1 / ((2 ^ (D - 1) : ℝ) * Real.log 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∀ h : Fin L → K[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
      ∀ Φ : K[X] → ZMod 2, ANFDegreeLe D Φ →
        |fullSpacePhaseCorrK K h n Φ| ≤
          C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hk_pos : 1 ≤ L * 2 ^ (D - 1) := Nat.mul_pos hL (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2dm1_pos : (0 : ℝ) < (2 : ℝ) ^ (D - 1) := by positivity
  set c₀ : ℝ := c * (2 : ℝ) ^ (D - 1)
  have hc₀ : c₀ < 1 / Real.log 2 := by
    dsimp only [c₀]
    have h1 := (lt_div_iff₀ (mul_pos h2dm1_pos hlog2_pos)).mp hc
    rw [lt_div_iff₀ hlog2_pos]
    linarith only [h1]
  obtain ⟨C₁, hC₁pos, hC₁⟩ :=
    thm_uniform_moving_shift_walsh_superpoly_Fq (K := K) (k := L * 2 ^ (D - 1)) hk_pos hc₀
  obtain ⟨C₂, hC₂pos, hC₂⟩ := inv_qpow_le_exp_superpoly_35 K c₀
  set Ktot : ℝ := ((L * L * 2 ^ (D - 1) : ℕ) : ℝ) * C₂ + C₁
  have hKtot_pos : 0 < Ktot := by dsimp only [Ktot]; positivity
  refine ⟨Ktot ^ ((1 : ℝ) / (2 ^ (D - 1) : ℝ)), Real.rpow_pos_of_pos hKtot_pos _,
    fun n hn3 h hinj hdeg Φ hΦ => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hB := abs_fullSpacePhaseCorrK_pow_le_of_walsh_bound hD hn1 hinj hdeg hΦ
    (B := C₁ * Real.exp (-c₀ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))))
    (by positivity) (fun shifts hsinj hsdeg γ => hC₁ n hn3 shifts hsinj hsdeg γ)
  have hpow : |fullSpacePhaseCorrK K h n Φ| ^ (2 ^ (D - 1)) ≤
      Ktot * Real.exp (-c₀ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    have hinv := hC₂ n hn3
    calc |fullSpacePhaseCorrK K h n Φ| ^ (2 ^ (D - 1))
        ≤ ((L * L * 2 ^ (D - 1) : ℕ) : ℝ) / (qK K : ℝ) ^ n +
            C₁ * Real.exp (-c₀ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := hB
      _ ≤ ((L * L * 2 ^ (D - 1) : ℕ) : ℝ) *
            (C₂ * Real.exp (-c₀ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) +
            C₁ * Real.exp (-c₀ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
          refine add_le_add ?_ le_rfl
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = Ktot * Real.exp (-c₀ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
          dsimp only [Ktot]; ring
  have hroot := rpow_exp_superpoly_extract_35 (m := (2 : ℝ) ^ (D - 1))
    (pow_nonneg (abs_nonneg _) _) hKtot_pos h2dm1_pos hpow
  rw [← Real.rpow_natCast |fullSpacePhaseCorrK K h n Φ| (2 ^ (D - 1)),
    ← Real.rpow_mul (abs_nonneg _), Nat.cast_pow, Nat.cast_ofNat,
    mul_one_div_cancel h2dm1_pos.ne', Real.rpow_one] at hroot
  have hdiv : c₀ / (2 : ℝ) ^ (D - 1) = c := mul_div_cancel_right₀ c h2dm1_pos.ne'
  rwa [hdiv] at hroot

/-- **Arbitrary-Polynomial All-Degree `D ≥ 1` ANF Sarnak over `𝔽₂[X]`**. -/
theorem thm_arbitrary_poly_anf_sarnak_F2 (D L : ℕ) (hD : 1 ≤ D) (hL : 1 ≤ L)
    (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ h : Fin L → (ZMod 2)[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
      ∀ Φ : (ZMod 2)[X] → ZMod 2, ANFDegreeLe D Φ →
        |fullSpacePhaseCorrK (ZMod 2) h n Φ| ≤ C / (n : ℝ) ^ A :=
  thm_arbitrary_poly_anf_sarnak_Fq (K := ZMod 2) D L hD hL A hA

/-- **Super-Polynomial All-Degree `D ≥ 1` ANF Sarnak over `𝔽₂[X]`**. -/
theorem thm_superpoly_anf_sarnak_F2 (D L : ℕ) (hD : 1 ≤ D) (hL : 1 ≤ L) {c : ℝ}
    (hc : c < 1 / ((2 ^ (D - 1) : ℝ) * Real.log 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∀ h : Fin L → (ZMod 2)[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
      ∀ Φ : (ZMod 2)[X] → ZMod 2, ANFDegreeLe D Φ →
        |fullSpacePhaseCorrK (ZMod 2) h n Φ| ≤
          C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
  thm_superpoly_anf_sarnak_Fq (K := ZMod 2) D L hD hL hc

/-! ## §4. Finite-Complexity Generalized von Neumann over `𝔽₂[X]` -/

private theorem abs_linearConfigAvg_mu_le_one {t d : ℕ} (Ψ : PolyAffineSystem t d) (n : ℕ) :
    |linearConfigAvg Ψ n (fun _ x => (Char2Chowla.Part5.muZMod2 x : ℝ))| ≤ 1 := by
  unfold linearConfigAvg
  rw [abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ (1 / ((2 : ℝ) ^ n) ^ d) * ∑ _y : Fin d → Polynomial.degreeLT (ZMod 2) n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun y _ =>
          abs_finset_prod_le_one_35 Finset.univ _
            (fun i _ => by dsimp only; exact_mod_cast Char2Chowla.Part17a.abs_muZMod2_le_one _))))
          (by positivity)
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Char2Chowla.Part16.card_degreeLT_zmod2, nsmul_eq_mul, mul_one]
        push_cast; field_simp

/-- **Arbitrary-Polynomial Finite-Complexity Generalized von Neumann over `𝔽₂[X]`**:
for every complexity `s ≥ 1`, every polynomial affine system `Ψ` with `HasCSComplexityLe Ψ s`,
and every `A ≥ 1`, `|linearConfigAvg Ψ n μ| ≤ C / n^A` for all `n ≥ 2`. -/
theorem thm_arbitrary_poly_gvn_F2 {t d s : ℕ} (hs : 1 ≤ s)
    (Ψ : PolyAffineSystem t d) (hcomp : HasCSComplexityLe Ψ s)
    (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |linearConfigAvg Ψ n (fun _ x => (Char2Chowla.Part5.muZMod2 x : ℝ))| ≤
        C / (n : ℝ) ^ A := by
  obtain ⟨N₀, K_gvn, hKpos, hGvN⟩ := thm_poly_generalized_von_neumann hs Ψ hcomp
  obtain ⟨Cμ, hCμ_pos, hCμ⟩ := thm_arbitrary_poly_gowers_Us_F2 (s + 1) 1 (by omega) le_rfl A hA
  set C : ℝ := K_gvn * Cμ + ((max N₀ 2 : ℕ) : ℝ) ^ A
  refine ⟨C, by dsimp only [C]; positivity, fun n hn2 => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases hsmall : n < N₀
  · have htriv := abs_linearConfigAvg_mu_le_one Ψ n
    have hpow : (n : ℝ) ^ A ≤ C := by
      have hle : (n : ℝ) ≤ ((max N₀ 2 : ℕ) : ℝ) := by exact_mod_cast le_trans (le_of_lt hsmall) (le_max_left N₀ 2)
      calc (n : ℝ) ^ A ≤ ((max N₀ 2 : ℕ) : ℝ) ^ A := pow_le_pow_left₀ hn_pos.le hle A
        _ ≤ C := by dsimp only [C]; linarith [mul_pos hKpos hCμ_pos]
    exact htriv.trans ((one_le_div (pow_pos hn_pos A)).mpr hpow)
  · push Not at hsmall
    have h1 := hGvN n hsmall (fun _ x => (Char2Chowla.Part5.muZMod2 x : ℝ))
      (fun _ x => by exact_mod_cast Char2Chowla.Part17a.abs_muZMod2_le_one x)
    have h2 := hCμ (n + sysDegShift Ψ) (by omega) (fun _ : Fin 1 => (0 : (ZMod 2)[X]))
      (fun i j _ => Subsingleton.elim i j) (fun _ => by simp; omega)
    have hmu_eq : (fun g : Polynomial.degreeLT (ZMod 2) (n + sysDegShift Ψ) =>
        (Char2Chowla.Part5.muZMod2 (Polynomial.X ^ (n + sysDegShift Ψ) + g.1) : ℝ)) =
        Char2Chowla.Part25d2.prodMuOnVn (fun _ : Fin 1 => (0 : (ZMod 2)[X])) (n + sysDegShift Ψ) := by
      funext g; simp [Char2Chowla.Part25d2.prodMuOnVn]
    rw [hmu_eq] at h1
    have hmono : Cμ / ((n + sysDegShift Ψ : ℕ) : ℝ) ^ A ≤ Cμ / (n : ℝ) ^ A :=
      div_le_div_of_nonneg_left hCμ_pos.le (pow_pos hn_pos A)
        (pow_le_pow_left₀ hn_pos.le (by exact_mod_cast Nat.le_add_right n (sysDegShift Ψ)) A)
    calc |linearConfigAvg Ψ n (fun _ x => (Char2Chowla.Part5.muZMod2 x : ℝ))|
        ≤ K_gvn * (Cμ / ((n + sysDegShift Ψ : ℕ) : ℝ) ^ A) := h1.trans (mul_le_mul_of_nonneg_left h2 hKpos.le)
      _ ≤ K_gvn * (Cμ / (n : ℝ) ^ A) := mul_le_mul_of_nonneg_left hmono hKpos.le
      _ = (K_gvn * Cμ) / (n : ℝ) ^ A := by ring
      _ ≤ C / (n : ℝ) ^ A := div_le_div_of_nonneg_right
          (by dsimp only [C]; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (max N₀ 2)) A])
          (by positivity)

/-- **Super-Polynomial Finite-Complexity Generalized von Neumann over `𝔽₂[X]`**:
for every complexity `s ≥ 1`, every polynomial affine system `Ψ` with `HasCSComplexityLe Ψ s`,
and every `c < 1 / (2^s log 2)`,
`|linearConfigAvg Ψ n μ| ≤ C * exp(-c (log n) (log log n))` for all `n ≥ 3`. -/
theorem thm_superpoly_gvn_F2 {t d s : ℕ} (hs : 1 ≤ s)
    (Ψ : PolyAffineSystem t d) (hcomp : HasCSComplexityLe Ψ s)
    {c : ℝ} (hc : c < 1 / ((2 ^ s : ℝ) * Real.log 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      |linearConfigAvg Ψ n (fun _ x => (Char2Chowla.Part5.muZMod2 x : ℝ))| ≤
        C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set c' : ℝ := max c (1 / (2 * (2 ^ s : ℝ) * Real.log 2))
  have hc'_pos : 0 < c' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hc_le_c' : c ≤ c' := le_max_left _ _
  have hc'_lt : c' < 1 / ((2 ^ ((s + 1) - 1) : ℝ) * Real.log 2) := by
    simp only [Nat.add_sub_cancel]
    refine max_lt hc ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpos : (0 : ℝ) < (2 ^ s : ℝ) * Real.log 2 := by positivity
    linarith only [hpos]
  obtain ⟨N₀, K_gvn, hKpos, hGvN⟩ := thm_poly_generalized_von_neumann hs Ψ hcomp
  obtain ⟨Cμ, hCμ_pos, hCμ⟩ := thm_superpoly_gowers_Us_F2 (s + 1) 1 (by omega) le_rfl hc'_lt
  set M₀ : ℕ := max N₀ 3
  have hM0_ge3 : 3 ≤ M₀ := le_max_right N₀ 3
  set C : ℝ := K_gvn * Cμ + Real.exp (c' * Real.log (M₀ : ℝ) * Real.log (Real.log (M₀ : ℝ)))
  refine ⟨C, by dsimp only [C]; positivity, fun n hn3 => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := log_n_gt_one_of_ge_three_35 hn3
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn_gt1]
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  have hexp_cc' : Real.exp (-c' * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
      Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le_c' hlogn_pos.le) hll_pos.le
    linarith only [h1]
  by_cases hsmall : n < N₀
  · have htriv := abs_linearConfigAvg_mu_le_one Ψ n
    have hn_le_M0 : (n : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast le_trans (le_of_lt hsmall) (le_max_left N₀ 3)
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (M₀ : ℝ) := Real.log_le_log hn_pos hn_le_M0
    have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (M₀ : ℝ)) :=
      Real.log_le_log hlogn_pos hlog_le
    have hprod_le : c' * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        c' * Real.log (M₀ : ℝ) * Real.log (Real.log (M₀ : ℝ)) := by
      have hMlog_pos : 0 < Real.log (M₀ : ℝ) := lt_of_lt_of_le hlogn_pos hlog_le
      calc c' * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))
          ≤ c' * Real.log (M₀ : ℝ) * Real.log (Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hc'_pos.le) hll_pos.le
        _ ≤ c' * Real.log (M₀ : ℝ) * Real.log (Real.log (M₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hll_le (mul_nonneg hc'_pos.le hMlog_pos.le)
    have h1_le : (1 : ℝ) ≤ Real.exp (c' * Real.log (M₀ : ℝ) * Real.log (Real.log (M₀ : ℝ))) *
        Real.exp (-c' * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith only [hprod_le])
    calc |linearConfigAvg Ψ n (fun _ x => (Char2Chowla.Part5.muZMod2 x : ℝ))|
        ≤ 1 := htriv
      _ ≤ Real.exp (c' * Real.log (M₀ : ℝ) * Real.log (Real.log (M₀ : ℝ))) *
            Real.exp (-c' * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := h1_le
      _ ≤ C * Real.exp (-c' * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith [mul_pos hKpos hCμ_pos]) (Real.exp_pos _).le
      _ ≤ C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_cc' (by dsimp only [C]; positivity)
  · push Not at hsmall
    have h1 := hGvN n hsmall (fun _ x => (Char2Chowla.Part5.muZMod2 x : ℝ))
      (fun _ x => by exact_mod_cast Char2Chowla.Part17a.abs_muZMod2_le_one x)
    have h2 := hCμ (n + sysDegShift Ψ) (by omega) (fun _ : Fin 1 => (0 : (ZMod 2)[X]))
      (fun i j _ => Subsingleton.elim i j) (fun _ => by simp; omega)
    have hmu_eq : (fun g : Polynomial.degreeLT (ZMod 2) (n + sysDegShift Ψ) =>
        (Char2Chowla.Part5.muZMod2 (Polynomial.X ^ (n + sysDegShift Ψ) + g.1) : ℝ)) =
        Char2Chowla.Part25d2.prodMuOnVn (fun _ : Fin 1 => (0 : (ZMod 2)[X])) (n + sysDegShift Ψ) := by
      funext g; simp [Char2Chowla.Part25d2.prodMuOnVn]
    rw [hmu_eq] at h1
    have hshift_log : Real.log (n : ℝ) ≤ Real.log ((n + sysDegShift Ψ : ℕ) : ℝ) :=
      Real.log_le_log hn_pos (by exact_mod_cast Nat.le_add_right n (sysDegShift Ψ))
    have hshift_ll : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log ((n + sysDegShift Ψ : ℕ) : ℝ)) :=
      Real.log_le_log hlogn_pos hshift_log
    have hexp_mono : Real.exp (-c' * Real.log ((n + sysDegShift Ψ : ℕ) : ℝ) *
          Real.log (Real.log ((n + sysDegShift Ψ : ℕ) : ℝ))) ≤
        Real.exp (-c' * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hSlog_pos : 0 < Real.log ((n + sysDegShift Ψ : ℕ) : ℝ) := lt_of_lt_of_le hlogn_pos hshift_log
      have hprod : c' * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
          c' * Real.log ((n + sysDegShift Ψ : ℕ) : ℝ) * Real.log (Real.log ((n + sysDegShift Ψ : ℕ) : ℝ)) :=
        calc c' * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))
            ≤ c' * Real.log ((n + sysDegShift Ψ : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshift_log hc'_pos.le) hll_pos.le
          _ ≤ c' * Real.log ((n + sysDegShift Ψ : ℕ) : ℝ) * Real.log (Real.log ((n + sysDegShift Ψ : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hshift_ll (mul_nonneg hc'_pos.le hSlog_pos.le)
      linarith only [hprod]
    calc |linearConfigAvg Ψ n (fun _ x => (Char2Chowla.Part5.muZMod2 x : ℝ))|
        ≤ K_gvn * (Cμ * Real.exp (-c' * Real.log ((n + sysDegShift Ψ : ℕ) : ℝ) *
            Real.log (Real.log ((n + sysDegShift Ψ : ℕ) : ℝ)))) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hKpos.le)
      _ = (K_gvn * Cμ) * Real.exp (-c' * Real.log ((n + sysDegShift Ψ : ℕ) : ℝ) *
            Real.log (Real.log ((n + sysDegShift Ψ : ℕ) : ℝ))) := by ring
      _ ≤ (K_gvn * Cμ) * Real.exp (-c' * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_mono (by positivity)
      _ ≤ C * Real.exp (-c' * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith [Real.exp_pos (c' * Real.log (M₀ : ℝ) * Real.log (Real.log (M₀ : ℝ)))])
            (Real.exp_pos _).le
      _ ≤ C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_cc' (by dsimp only [C]; positivity)

end GeneralChar2Field

end SuperPolyChar2.Part35
