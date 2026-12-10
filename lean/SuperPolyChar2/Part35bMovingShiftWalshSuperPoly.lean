import SuperPolyChar2.Part35aMovingShiftWalshVdC

/-!
# Frontier 5A-2 — Part 35b: Uniform Moving-Shift Arbitrary-Polynomial & Super-Polynomial Walsh `L^∞` Theorems

This module closes the uniform moving-shift (`∀ i, (h i).natDegree < n`) Walsh `L^∞` theorems over
every characteristic-2 finite field `K` (`q = |K| = 2^r ≥ 2`, zero Weil RH, zero `sorry`/`axiom`):

1. **`thm_uniform_moving_shift_walsh_arbitrary_poly_Fq`** & **`thm_uniform_moving_shift_walsh_poly_power_Fq`**:
   For every `k ≥ 1`, `d ≥ 1` (resp. `A ≥ 1`), there exists `C > 0` independent of `h` and `γ`
   such that for all `n ≥ 2`, all injective `h : Fin k → K[X]` with `∀ i, (h i).natDegree < n`,
   and all additive characters `γ : K[X] →+ ZMod 2`:
   - `|fullSpaceWalshCorrK K h n γ| ≤ C * (Real.log n) ^ (2 * d) / n ^ d`,
   - `|fullSpaceWalshCorrK K h n γ| ≤ C / n ^ A`.
2. **`thm_uniform_moving_shift_walsh_superpoly_Fq`** & **`thm_uniform_moving_shift_walsh_superpoly_F2`**:
   For every `k ≥ 1` and every `c < 1 / Real.log 2`, there exists `C > 0` independent of `h` and `γ`
   such that for all `n ≥ 3`, all injective `h : Fin k → K[X]` with `∀ i, (h i).natDegree < n`,
   and all additive characters `γ : K[X] →+ ZMod 2`:
   `|fullSpaceWalshCorrK K h n γ| ≤ C * Real.exp (-c * Real.log n * Real.log (Real.log n))`.
-/

namespace SuperPolyChar2.Part35

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27b2D
open Char2Chowla.Part29c1
open Char2Chowla.Part30a
open SuperPolyChar2.Part32a
open SuperPolyChar2.Part32b
open SuperPolyChar2.Part32c
open SuperPolyChar2.Part32d
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## Section 1: Elementary Real-Analytic & Parameter Helper Lemmas -/

omit [Field K] [Fintype K] [CharP K 2] in
private theorem vdcPowConst_le_two_pow_35b {K_top : ℕ} (hK : 1 ≤ K_top) :
    vdcPowConst (4 * K_top) 1 (2 * K_top) ≤ (2 : ℝ) ^ (24 * K_top + 10) := by
  unfold vdcPowConst vdcTailConst vdcWalshConst
  have hKpow : (K_top : ℝ) ≤ (2 : ℝ) ^ K_top := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
  have htail : 3 * (2 : ℝ) ^ (3 * (4 * K_top) + 1) * (1 : ℝ) * ((2 * K_top : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (24 * K_top + 5) := by
    push_cast
    calc 3 * (2 : ℝ) ^ (3 * (4 * K_top) + 1) * 1 * (2 * (K_top : ℝ))
        ≤ (2 : ℝ) ^ 3 * (2 : ℝ) ^ (12 * K_top + 1) * (2 : ℝ) ^ K_top := by
          have h1 : 3 * (2 : ℝ) ^ (3 * (4 * K_top) + 1) * 1 * (2 * (K_top : ℝ)) =
              6 * (2 : ℝ) ^ (12 * K_top + 1) * (K_top : ℝ) := by ring_nf
          rw [h1]
          have h6 : (6 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
          exact mul_le_mul (mul_le_mul_of_nonneg_right h6 (by positivity)) hKpow (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (13 * K_top + 4) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (24 * K_top + 5) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hwalsh : 1 + ((2 : ℝ) ^ (3 * (4 * K_top) + 2) * (1 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (24 * K_top + 5) := by
    have hsq : ((2 : ℝ) ^ (3 * (4 * K_top) + 2) * (1 : ℝ)) ^ 2 = (2 : ℝ) ^ (24 * K_top + 4) := by
      rw [mul_one, ← pow_mul]; congr 1; ring
    rw [hsq]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (24 * K_top + 4) := by exact_mod_cast Nat.one_le_two_pow
    have h2 : (2 : ℝ) ^ (24 * K_top + 4) + (2 : ℝ) ^ (24 * K_top + 4) = (2 : ℝ) ^ (24 * K_top + 5) := by
      rw [pow_succ]; ring
    linarith
  have hsum : (2 : ℝ) ^ (24 * K_top + 5) + (2 : ℝ) ^ (24 * K_top + 5) = (2 : ℝ) ^ (24 * K_top + 6) := by
    rw [pow_succ]; ring
  have hle : (2 : ℝ) ^ (24 * K_top + 6) ≤ (2 : ℝ) ^ (24 * K_top + 10) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  push_cast at htail ⊢
  linarith

private theorem qpow_neg_le_pow_neg_of_log_35b {mW n E_A e : ℕ}
    (hmW1 : 1 ≤ mW) (hmWn : mW ≤ n) (he : E_A * (Nat.log 2 n + 1) ≤ e) :
    (qK K : ℝ) ^ (-(e : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)) := by
  have hmWpos : (0 : ℝ) < (mW : ℝ) := by exact_mod_cast (by omega : 0 < mW)
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  refine inv_anti₀ (pow_pos hmWpos E_A) ?_
  have h1 : mW ≤ qK K ^ (Nat.log 2 n + 1) := by
    calc mW ≤ n := hmWn
      _ ≤ 2 ^ (Nat.log 2 n + 1) := le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
      _ ≤ qK K ^ (Nat.log 2 n + 1) := Nat.pow_le_pow_left (two_le_qK (K := K)) _
  have h2 : mW ^ E_A ≤ qK K ^ e := by
    calc mW ^ E_A ≤ (qK K ^ (Nat.log 2 n + 1)) ^ E_A := Nat.pow_le_pow_left h1 E_A
      _ = qK K ^ ((Nat.log 2 n + 1) * E_A) := (pow_mul _ _ _).symm
      _ ≤ qK K ^ e := Nat.pow_le_pow_right (le_trans (by decide) (two_le_qK (K := K))) (by rw [mul_comm]; exact he)
  exact_mod_cast h2

theorem nat_log2_le_real_log_35 {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2pos]
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog := Real.log_le_log (by positivity) hpow
  rwa [Real.log_pow] at hlog

/-- Explicit polynomial-vs-log threshold: for any `C > 0`, `α > 0`, `M : ℕ`,
`C * (Real.log n)^M ≤ n^α` for all sufficiently large `n`. -/
theorem log_pow_le_rpow_of_ge_35 {C α : ℝ} {M : ℕ} (hC : 0 < C) (hα : 0 < α) :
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
    have hrp : Real.exp (β * Real.log (n : ℝ)) = (n : ℝ) ^ β := by
      rw [Real.rpow_def_of_pos hnpos, mul_comm]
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

private theorem vdcExpThreshold_le_two_pow_35b {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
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
          have h2 : 2 ≤ 2 ^ (m' + 1) := by
            calc 2 = 2 ^ 1 := by decide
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
    have : 3 ≤ 7 * k * 2 ^ d + 3 := by omega
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (7 * k * 2 ^ d + 3) := Nat.pow_le_pow_right (by decide) this
  have hsum : 2 ^ (7 * k * 2 ^ d + 1) + 2 ^ (7 * k * 2 ^ d + 3) ≤ 2 ^ (7 * k * 2 ^ d + 4) := by
    have h1 : 2 ^ (7 * k * 2 ^ d + 1) ≤ 2 ^ (7 * k * 2 ^ d + 3) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (7 * k * 2 ^ d + 3) + 2 ^ (7 * k * 2 ^ d + 3) = 2 ^ (7 * k * 2 ^ d + 4) := by
      rw [pow_succ]; ring
    omega
  omega

/-! ## Section 2: Unified Clean Moving-Shift Walsh Wrapper (`abs_fullSpaceWalshCorrK_le_clean_unif`) -/

/-- **Unified Moving-Shift Walsh Parameter-to-Decay Wrapper**:
Instantiates `exists_generic_directions_unif`, `abs_fullSpaceWalshCorrK_le_of_params_unif`, and
`detMertensSum_le` (with `Hmax = n`) under shift-independent algebraic inequalities. -/
theorem abs_fullSpaceWalshCorrK_le_clean_unif {k d n j₀ : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d)
    (h : Fin k → K[X]) (hinj : Function.Injective h)
    (hh_lt : ∀ i, (h i).natDegree < n)
    (γ : K[X] →+ ZMod 2)
    (h4096 : 4096 ≤ n) (h16d : 16 * d ≤ n)
    (h16r0 : 16 * r0TargetUnif d k n ≤ n)
    (hj0_lo : 2 * vdcExpThreshold (4 * (k * 2 ^ (d - 1))) (2 * d * 2 ^ (d - 1)) * (Nat.log 2 n + 1) +
        16 * (3 * (4 * (k * 2 ^ (d - 1))) + 3) + 2 * r0TargetUnif d k n + 10 ≤ j₀)
    (h32dj0 : 32 * d * j₀ ≤ n)
    (h32R : 32 * (k * 2 ^ (d - 1)) * (4 * j₀ + 4 * qK K * j₀ ^ 2) ≤ n)
    (h1024E : 1024 * vdcExpThreshold (4 * (k * 2 ^ (d - 1))) (2 * d * 2 ^ (d - 1)) * (Nat.log 2 n + 1) ≤ n) :
    let r₀ := r0TargetUnif d k n
    let jMin := Nat.log 2 (2 * d) + 1
    let B_det := d ^ 3 * k ^ 3 * (5 * r₀ + n + 1)
    let T_det := max jMin (Nat.log 2 (B_det + 1) + 1)
    |fullSpaceWalshCorrK K h n γ| ≤
      ((d : ℝ) * (2 : ℝ) ^ (24 * k + 11) + 13 * (d : ℝ) * (k : ℝ)) * (4 / (n : ℝ)) ^ (2 * d) +
      2 * (16 * Real.exp 9 * (k : ℝ) * (d : ℝ) * (T_det : ℝ) * ((r₀ + j₀ + 1 : ℕ) : ℝ) / (n : ℝ)) ^ d := by
  intro r₀ jMin B_det T_det
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hq2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set K_top := k * 2 ^ (d - 1)
  set A := 2 * d * 2 ^ (d - 1)
  set E_A := vdcExpThreshold (4 * K_top) A
  set dD := (n + r₀ - 1) / 2
  set mW := n - dD
  set hstar := 4 * j₀
  set D₀ := 4 * qK K * j₀ ^ 2
  set Wstar := r₀ + j₀
  set z := n / (16 * d)
  set Dsieve := 2 * d * z
  set y_min := z + 1
  have hKtop1 : 1 ≤ K_top := Nat.mul_pos hk (Nat.pos_of_ne_zero (by positivity))
  have hpar := r0TargetUnif_parity d k n
  have hodd : n + r₀ = 2 * dD + 1 := by
    by_cases hev : Even n
    · have hpar1 : r₀ % 2 = 1 := by simpa [r₀, hev] using hpar
      have hn0 : n % 2 = 0 := Nat.even_iff.mp hev
      dsimp only [dD]; omega
    · have hpar0 : r₀ % 2 = 0 := by simpa [r₀, hev] using hpar
      have hn1 : n % 2 = 1 := Nat.mod_two_ne_zero.mp (fun h0 => hev (Nat.even_iff.mpr h0))
      dsimp only [dD]; omega
  have hmW_add : dD + mW = n := by dsimp only [mW, dD]; omega
  have hmW_lo : n / 4 ≤ mW := by omega
  have h4mW_ge : n ≤ 4 * mW := by omega
  have hmW_le : mW ≤ n := by omega
  have hmW48 : 48 ≤ mW := by omega
  have hmW_pos : (0 : ℝ) < (mW : ℝ) := by exact_mod_cast (by omega : 0 < mW)
  have hDpos : 1 ≤ Dsieve := by
    have hz1 : 1 ≤ z := Nat.div_pos h16d (by omega)
    dsimp only [Dsieve]; exact Nat.mul_pos (by omega) hz1
  have hjMin_le_j0 : jMin ≤ j₀ := by
    have hlog_le : Nat.log 2 (2 * d) ≤ 2 * d := Nat.log_le_self 2 (2 * d)
    have h2d_le : d ≤ 2 ^ (d - 1) := by have h1 := Nat.lt_two_pow_self (n := d - 1); omega
    have h2d_le_K : 2 * d ≤ 2 * K_top := by
      have : d ≤ K_top := h2d_le.trans (Nat.le_mul_of_pos_left _ hk); omega
    dsimp only [jMin]; omega
  have hj0_le_z : j₀ ≤ z := by
    dsimp only [z]
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    have h1 : j₀ * (16 * d) ≤ 32 * d * j₀ := by
      have : j₀ * (16 * d) = 16 * (d * j₀) := by ring
      have : 32 * d * j₀ = 32 * (d * j₀) := by ring
      omega
    exact h1.trans h32dj0
  have hbudget : 2 * (d * Wstar + 2 * Dsieve) ≤ n := by
    have h1 : 16 * d * z ≤ n := Nat.mul_div_le n (16 * d)
    have h4D : 4 * Dsieve * 2 = 16 * d * z := by dsimp only [Dsieve]; ring
    have h2 : 4 * Dsieve ≤ n / 2 := by omega
    have h3 : 2 * d * Wstar ≤ n / 4 := by
      have hrj : r₀ ≤ j₀ := by omega
      have hW2 : Wstar ≤ 2 * j₀ := by dsimp only [Wstar]; omega
      have hWmul : 2 * d * Wstar ≤ 4 * d * j₀ := by
        calc 2 * d * Wstar ≤ 2 * d * (2 * j₀) := Nat.mul_le_mul_left _ hW2
          _ = 4 * d * j₀ := by ring
      have h4le : 4 * (4 * d * j₀) ≤ 32 * d * j₀ := by
        have : 4 * (4 * d * j₀) = 16 * (d * j₀) := by ring
        have : 32 * d * j₀ = 32 * (d * j₀) := by ring
        omega
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
        (by rw [mul_comm]; exact (Nat.mul_le_mul_left 4 hWmul).trans (h4le.trans h32dj0))
    have hcomb : 2 * (d * Wstar + 2 * Dsieve) = 2 * d * Wstar + 4 * Dsieve := by ring
    omega
  have hjMin_gt : 2 * d < qK K ^ jMin := by
    calc 2 * d < 2 ^ jMin := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * d)
      _ ≤ qK K ^ jMin := Nat.pow_le_pow_left (two_le_qK (K := K)) jMin
  have hR_mul : 32 * (K_top * (hstar + D₀)) ≤ n := by rw [← mul_assoc]; exact h32R
  have hDrem_lo : (mW + 1) / 2 + hstar + D₀ + 1 ≤ mW := by
    have h1 : hstar + D₀ ≤ K_top * (hstar + D₀) := Nat.le_mul_of_pos_left _ hKtop1
    have h2 : 32 * (hstar + D₀) ≤ n := (Nat.mul_le_mul_left 32 h1).trans hR_mul
    omega
  have hj0_mul : 32 * j₀ ≤ n := by
    have : 32 * j₀ ≤ 32 * d * j₀ := by
      calc 32 * j₀ = 32 * 1 * j₀ := by ring
        _ ≤ 32 * d * j₀ := Nat.mul_le_mul_right j₀ (Nat.mul_le_mul_left 32 hd)
    exact this.trans h32dj0
  have hz_mul : 16 * z ≤ n := by
    have h1 : 16 * d * z ≤ n := Nat.mul_div_le n (16 * d)
    have h2 : 16 * z ≤ 16 * d * z := by
      calc 16 * z = 16 * 1 * z := by ring
        _ ≤ 16 * d * z := Nat.mul_le_mul_right z (Nat.mul_le_mul_left 16 hd)
    exact h2.trans h1
  have hymin_le : y_min ≤ mW / 2 - j₀ := by
    dsimp only [y_min]; have h1 : 2 * (z + 1 + j₀) ≤ mW - 1 := by omega
    omega
  have hpack_bd : 2 * K_top * dD < (4 * K_top + 1) * (mW - j₀ + 1) := by
    have h1 : 2 * dD < 4 * (mW - j₀ + 1) := by omega
    have h2 : 2 * K_top * dD = K_top * (2 * dD) := by ring
    have h3 : (4 * K_top + 1) * (mW - j₀ + 1) = K_top * (4 * (mW - j₀ + 1)) + (mW - j₀ + 1) := by ring
    have h4 : K_top * (2 * dD) < K_top * (4 * (mW - j₀ + 1)) := Nat.mul_lt_mul_of_pos_left h1 hKtop1
    omega
  have hE_mul : 1024 * (E_A * (Nat.log 2 n + 1)) ≤ n := by rw [← mul_assoc]; exact h1024E
  have hj0_m : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)) :=
    qpow_neg_le_pow_neg_of_log_35b (by omega) hmW_le (by
      have h2E : 2 * (E_A * (Nat.log 2 n + 1)) = 2 * E_A * (Nat.log 2 n + 1) := by ring
      omega)
  have hR_m : (qK K : ℝ) ^ (-((mW - 2 * (r₀ + K_top * (hstar + D₀)) : ℕ) : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)) :=
    qpow_neg_le_pow_neg_of_log_35b (by omega) hmW_le (by omega)
  have hmW16_m : (qK K : ℝ) ^ (-((mW / 16 : ℕ) : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)) :=
    qpow_neg_le_pow_neg_of_log_35b (by omega) hmW_le
      ((Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr (by rw [mul_comm]; omega))
  obtain ⟨π, hπ_all, _, hπ_ndvd, hdet2, hdet3⟩ :=
    exists_generic_directions_unif (K := K) hd hk (by omega) h hinj hh_lt
  have hRdeg_bd : r₀ + K_top * (hstar + D₀) ≤ mW / 2 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by rw [mul_comm]; omega)
  have hB2_gap : 16 * (3 * (4 * K_top) + 3) ≤ j₀ := by omega
  have hj0_qtr : j₀ ≤ mW / 4 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by rw [mul_comm]; omega)
  have hmaster := abs_fullSpaceWalshCorrK_le_of_params_unif (K := K) (k := k) (d := d) (n := n)
    (r₀ := r₀) (dD := dD) (mW := mW) (hstar := hstar) (j₀ := j₀) (D₀ := D₀)
    (Wstar := Wstar) (y_min := y_min) (Dsieve := Dsieve) (z := z) (jMin := jMin)
    (A := A) (E_A := E_A)
    hk hd hDpos hmW48 (by omega) (by dsimp only [jMin]; omega) (hjMin_le_j0.trans hj0_le_z)
    (le_refl _) (by dsimp only [y_min]; omega) hbudget hjMin_gt hodd hmW_add
    (by omega) hDrem_lo (by omega) hj0_qtr (le_refl _) hymin_le (by omega)
    hRdeg_bd hpack_bd (by omega) (le_refl _) hB2_gap hj0_m hR_m hmW16_m
    h hh_lt γ π (fun j => (hπ_all j).1) (fun j => (hπ_all j).2.1) (fun j => (hπ_all j).2.2)
    hπ_ndvd hdet2 hdet3
  have hinv_mW_le : (1 : ℝ) / (mW : ℝ) ≤ 4 / (n : ℝ) := by
    rw [div_le_div_iff₀ hmW_pos hn_pos, one_mul]; exact_mod_cast h4mW_ge
  have hEA_ge_A1 : A + 1 ≤ E_A := by
    unfold E_A vdcExpThreshold
    have h1 : A ≤ 2 * A * 2 ^ (3 * (4 * K_top) + 1) :=
      le_trans (by omega : A ≤ 2 * A) (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
    omega
  have hEA_ge_2d : 2 * d ≤ E_A := by
    have : 2 * d ≤ A := by dsimp only [A]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by positivity))
    omega
  have hBtop_le : (K_top : ℝ) ^ 2 * (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) +
      vdcPowConst (4 * K_top) 1 (2 * K_top) / (mW : ℝ) ^ A ≤
      (2 : ℝ) ^ (24 * K_top + 11) / (mW : ℝ) ^ A := by
    have hcc : (K_top : ℝ) ^ 2 * (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤
        (2 : ℝ) ^ (24 * K_top + 10) / (mW : ℝ) ^ A := by
      have hmW_ge1 : (1 : ℝ) ≤ (mW : ℝ) := by exact_mod_cast (by omega : 1 ≤ mW)
      have h1 : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (mW : ℝ) ^ (-((A + 1 : ℕ) : ℤ)) := by
        refine hj0_m.trans ?_
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos hmW_pos _) (pow_le_pow_right₀ hmW_ge1 hEA_ge_A1)
      have h2 : (dD : ℝ) * (mW : ℝ) ^ (-((A + 1 : ℕ) : ℤ)) ≤ 2 / (mW : ℝ) ^ A := by
        rw [zpow_neg, zpow_natCast, pow_succ', mul_inv, ← mul_assoc, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (pow_nonneg hmW_pos.le A))
        rw [← div_eq_mul_inv, div_le_iff₀ hmW_pos]
        exact_mod_cast (by omega : dD ≤ 2 * mW)
      have hK2 : (K_top : ℝ) ^ 2 * 2 ≤ (2 : ℝ) ^ (24 * K_top + 10) := by
        have hKp : (K_top : ℝ) ≤ (2 : ℝ) ^ K_top := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
        calc (K_top : ℝ) ^ 2 * 2 ≤ ((2 : ℝ) ^ K_top) ^ 2 * 2 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hKp 2) (by norm_num)
          _ = (2 : ℝ) ^ (2 * K_top + 1) := by rw [← pow_mul, ← pow_succ]; congr 1; ring
          _ ≤ (2 : ℝ) ^ (24 * K_top + 10) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc (K_top : ℝ) ^ 2 * (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ))
          ≤ (K_top : ℝ) ^ 2 * ((dD : ℝ) * (mW : ℝ) ^ (-((A + 1 : ℕ) : ℤ))) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) (sq_nonneg _)
        _ ≤ (K_top : ℝ) ^ 2 * (2 / (mW : ℝ) ^ A) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = ((K_top : ℝ) ^ 2 * 2) / (mW : ℝ) ^ A := by ring
        _ ≤ (2 : ℝ) ^ (24 * K_top + 10) / (mW : ℝ) ^ A :=
            div_le_div_of_nonneg_right hK2 (pow_nonneg hmW_pos.le A)
    have hvdc := div_le_div_of_nonneg_right (vdcPowConst_le_two_pow_35b hKtop1) (pow_nonneg hmW_pos.le A)
    have hadd : (2 : ℝ) ^ (24 * K_top + 10) / (mW : ℝ) ^ A + (2 : ℝ) ^ (24 * K_top + 10) / (mW : ℝ) ^ A =
        (2 : ℝ) ^ (24 * K_top + 11) / (mW : ℝ) ^ A := by rw [← add_div, ← two_mul, ← pow_succ']
    linarith only [hcc, hvdc, hadd]
  have hterm1 : (d : ℝ) * (((K_top : ℝ) ^ 2 * (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) +
      vdcPowConst (4 * K_top) 1 (2 * K_top) / (mW : ℝ) ^ A) ^ (1 / ((2 ^ (d - 1) : ℕ) : ℝ))) ≤
      (d : ℝ) * (2 : ℝ) ^ (24 * k + 11) * (4 / (n : ℝ)) ^ (2 * d) := by
    have hroot := Real.rpow_le_rpow (by unfold vdcPowConst vdcTailConst vdcWalshConst; positivity) hBtop_le
      (by positivity : (0 : ℝ) ≤ 1 / ((2 ^ (d - 1) : ℕ) : ℝ))
    have h2d_pos : (0 : ℝ) < ((2 ^ (d - 1) : ℕ) : ℝ) := by positivity
    have hnum_root : ((2 : ℝ) ^ (24 * K_top + 11)) ^ (1 / ((2 ^ (d - 1) : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (24 * k + 11) := by
      rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast (2 : ℝ)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [mul_one_div, div_le_iff₀ h2d_pos]
      have hge1 : (1 : ℝ) ≤ ((2 ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      have hKeq : (K_top : ℝ) = (k : ℝ) * ((2 ^ (d - 1) : ℕ) : ℝ) := by dsimp only [K_top]; push_cast; rfl
      push_cast at hge1 hKeq ⊢; rw [hKeq]; nlinarith only [hge1]
    have hden_root : ((mW : ℝ) ^ A) ^ (1 / ((2 ^ (d - 1) : ℕ) : ℝ)) = (mW : ℝ) ^ (2 * d) := by
      rw [← Real.rpow_natCast (mW : ℝ), ← Real.rpow_mul hmW_pos.le, ← Real.rpow_natCast (mW : ℝ)]
      congr 1; dsimp only [A]; push_cast; field_simp [h2d_pos.ne']
    have hBroot : (((2 : ℝ) ^ (24 * K_top + 11)) / (mW : ℝ) ^ A) ^ (1 / ((2 ^ (d - 1) : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (24 * k + 11) * (4 / (n : ℝ)) ^ (2 * d) := by
      rw [Real.div_rpow (by positivity) (by positivity), hden_root, div_eq_mul_inv,
        ← inv_pow, ← one_div]
      exact mul_le_mul hnum_root (pow_le_pow_left₀ (by positivity) hinv_mW_le (2 * d))
        (by positivity) (by positivity)
    calc _ ≤ (d : ℝ) * ((2 : ℝ) ^ (24 * k + 11) * (4 / (n : ℝ)) ^ (2 * d)) :=
          mul_le_mul_of_nonneg_left (hroot.trans hBroot) (Nat.cast_nonneg d)
      _ = _ := by ring
  have hq_inv_le : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (4 / (n : ℝ)) ^ (2 * d) := by
    have hmW_ge1 : (1 : ℝ) ≤ (mW : ℝ) := by exact_mod_cast (by omega : 1 ≤ mW)
    calc (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)) := hj0_m
      _ ≤ (mW : ℝ) ^ (-((2 * d : ℕ) : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (pow_pos hmW_pos _) (pow_le_pow_right₀ hmW_ge1 hEA_ge_2d)
      _ = (1 / (mW : ℝ)) ^ (2 * d) := by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      _ ≤ (4 / (n : ℝ)) ^ (2 * d) := pow_le_pow_left₀ (by positivity) hinv_mW_le (2 * d)
  have hsqf_le : (qK K : ℝ) ^ (-(hstar : ℝ) / 2) ≤ (4 / (n : ℝ)) ^ (2 * d) := by
    have heq : -(hstar : ℝ) / 2 = -((2 * j₀ : ℕ) : ℝ) := by dsimp only [hstar]; push_cast; ring
    rw [heq]
    have hle1 : (qK K : ℝ) ^ (-((2 * j₀ : ℕ) : ℝ)) ≤ (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
      rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hq2]) (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) j₀])
    exact hle1.trans hq_inv_le
  have hsm_le : (qK K : ℝ) ^ (-(D₀ : ℝ) / (j₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ)) ≤
      (4 / (n : ℝ)) ^ (2 * d) := by
    have hj0pos : (0 : ℝ) < (j₀ : ℝ) := by exact_mod_cast (by omega : 0 < j₀)
    have hdiv : -(D₀ : ℝ) / (j₀ : ℝ) = -(4 * (qK K : ℝ) * (j₀ : ℝ)) := by
      dsimp only [D₀]; push_cast; field_simp [hj0pos.ne']
    rw [hdiv, Real.rpow_def_of_pos hqpos, ← Real.exp_add]
    have hlogq_ge : Real.log 2 ≤ Real.log (qK K : ℝ) := Real.log_le_log (by norm_num) hq2
    have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hlogq_le : Real.log (qK K : ℝ) ≤ (qK K : ℝ) := by linarith only [Real.log_le_sub_one_of_pos hqpos]
    have hexp_le : Real.log (qK K : ℝ) * -(4 * (qK K : ℝ) * (j₀ : ℝ)) + (j₀ : ℝ) * (qK K : ℝ) ≤
        -(j₀ : ℝ) * Real.log (qK K : ℝ) := by
      have h1 : (j₀ : ℝ) * Real.log (qK K : ℝ) ≤ (j₀ : ℝ) * (qK K : ℝ) :=
        mul_le_mul_of_nonneg_left hlogq_le hj0pos.le
      have h2 : (2 : ℝ) * ((j₀ : ℝ) * (qK K : ℝ)) ≤ (4 * Real.log (qK K : ℝ)) * ((j₀ : ℝ) * (qK K : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hlogq_ge, hlog2]) (by positivity)
      linarith only [h1, h2]
    have hle1 : Real.exp (Real.log (qK K : ℝ) * -(4 * (qK K : ℝ) * (j₀ : ℝ)) + (j₀ : ℝ) * (qK K : ℝ)) ≤
        (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
      calc _ ≤ Real.exp (-(j₀ : ℝ) * Real.log (qK K : ℝ)) := Real.exp_le_exp.mpr hexp_le
        _ = (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
            rw [← Real.rpow_intCast, Real.rpow_def_of_pos hqpos]; congr 1; push_cast; ring
    exact hle1.trans hq_inv_le
  have hterm3 : 2 * ((k : ℝ) * Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
      Real.exp (detMertensSum K d jMin (axisDbad h π)) ≤
      2 * (16 * Real.exp 9 * (k : ℝ) * (d : ℝ) * (T_det : ℝ) * ((r₀ + j₀ + 1 : ℕ) : ℝ) / (n : ℝ)) ^ d := by
    have hB1 : 1 ≤ B_det := by
      dsimp only [B_det]
      exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hd) (Nat.pow_pos hk)) (by omega)
    have hDbad_deg : (axisDbad h π).natDegree ≤ B_det :=
      axisDbad_natDegree_le hd hk (fun i => le_of_lt (hh_lt i)) (fun j => le_of_eq (hπ_all j).2.2)
    have hmert := detMertensSum_le (K := K) (d := d) (jMin := jMin) (B := B_det)
      (by dsimp only [jMin]; omega) hB1 (axisDbad_ne_zero h π) hDbad_deg
    have hjMin_pos : (0 : ℝ) < (jMin : ℝ) := by dsimp only [jMin]; positivity
    have hTdet_pos : (0 : ℝ) < (T_det : ℝ) := by
      have : 1 ≤ T_det := le_trans (by dsimp only [jMin]; omega) (le_max_left _ _)
      exact_mod_cast (by omega : 0 < T_det)
    have hexp_mert : Real.exp (detMertensSum K d jMin (axisDbad h π)) ≤
        (Real.exp 2 * ((T_det : ℝ) / (jMin : ℝ))) ^ d := by
      calc Real.exp (detMertensSum K d jMin (axisDbad h π))
          ≤ Real.exp ((d : ℝ) * (Real.log ((T_det : ℝ) / (jMin : ℝ)) + 2)) := Real.exp_le_exp.mpr hmert
        _ = (Real.exp (Real.log ((T_det : ℝ) / (jMin : ℝ)) + 2)) ^ d := by rw [← Real.exp_nat_mul]
        _ = (Real.exp 2 * ((T_det : ℝ) / (jMin : ℝ))) ^ d := by
            rw [Real.exp_add, Real.exp_log (div_pos hTdet_pos hjMin_pos), mul_comm]
    have hz1_ge : (n : ℝ) / (16 * (d : ℝ)) ≤ ((z + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hnat : n ≤ 16 * d * (z + 1) := by
        dsimp only [z]; have := Nat.lt_mul_div_succ n (by omega : 0 < 16 * d); omega
      have hnatR : (n : ℝ) ≤ ((16 * d * (z + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hnatR ⊢; linarith only [hnatR]
    have hbase : ((k : ℝ) * Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) *
        (Real.exp 2 * ((T_det : ℝ) / (jMin : ℝ))) ≤
        16 * Real.exp 9 * (k : ℝ) * (d : ℝ) * (T_det : ℝ) * ((r₀ + j₀ + 1 : ℕ) : ℝ) / (n : ℝ) := by
      have hexp9 : Real.exp 7 * Real.exp 2 = Real.exp 9 := by rw [← Real.exp_add]; norm_num
      have hsimp : ((k : ℝ) * Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) *
          (Real.exp 2 * ((T_det : ℝ) / (jMin : ℝ))) =
          ((k : ℝ) * Real.exp 9 * (T_det : ℝ) * ((r₀ + j₀ + 1 : ℕ) : ℝ)) / ((z + 1 : ℕ) : ℝ) := by
        dsimp only [Wstar]
        field_simp [hjMin_pos.ne', (by positivity : ((z + 1 : ℕ) : ℝ) ≠ 0)]
        rw [← hexp9]
      rw [hsimp, div_le_div_iff₀ (by positivity) hn_pos]
      have hmul := mul_le_mul_of_nonneg_left hz1_ge
        (by positivity : 0 ≤ 16 * Real.exp 9 * (k : ℝ) * (d : ℝ) * (T_det : ℝ) * ((r₀ + j₀ + 1 : ℕ) : ℝ))
      have hcancel : 16 * Real.exp 9 * (k : ℝ) * (d : ℝ) * (T_det : ℝ) * ((r₀ + j₀ + 1 : ℕ) : ℝ) *
          ((n : ℝ) / (16 * (d : ℝ))) =
          (k : ℝ) * Real.exp 9 * (T_det : ℝ) * ((r₀ + j₀ + 1 : ℕ) : ℝ) * (n : ℝ) := by
        have hdne : (d : ℝ) ≠ 0 := by positivity
        field_simp [hdne]
      linarith only [hmul, hcancel]
    calc 2 * ((k : ℝ) * Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
          Real.exp (detMertensSum K d jMin (axisDbad h π))
        ≤ 2 * ((k : ℝ) * Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
          (Real.exp 2 * ((T_det : ℝ) / (jMin : ℝ))) ^ d :=
          mul_le_mul_of_nonneg_left hexp_mert (by positivity)
      _ = 2 * (((k : ℝ) * Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) *
          (Real.exp 2 * ((T_det : ℝ) / (jMin : ℝ)))) ^ d := by rw [mul_assoc, ← mul_pow]
      _ ≤ 2 * (16 * Real.exp 9 * (k : ℝ) * (d : ℝ) * (T_det : ℝ) * ((r₀ + j₀ + 1 : ℕ) : ℝ) / (n : ℝ)) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase d) (by norm_num)
  have hterm2 : (d : ℝ) * (k : ℝ) * (12 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
      (qK K : ℝ) ^ (-(D₀ : ℝ) / (j₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ))) ≤
      13 * (d : ℝ) * (k : ℝ) * (4 / (n : ℝ)) ^ (2 * d) := by
    calc _ ≤ (d : ℝ) * (k : ℝ) * (12 * (4 / (n : ℝ)) ^ (2 * d) + (4 / (n : ℝ)) ^ (2 * d)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsqf_le (by norm_num)) hsm_le) (by positivity)
      _ = _ := by ring
  calc |fullSpaceWalshCorrK K h n γ|
      ≤ (d : ℝ) * (2 : ℝ) ^ (24 * k + 11) * (4 / (n : ℝ)) ^ (2 * d) +
        13 * (d : ℝ) * (k : ℝ) * (4 / (n : ℝ)) ^ (2 * d) +
        2 * (16 * Real.exp 9 * (k : ℝ) * (d : ℝ) * (T_det : ℝ) * ((r₀ + j₀ + 1 : ℕ) : ℝ) / (n : ℝ)) ^ d :=
        hmaster.trans (add_le_add (add_le_add hterm1 hterm2) hterm3)
    _ = _ := by ring

/-! ## Section 3: Theorem 5A-2a — Uniform Moving-Shift Arbitrary-Polynomial Walsh `L^∞` -/

/-- **Theorem 5A-2a (Uniform Moving-Shift Arbitrary-Polynomial Walsh `L^∞` over Every `𝔽_{2^r}[T]`)**:
For every `k ≥ 1` and `d ≥ 1`, there exists `C = C(K, k, d) > 0` **completely independent of `h` and `γ`**
such that for all `n ≥ 2`, all injective `h : Fin k → K[X]` with `∀ i, (h i).natDegree < n`, and
all additive characters `γ : K[X] →+ ZMod 2`:
`|fullSpaceWalshCorrK K h n γ| ≤ C * (Real.log n) ^ (2 * d) / n ^ d`. -/
theorem thm_uniform_moving_shift_walsh_arbitrary_poly_Fq {k : ℕ} (hk : 1 ≤ k)
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ h : Fin k → K[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
      ∀ γ : K[X] →+ ZMod 2,
        |fullSpaceWalshCorrK K h n γ| ≤ C * (Real.log (n : ℝ)) ^ (2 * d) / (n : ℝ) ^ d := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set K_top := k * 2 ^ (d - 1)
  set A := 2 * d * 2 ^ (d - 1)
  set E_A := vdcExpThreshold (4 * K_top) A
  set jMin := Nat.log 2 (2 * d) + 1
  set C_j0 : ℕ := 16 * (3 * (4 * K_top) + 3) + 10
  -- For `n ≥ max 4096 (max k d)`, we have `k^2*n + d^2*k^3 + d + 1 ≤ n^6`, so `r₀ ≤ M_r0 * log n`.
  set M_r0 : ℝ := 12 / Real.log 2 + 20
  have hMr0_pos : 0 < M_r0 := by positivity
  set M_lin : ℝ := 2 * (E_A : ℝ) * (1 / Real.log 2 + 1) + (C_j0 : ℝ) + 3 * M_r0 + 2
  have hMlin_pos : 0 < M_lin := by positivity
  set M_T : ℝ := 9 * (1 / Real.log 2 + 2)
  have hMT_pos : 0 < M_T := by positivity
  set C_big : ℝ := max (16 * M_r0)
    (max (32 * (d : ℝ) * M_lin)
      (max (32 * (K_top : ℝ) * (4 * M_lin + 4 * (qK K : ℝ) * M_lin ^ 2))
        (1024 * (E_A : ℝ) * (1 / Real.log 2 + 2))))
  have hCbig_pos : 0 < C_big := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨N1, _, hN1_bd⟩ := log_pow_le_rpow_of_ge_35 (C := C_big) (α := (1 : ℝ)) (M := 2) hCbig_pos one_pos
  set N₀ : ℕ := max (max N1 4096) (max (16 * d) (max k d))
  set C_term1 : ℝ := ((d : ℝ) * (2 : ℝ) ^ (24 * k + 11) + 13 * (d : ℝ) * (k : ℝ)) * (4 : ℝ) ^ (2 * d) /
      (Real.log 2) ^ (2 * d)
  set C_term2 : ℝ := 2 * (16 * Real.exp 9 * (k : ℝ) * (d : ℝ) * M_T * M_lin) ^ d
  set C_large : ℝ := C_term1 + C_term2
  set C_small : ℝ := (N₀ : ℝ) ^ d / (Real.log 2) ^ (2 * d)
  set C : ℝ := max 1 (max C_large C_small)
  refine ⟨C, lt_of_lt_of_le one_pos (le_max_left _ _), fun n hn2 h hinj hh_lt γ => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hlogn_ge
  by_cases hbig : N₀ ≤ n
  · have h4096 : 4096 ≤ n := le_trans (le_trans (le_max_right N1 4096) (le_max_left _ _)) hbig
    have h16d : 16 * d ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hbig
    have hk_le_n : k ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hbig
    have hd_le_n : d ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hbig
    have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have hexp : Real.exp 1 ≤ 4096 := by linarith [Real.exp_one_lt_d9]
      rw [Real.le_log_iff_exp_le hn_pos]; linarith [show (4096 : ℝ) ≤ (n : ℝ) by exact_mod_cast h4096]
    have hlog_le_sq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_ge1]
    have hbig_n : C_big * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := by
      have h1 := hN1_bd n (le_trans (le_trans (le_max_left N1 4096) (le_max_left _ _)) hbig)
      rwa [Real.rpow_one] at h1
    set r₀ := r0TargetUnif d k n
    have hr0_le_R : (r₀ : ℝ) ≤ M_r0 * Real.log (n : ℝ) := by
      have hM_le : k ^ 2 * n + d ^ 2 * k ^ 3 + d + 1 ≤ n ^ 6 := by
        have ha : k ^ 2 * n ≤ n ^ 3 := by
          calc k ^ 2 * n ≤ n ^ 2 * n := Nat.mul_le_mul_right n (Nat.pow_le_pow_left hk_le_n 2)
            _ = n ^ 3 := by ring
        have hb : d ^ 2 * k ^ 3 ≤ n ^ 5 := by
          calc d ^ 2 * k ^ 3 ≤ n ^ 2 * n ^ 3 := Nat.mul_le_mul (Nat.pow_le_pow_left hd_le_n 2) (Nat.pow_le_pow_left hk_le_n 3)
            _ = n ^ 5 := by ring
        have h3 : n ^ 3 ≤ n ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
        have h1 : n ≤ n ^ 5 := by
          calc n = n ^ 1 := (pow_one n).symm
            _ ≤ n ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
        have h6 : 4 * n ^ 5 ≤ n ^ 6 := by rw [pow_succ]; nlinarith
        omega
      have hlogM : ((Nat.log 2 (k ^ 2 * n + d ^ 2 * k ^ 3 + d + 1) : ℕ) : ℝ) ≤
          6 * (Real.log (n : ℝ) / Real.log 2) := by
        have h1 := nat_log2_le_real_log_35 (n := k ^ 2 * n + d ^ 2 * k ^ 3 + d + 1) (by omega)
        have h2 : Real.log ((k ^ 2 * n + d ^ 2 * k ^ 3 + d + 1 : ℕ) : ℝ) ≤ Real.log ((n ^ 6 : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hM_le)
        rw [Nat.cast_pow, Real.log_pow] at h2
        have h3 := div_le_div_of_nonneg_right h2 hlog2_pos.le
        push_cast at h1 h3 ⊢; rw [mul_div_assoc] at h3; linarith only [h1, h3]
      have hr0_nat := r0TargetUnif_le_base_add_one d k n
      have hr0_R : (r₀ : ℝ) ≤ 2 * (((Nat.log 2 (k ^ 2 * n + d ^ 2 * k ^ 3 + d + 1) : ℕ) : ℝ) + 1) + 13 := by
        exact_mod_cast hr0_nat
      dsimp only [M_r0]
      have hdiv_eq : 12 / Real.log 2 * Real.log (n : ℝ) = 12 * (Real.log (n : ℝ) / Real.log 2) := by ring
      nlinarith only [hr0_R, hlogM, hlogn_ge1, hdiv_eq]
    have h16r0 : 16 * r₀ ≤ n := by
      have hR : 16 * (r₀ : ℝ) ≤ (n : ℝ) := calc
        16 * (r₀ : ℝ) ≤ (16 * M_r0) * Real.log (n : ℝ) := by
          have := mul_le_mul_of_nonneg_left hr0_le_R (by norm_num : (0 : ℝ) ≤ 16); linarith only [this]
        _ ≤ C_big * (Real.log (n : ℝ)) ^ 2 :=
            mul_le_mul (le_max_left _ _) hlog_le_sq hlogn_pos.le (by positivity)
        _ ≤ (n : ℝ) := hbig_n
      exact_mod_cast hR
    set j₀ := 2 * E_A * (Nat.log 2 n + 1) + C_j0 + 2 * r₀
    have hnatlog : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
      nat_log2_le_real_log_35 (by omega)
    have hr0j0_le : ((r₀ + j₀ + 1 : ℕ) : ℝ) ≤ M_lin * Real.log (n : ℝ) := by
      have hsum : ((r₀ + j₀ + 1 : ℕ) : ℝ) =
          2 * (E_A : ℝ) * (((Nat.log 2 n : ℕ) : ℝ) + 1) + (C_j0 : ℝ) + 3 * (r₀ : ℝ) + 1 := by
        dsimp only [j₀]; push_cast; ring
      rw [hsum]
      have h1 : ((Nat.log 2 n : ℕ) : ℝ) + 1 ≤ (1 / Real.log 2 + 1) * Real.log (n : ℝ) := by
        have heq : Real.log (n : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (n : ℝ) := by ring
        linarith only [hnatlog, heq, hlogn_ge1]
      have h2 : 2 * (E_A : ℝ) * (((Nat.log 2 n : ℕ) : ℝ) + 1) ≤
          2 * (E_A : ℝ) * (1 / Real.log 2 + 1) * Real.log (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (E_A : ℝ))
        linarith only [this]
      dsimp only [M_lin]
      have hCj0 : (0 : ℝ) ≤ (C_j0 : ℝ) := Nat.cast_nonneg _
      nlinarith only [h2, hr0_le_R, hlogn_ge1, hCj0]
    have hj0_R : (j₀ : ℝ) ≤ M_lin * Real.log (n : ℝ) :=
      le_trans (by exact_mod_cast (by omega : j₀ ≤ r₀ + j₀ + 1)) hr0j0_le
    have h32dj0 : 32 * d * j₀ ≤ n := by
      have hR : 32 * (d : ℝ) * (j₀ : ℝ) ≤ (n : ℝ) := calc
        32 * (d : ℝ) * (j₀ : ℝ) ≤ (32 * (d : ℝ) * M_lin) * Real.log (n : ℝ) := by
          have := mul_le_mul_of_nonneg_left hj0_R (by positivity : (0 : ℝ) ≤ 32 * (d : ℝ)); linarith only [this]
        _ ≤ C_big * (Real.log (n : ℝ)) ^ 2 :=
            mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_le_sq hlogn_pos.le (by positivity)
        _ ≤ (n : ℝ) := hbig_n
      exact_mod_cast hR
    have h32R : 32 * K_top * (4 * j₀ + 4 * qK K * j₀ ^ 2) ≤ n := by
      have hR : 32 * (K_top : ℝ) * (4 * (j₀ : ℝ) + 4 * (qK K : ℝ) * (j₀ : ℝ) ^ 2) ≤ (n : ℝ) := calc
        _ ≤ 32 * (K_top : ℝ) * (4 * (M_lin * Real.log (n : ℝ)) + 4 * (qK K : ℝ) * (M_lin * Real.log (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hj0_R (by norm_num))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hj0_R 2) (by positivity))) (by positivity)
        _ ≤ (32 * (K_top : ℝ) * (4 * M_lin + 4 * (qK K : ℝ) * M_lin ^ 2)) * (Real.log (n : ℝ)) ^ 2 := by
            have h0 : (0 : ℝ) ≤ 32 * (K_top : ℝ) * (4 * M_lin) := by positivity
            nlinarith only [hlog_le_sq, h0]
        _ ≤ C_big * (Real.log (n : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (sq_nonneg _)
        _ ≤ (n : ℝ) := hbig_n
      exact_mod_cast hR
    have h1024E : 1024 * E_A * (Nat.log 2 n + 1) ≤ n := by
      have hR : 1024 * (E_A : ℝ) * ((Nat.log 2 n : ℕ) + 1 : ℝ) ≤ (n : ℝ) := calc
        _ ≤ 1024 * (E_A : ℝ) * (Real.log (n : ℝ) / Real.log 2 + Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hnatlog hlogn_ge1) (by positivity)
        _ ≤ (1024 * (E_A : ℝ) * (1 / Real.log 2 + 2)) * (Real.log (n : ℝ)) ^ 2 := by
          have : Real.log (n : ℝ) / Real.log 2 + Real.log (n : ℝ) ≤ (1 / Real.log 2 + 2) * (Real.log (n : ℝ)) ^ 2 := by
            have heq : Real.log (n : ℝ) / Real.log 2 + Real.log (n : ℝ) = (1 / Real.log 2 + 1) * Real.log (n : ℝ) := by ring
            have hinv0 : (0 : ℝ) ≤ 1 / Real.log 2 := by positivity
            rw [heq]; nlinarith only [hlog_le_sq, hlogn_pos, hinv0]
          have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1024 * (E_A : ℝ))
          linarith only [this]
        _ ≤ C_big * (Real.log (n : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (sq_nonneg _)
        _ ≤ (n : ℝ) := hbig_n
      exact_mod_cast hR
    have hclean := abs_fullSpaceWalshCorrK_le_clean_unif (K := K) hk hd h hinj hh_lt γ
      h4096 h16d h16r0 (by dsimp only [j₀, C_j0, E_A, K_top, A]; omega) h32dj0 h32R h1024E
    -- Bound `T_det ≤ M_T * Real.log n`
    set B_det := d ^ 3 * k ^ 3 * (5 * r₀ + n + 1)
    set T_det := max jMin (Nat.log 2 (B_det + 1) + 1)
    have hTdet_le : (T_det : ℝ) ≤ M_T * Real.log (n : ℝ) := by
      have hjM : (jMin : ℝ) ≤ (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by
        have h1 : 2 * d ≤ n := by omega
        have h2 : Nat.log 2 (2 * d) ≤ Nat.log 2 n := Nat.log_mono_right h1
        have h3 : ((Nat.log 2 n : ℕ) : ℝ) + 1 ≤ (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by
          have heq : Real.log (n : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (n : ℝ) := by ring
          linarith only [hnatlog, heq, hlogn_ge1]
        dsimp only [jMin]; exact le_trans (by exact_mod_cast (by omega : Nat.log 2 (2 * d) + 1 ≤ Nat.log 2 n + 1)) h3
      have hB_le : B_det + 1 ≤ n ^ 8 := by
        have ha : d ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hd_le_n 3
        have hb : k ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hk_le_n 3
        have hc : 5 * r₀ + n + 1 < n ^ 2 := by nlinarith
        have hmul : d ^ 3 * k ^ 3 * (5 * r₀ + n + 1) < n ^ 3 * n ^ 3 * n ^ 2 :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hb))
            (Nat.mul_lt_mul_of_pos_left hc (by positivity))
        have h8 : n ^ 3 * n ^ 3 * n ^ 2 = n ^ 8 := by ring
        dsimp only [B_det]; omega
      have hlogB : ((Nat.log 2 (B_det + 1) + 1 : ℕ) : ℝ) ≤ M_T * Real.log (n : ℝ) := by
        have h1 := nat_log2_le_real_log_35 (n := B_det + 1) (by omega)
        have h2 : Real.log ((B_det + 1 : ℕ) : ℝ) ≤ Real.log ((n ^ 8 : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hB_le)
        rw [Nat.cast_pow, Real.log_pow] at h2
        have h3 := div_le_div_of_nonneg_right h2 hlog2_pos.le
        push_cast at h1 h3 ⊢; rw [mul_div_assoc] at h3
        have heq : Real.log (n : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (n : ℝ) := by ring
        have hinv0 : (0 : ℝ) ≤ 1 / Real.log 2 := by positivity
        dsimp only [M_T]; nlinarith only [h1, h3, heq, hlogn_ge1, hinv0]
      dsimp only [T_det, M_T] at hlogB ⊢
      push_cast at hlogB ⊢
      have hterm0 : (0 : ℝ) ≤ (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by positivity
      exact max_le (hjM.trans (by linarith only [hterm0])) hlogB
    have hbd1 : ((d : ℝ) * (2 : ℝ) ^ (24 * k + 11) + 13 * (d : ℝ) * (k : ℝ)) * (4 / (n : ℝ)) ^ (2 * d) ≤
        C_term1 * (Real.log (n : ℝ)) ^ (2 * d) / (n : ℝ) ^ d := by
      have hpow_le : (4 / (n : ℝ)) ^ (2 * d) ≤ (4 : ℝ) ^ (2 * d) / (n : ℝ) ^ d := by
        rw [div_pow]
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos hn_pos d)
          (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ (n : ℝ)) (by omega : d ≤ 2 * d))
      have hlog_rat : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (2 * d) / (Real.log 2) ^ (2 * d) := by
        rw [one_le_div (pow_pos hlog2_pos (2 * d))]
        exact pow_le_pow_left₀ hlog2_pos.le hlogn_ge (2 * d)
      calc _ ≤ ((d : ℝ) * (2 : ℝ) ^ (24 * k + 11) + 13 * (d : ℝ) * (k : ℝ)) * ((4 : ℝ) ^ (2 * d) / (n : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ ≤ (((d : ℝ) * (2 : ℝ) ^ (24 * k + 11) + 13 * (d : ℝ) * (k : ℝ)) * ((4 : ℝ) ^ (2 * d) / (n : ℝ) ^ d)) *
              ((Real.log (n : ℝ)) ^ (2 * d) / (Real.log 2) ^ (2 * d)) :=
            le_mul_of_one_le_right (by positivity) hlog_rat
        _ = C_term1 * (Real.log (n : ℝ)) ^ (2 * d) / (n : ℝ) ^ d := by dsimp only [C_term1]; ring
    have hbd2 : 2 * (16 * Real.exp 9 * (k : ℝ) * (d : ℝ) * (T_det : ℝ) * ((r₀ + j₀ + 1 : ℕ) : ℝ) / (n : ℝ)) ^ d ≤
        C_term2 * (Real.log (n : ℝ)) ^ (2 * d) / (n : ℝ) ^ d := by
      have hbase : 16 * Real.exp 9 * (k : ℝ) * (d : ℝ) * (T_det : ℝ) * ((r₀ + j₀ + 1 : ℕ) : ℝ) / (n : ℝ) ≤
          (16 * Real.exp 9 * (k : ℝ) * (d : ℝ) * M_T * M_lin) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        have h1 := mul_le_mul hTdet_le hr0j0_le (Nat.cast_nonneg _) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 16 * Real.exp 9 * (k : ℝ) * (d : ℝ))
        linarith only [h2]
      calc _ ≤ 2 * ((16 * Real.exp 9 * (k : ℝ) * (d : ℝ) * M_T * M_lin) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))) ^ d :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase d) (by norm_num)
        _ = C_term2 * (Real.log (n : ℝ)) ^ (2 * d) / (n : ℝ) ^ d := by
            dsimp only [C_term2]; rw [mul_pow, div_pow, ← pow_mul]; ring
    have hCl_le : C_large ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
    calc |fullSpaceWalshCorrK K h n γ|
        ≤ C_term1 * (Real.log (n : ℝ)) ^ (2 * d) / (n : ℝ) ^ d +
          C_term2 * (Real.log (n : ℝ)) ^ (2 * d) / (n : ℝ) ^ d :=
          hclean.trans (add_le_add hbd1 hbd2)
      _ = C_large * (Real.log (n : ℝ)) ^ (2 * d) / (n : ℝ) ^ d := by dsimp only [C_large]; ring
      _ ≤ C * (Real.log (n : ℝ)) ^ (2 * d) / (n : ℝ) ^ d :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCl_le (pow_nonneg hlogn_pos.le _)) (pow_nonneg hn_pos.le d)
  · push Not at hbig
    have hCs_le : C_small ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
    have h1le : (1 : ℝ) ≤ C_small * (Real.log (n : ℝ)) ^ (2 * d) / (n : ℝ) ^ d := by
      dsimp only [C_small]
      rw [div_mul_eq_mul_div, div_div, one_le_div (by positivity), mul_comm ((Real.log 2) ^ (2 * d))]
      exact mul_le_mul (pow_le_pow_left₀ hn_pos.le (by exact_mod_cast le_of_lt hbig) d)
        (pow_le_pow_left₀ hlog2_pos.le hlogn_ge (2 * d)) (by positivity) (by positivity)
    calc |fullSpaceWalshCorrK K h n γ| ≤ 1 := abs_fullSpaceWalshCorrK_le_one h n γ
      _ ≤ C_small * (Real.log (n : ℝ)) ^ (2 * d) / (n : ℝ) ^ d := h1le
      _ ≤ C * (Real.log (n : ℝ)) ^ (2 * d) / (n : ℝ) ^ d :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCs_le (pow_nonneg hlogn_pos.le _)) (pow_nonneg hn_pos.le d)

/-- **Corollary (`thm_uniform_moving_shift_walsh_poly_power_Fq`)**:
Clean `O_{K,k,A}(n^{-A})` bound for every `A ≥ 1`, obtained by applying
`thm_uniform_moving_shift_walsh_arbitrary_poly_Fq` at depth `d = A + 1`. -/
theorem thm_uniform_moving_shift_walsh_poly_power_Fq {k : ℕ} (hk : 1 ≤ k)
    (A : ℕ) (_hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ h : Fin k → K[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
      ∀ γ : K[X] →+ ZMod 2,
        |fullSpaceWalshCorrK K h n γ| ≤ C / (n : ℝ) ^ A := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := thm_uniform_moving_shift_walsh_arbitrary_poly_Fq (K := K) hk (A + 1) (by omega)
  obtain ⟨N₀, _, hN₀⟩ := log_pow_le_rpow_of_ge_35 (C := 1) (α := 1) (M := 2 * (A + 1)) one_pos one_pos
  set C : ℝ := max C₁ ((N₀ : ℝ) ^ A + 1)
  refine ⟨C, lt_of_lt_of_le hC₁pos (le_max_left _ _), fun n hn2 h hinj hh_lt γ => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases hbig : N₀ ≤ n
  · have hlog := hN₀ n hbig
    rw [one_mul, Real.rpow_one] at hlog
    have h1 := hC₁ n hn2 h hinj hh_lt γ
    calc |fullSpaceWalshCorrK K h n γ|
        ≤ C₁ * (Real.log (n : ℝ)) ^ (2 * (A + 1)) / (n : ℝ) ^ (A + 1) := h1
      _ ≤ C₁ * (n : ℝ) / (n : ℝ) ^ (A + 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hC₁pos.le) (by positivity)
      _ = C₁ / (n : ℝ) ^ A := by rw [pow_succ]; field_simp [hn_pos.ne']
      _ ≤ C / (n : ℝ) ^ A := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hbig
    have hCge : (n : ℝ) ^ A ≤ C :=
      (pow_le_pow_left₀ hn_pos.le (show (n : ℝ) ≤ (N₀ : ℝ) by exact_mod_cast le_of_lt hbig) A).trans
        (le_trans (by linarith) (le_max_right C₁ _))
    calc |fullSpaceWalshCorrK K h n γ| ≤ 1 := abs_fullSpaceWalshCorrK_le_one h n γ
      _ ≤ C / (n : ℝ) ^ A := (one_le_div (pow_pos hn_pos A)).mpr hCge

theorem thm_uniform_moving_shift_walsh_arbitrary_poly_F2 {k : ℕ} (hk : 1 ≤ k)
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ h : Fin k → (ZMod 2)[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
      ∀ γ : (ZMod 2)[X] →+ ZMod 2,
        |fullSpaceWalshCorrK (ZMod 2) h n γ| ≤ C * (Real.log (n : ℝ)) ^ (2 * d) / (n : ℝ) ^ d :=
  thm_uniform_moving_shift_walsh_arbitrary_poly_Fq (K := ZMod 2) hk d hd

/-! ## Section 4: Theorem 5A-2b — Uniform Moving-Shift Super-Polynomial Walsh `L^∞` -/

set_option maxHeartbeats 600000 in
/-- Explicit estimate before selecting the depth or fixing the exponent loss.
The four numeric conditions bound the conductor cutoff, parameter sizes, and
the two terms of the moving-shift Walsh estimate respectively. -/
theorem uniform_walsh_at_depth {k n d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d)
    (h : Fin k → K[X]) (hinj : Function.Injective h) (hh_lt : ∀ i, (h i).natDegree < n)
    (γ : K[X] →+ ZMod 2) {ε : ℝ} (hεpos : 0 < ε) (hε10 : ε ≤ 1 / 10)
    (h4096 : 4096 ≤ n) (hlogn_gt1 : 1 < Real.log (n : ℝ))
    (hL1 : 32 * (k : ℝ) * Real.log 2 / ε ≤ Real.log (n : ℝ))
    (hL3 : Real.log 4 / ε ≤ Real.log (n : ℝ))
    (hd_le_logn : (d : ℝ) ≤ Real.log (n : ℝ))
    (hpow : ((2 ^ d : ℕ) : ℝ) ≤ ε * Real.log (n : ℝ) / (16 * (k : ℝ) * Real.log 2)) :
    let C_A : ℝ := 32 * (1 / Real.log 2 + 2) + 200 * (k : ℝ) + 500
    let C_B : ℝ := 64 * (k : ℝ) * (4 + 4 * (qK K : ℝ)) + 20000 * (1 / Real.log 2 + 2) + 1000
    let C_C : ℝ := 256 * Real.exp 9 * (k : ℝ) * (1 / Real.log 2 + 2) ^ 2 + 1000
    let C_D : ℝ := (2 : ℝ) ^ (24 * k + 12) + 13 * (k : ℝ) + 100
    C_A * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (ε / 16) →
    C_B * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) →
    C_C * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (ε / 2) →
    C_D * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) →
    |fullSpaceWalshCorrK K h n γ| ≤ 3 * (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) := by
  intro C_A C_B C_C C_D hNA_n hNB_n hNC_n hND_n
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  let X := ε * Real.log (n : ℝ) / (16 * (k : ℝ) * Real.log 2)
  have h2d_le_X : ((2 ^ d : ℕ) : ℝ) ≤ X := hpow
  set K_top := k * 2 ^ (d - 1)
  set A := 2 * d * 2 ^ (d - 1)
  set E_A := vdcExpThreshold (4 * K_top) A
  have hEA_le_rpow : (E_A : ℝ) ≤ 16 * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) := by
    have h1 : (E_A : ℝ) ≤ (2 : ℝ) ^ (7 * k * 2 ^ d + 4) := by
      exact_mod_cast vdcExpThreshold_le_two_pow_35b hk hd1
    have h2 : (2 : ℝ) ^ (7 * k * 2 ^ d + 4) = 16 * Real.exp ((7 * (k : ℝ) * ((2 ^ d : ℕ) : ℝ)) * Real.log 2) := by
      rw [pow_add, show (2 : ℝ) ^ 4 = 16 by norm_num, mul_comm _ (16 : ℝ)]
      congr 1
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      congr 1; push_cast; ring
    have h3 : 7 * (k : ℝ) * ((2 ^ d : ℕ) : ℝ) * Real.log 2 ≤ (7 / 16 : ℝ) * ε * Real.log (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h2d_le_X (by positivity : (0 : ℝ) ≤ 7 * (k : ℝ) * Real.log 2)
      have hsimp : 7 * (k : ℝ) * Real.log 2 * X = (7 / 16 : ℝ) * ε * Real.log (n : ℝ) := by
        dsimp only [X]; field_simp [hlog2_pos.ne', (by positivity : (k : ℝ) ≠ 0)]
      linarith only [hmul, hsimp]
    rw [h2] at h1
    calc (E_A : ℝ) ≤ 16 * Real.exp ((7 / 16 : ℝ) * ε * Real.log (n : ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) (by norm_num))
      _ = 16 * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
  have hk_le_n : k ≤ n := by
    have hl2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hk_le_L : (k : ℝ) ≤ 32 * (k : ℝ) * Real.log 2 / ε := by
      rw [le_div_iff₀ hεpos]; have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; nlinarith only [hk0, hl2, hε10]
    have hln_n : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith only [Real.log_le_sub_one_of_pos hn_pos]
    exact_mod_cast (hk_le_L.trans (hL1.trans hln_n))
  have hd_le_n : d ≤ n := by
    have hln_n : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith only [Real.log_le_sub_one_of_pos hn_pos]
    exact_mod_cast (hd_le_logn.trans hln_n)
  set r₀ := r0TargetUnif d k n
  set j₀ := 2 * E_A * (Nat.log 2 n + 1) + 16 * (3 * (4 * K_top) + 3) + 2 * r₀ + 10
  have hr0_le_log : (r₀ : ℝ) ≤ 24 * Real.log (n : ℝ) + 16 := by
    have hM_le : k ^ 2 * n + d ^ 2 * k ^ 3 + d + 1 ≤ n ^ 6 := by
      have ha : k ^ 2 * n ≤ n ^ 3 := by
        calc k ^ 2 * n ≤ n ^ 2 * n := Nat.mul_le_mul_right n (Nat.pow_le_pow_left hk_le_n 2)
          _ = n ^ 3 := by ring
      have hb : d ^ 2 * k ^ 3 ≤ n ^ 5 := by
        calc d ^ 2 * k ^ 3 ≤ n ^ 2 * n ^ 3 := Nat.mul_le_mul (Nat.pow_le_pow_left hd_le_n 2) (Nat.pow_le_pow_left hk_le_n 3)
          _ = n ^ 5 := by ring
      have h3 : n ^ 3 ≤ n ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
      have h1 : n ≤ n ^ 5 := by
        calc n = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
      have h6 : 4 * n ^ 5 ≤ n ^ 6 := by rw [pow_succ]; nlinarith
      omega
    have hlogM : ((Nat.log 2 (k ^ 2 * n + d ^ 2 * k ^ 3 + d + 1) : ℕ) : ℝ) ≤
        6 * (Real.log (n : ℝ) / Real.log 2) := by
      have h1 := nat_log2_le_real_log_35 (n := k ^ 2 * n + d ^ 2 * k ^ 3 + d + 1) (by omega)
      have h2 : Real.log ((k ^ 2 * n + d ^ 2 * k ^ 3 + d + 1 : ℕ) : ℝ) ≤ Real.log ((n ^ 6 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hM_le)
      rw [Nat.cast_pow, Real.log_pow] at h2
      have h3 := div_le_div_of_nonneg_right h2 hlog2_pos.le
      push_cast at h1 h3 ⊢; rw [mul_div_assoc] at h3; linarith only [h1, h3]
    have hl2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hdiv2 : Real.log (n : ℝ) / Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith only [hl2, hlogn_pos]
    have hr0_R : (r₀ : ℝ) ≤ 2 * (((Nat.log 2 (k ^ 2 * n + d ^ 2 * k ^ 3 + d + 1) : ℕ) : ℝ) + 1) + 13 := by
      exact_mod_cast r0TargetUnif_le_base_add_one d k n
    nlinarith only [hr0_R, hlogM, hdiv2]
  have hKtop_le_log : (K_top : ℝ) ≤ (k : ℝ) * Real.log (n : ℝ) := by
    have h1 : (K_top : ℝ) ≤ (k : ℝ) * ((2 ^ d : ℕ) : ℝ) := by
      dsimp only [K_top]; push_cast
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : d - 1 ≤ d)) (Nat.cast_nonneg _)
    have h2 : X ≤ Real.log (n : ℝ) := by
      dsimp only [X]; rw [div_le_iff₀ (by positivity)]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hl2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h16 : (1 : ℝ) ≤ 16 * (k : ℝ) * Real.log 2 := by nlinarith only [hk1, hl2]
      nlinarith only [hε10, h16, hlogn_pos]
    exact h1.trans (mul_le_mul_of_nonneg_left (h2d_le_X.trans h2) (Nat.cast_nonneg _))
  have hnrpow_ge1 : ∀ α : ℝ, 0 ≤ α → (1 : ℝ) ≤ (n : ℝ) ^ α := fun α hα =>
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hα
  have hlog_sq_le : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_gt1]
  have hj0_le_rpow : ((r₀ + j₀ + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) * ε) := by
    have hnl : ((Nat.log 2 n : ℕ) : ℝ) + 1 ≤ (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by
      have hnat := nat_log2_le_real_log_35 (n := n) (by omega)
      have heq : Real.log (n : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (n : ℝ) := by ring
      linarith only [hnat, heq, hlogn_gt1]
    have hpart1 : 2 * (E_A : ℝ) * (((Nat.log 2 n : ℕ) : ℝ) + 1) ≤
        (32 * (1 / Real.log 2 + 2) * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) := by
      have hmul := mul_le_mul hEA_le_rpow hnl (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2)
      have hcoef : (0 : ℝ) ≤ 32 * (1 / Real.log 2 + 2) * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) := by positivity
      nlinarith only [h2, hlog_sq_le, hcoef]
    have hpart2 : (16 * (3 * (4 * (K_top : ℝ)) + 3) + 3 * (r₀ : ℝ) + 11) ≤
        (200 * (k : ℝ) + 500) * (Real.log (n : ℝ)) ^ 2 := by
      have h1sq : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_gt1]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith only [hKtop_le_log, hr0_le_log, hlog_sq_le, h1sq, hk0]
    have hpart2' : (16 * (3 * (4 * (K_top : ℝ)) + 3) + 3 * (r₀ : ℝ) + 11) ≤
        ((200 * (k : ℝ) + 500) * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) :=
      le_mul_of_one_le_right (by positivity) (hnrpow_ge1 _ (by positivity)) |> le_trans hpart2
    have hsum_nat : ((r₀ + j₀ + 1 : ℕ) : ℝ) =
        2 * (E_A : ℝ) * (((Nat.log 2 n : ℕ) : ℝ) + 1) +
          (16 * (3 * (4 * (K_top : ℝ)) + 3) + 3 * (r₀ : ℝ) + 11) := by
      dsimp only [j₀]; push_cast; ring
    rw [hsum_nat]
    calc _ ≤ (C_A * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) := by
          dsimp only [C_A]; linarith only [hpart1, hpart2']
      _ ≤ (n : ℝ) ^ (ε / 16) * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) :=
          mul_le_mul_of_nonneg_right hNA_n (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ ((1 / 2 : ℝ) * ε) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hj0_rpow : (j₀ : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) * ε) :=
    le_trans (by exact_mod_cast (by omega : j₀ ≤ r₀ + j₀ + 1)) hj0_le_rpow
  have hsqrt_le_n : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
    conv_rhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have h16d : 16 * d ≤ n := by
    have hR : 16 * (d : ℝ) ≤ (n : ℝ) := by
      have hCB : (16 : ℝ) ≤ C_B := by dsimp only [C_B]; linarith only [show (0 : ℝ) ≤ 64 * (k : ℝ) * (4 + 4 * (qK K : ℝ)) + 20000 * (1 / Real.log 2 + 2) by positivity]
      have h1 : 16 * Real.log (n : ℝ) ≤ C_B * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hCB, hlogn_gt1]
      linarith only [hd_le_logn, h1, hNB_n, hsqrt_le_n]
    exact_mod_cast hR
  have h16r0 : 16 * r₀ ≤ n := by
    have hR : 16 * (r₀ : ℝ) ≤ (n : ℝ) := by
      have hCB : (1000 : ℝ) ≤ C_B := by dsimp only [C_B]; linarith only [show (0 : ℝ) ≤ 64 * (k : ℝ) * (4 + 4 * (qK K : ℝ)) + 20000 * (1 / Real.log 2 + 2) by positivity]
      have h1 : 16 * (r₀ : ℝ) ≤ 1000 * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hr0_le_log, hlogn_gt1]
      have hsq0 : (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
      nlinarith only [h1, hCB, hNB_n, hsqrt_le_n, hsq0]
    exact_mod_cast hR
  have hnrpow_half : (n : ℝ) ^ ((1 / 2 : ℝ) * ε) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith only [hε10])
  have hnrpow_eps : (n : ℝ) ^ ε ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith only [hε10])
  have hsqrt_sq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have h32dj0 : 32 * d * j₀ ≤ n := by
    have hR : 32 * (d : ℝ) * (j₀ : ℝ) ≤ (n : ℝ) := calc
      _ ≤ (32 * Real.log (n : ℝ)) * (n : ℝ) ^ ((1 / 2 : ℝ) * ε) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hd_le_logn (by norm_num)) hj0_rpow (Nat.cast_nonneg _) (by positivity)
      _ ≤ (C_B * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul (by
          have hCB : (32 : ℝ) ≤ C_B := by dsimp only [C_B]; linarith only [show (0 : ℝ) ≤ 64 * (k : ℝ) * (4 + 4 * (qK K : ℝ)) + 20000 * (1 / Real.log 2 + 2) by positivity]
          exact mul_le_mul hCB hlog_sq_le hlogn_pos.le (by dsimp only [C_B]; positivity)) hnrpow_half (Real.rpow_nonneg hn_pos.le _) (by positivity)
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hNB_n (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) := hsqrt_sq
    exact_mod_cast hR
  have h32R : 32 * K_top * (4 * j₀ + 4 * qK K * j₀ ^ 2) ≤ n := by
    have hj0sq : (j₀ : ℝ) ^ 2 ≤ (n : ℝ) ^ ε := by
      calc (j₀ : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((1 / 2 : ℝ) * ε)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hj0_rpow 2
        _ = (n : ℝ) ^ ε := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hn_pos.le]; congr 1; push_cast; ring
    have hR : 32 * (K_top : ℝ) * (4 * (j₀ : ℝ) + 4 * (qK K : ℝ) * (j₀ : ℝ) ^ 2) ≤ (n : ℝ) := calc
      _ ≤ 32 * ((k : ℝ) * Real.log (n : ℝ)) * ((4 + 4 * (qK K : ℝ)) * (n : ℝ) ^ ε) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hKtop_le_log (by norm_num)) ?_ (by positivity) (by positivity)
        have hj01 : (j₀ : ℝ) ≤ (n : ℝ) ^ ε :=
          hj0_rpow.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith only [hεpos]))
        have hq0 : (0 : ℝ) ≤ (qK K : ℝ) := by positivity
        nlinarith only [hj01, hj0sq, hq0]
      _ = (32 * (k : ℝ) * (4 + 4 * (qK K : ℝ)) * Real.log (n : ℝ)) * (n : ℝ) ^ ε := by ring
      _ ≤ (C_B * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul (by
          have hCB : 32 * (k : ℝ) * (4 + 4 * (qK K : ℝ)) ≤ C_B := by
            dsimp only [C_B]; linarith only [show (0 : ℝ) ≤ 32 * (k : ℝ) * (4 + 4 * (qK K : ℝ)) + 20000 * (1 / Real.log 2 + 2) + 1000 by positivity]
          exact mul_le_mul hCB hlog_sq_le hlogn_pos.le (by dsimp only [C_B]; positivity)) hnrpow_eps (Real.rpow_nonneg hn_pos.le _) (by positivity)
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hNB_n (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) := hsqrt_sq
    exact_mod_cast hR
  have h1024E : 1024 * E_A * (Nat.log 2 n + 1) ≤ n := by
    have hnl : ((Nat.log 2 n : ℕ) : ℝ) + 1 ≤ (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by
      have hnat := nat_log2_le_real_log_35 (n := n) (by omega)
      have heq : Real.log (n : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (n : ℝ) := by ring
      linarith only [hnat, heq, hlogn_gt1]
    have hR : 1024 * (E_A : ℝ) * (((Nat.log 2 n : ℕ) : ℝ) + 1) ≤ (n : ℝ) := calc
      _ ≤ 1024 * (16 * (n : ℝ) ^ ((7 / 16 : ℝ) * ε)) * ((1 / Real.log 2 + 2) * Real.log (n : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hEA_le_rpow (by norm_num)) hnl (by positivity) (by positivity)
      _ = (16384 * (1 / Real.log 2 + 2) * Real.log (n : ℝ)) * (n : ℝ) ^ ((7 / 16 : ℝ) * ε) := by ring
      _ ≤ (C_B * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul (by
          have hCB : 16384 * (1 / Real.log 2 + 2) ≤ C_B := by
            dsimp only [C_B]; linarith only [show (0 : ℝ) ≤ 64 * (k : ℝ) * (4 + 4 * (qK K : ℝ)) + 3616 * (1 / Real.log 2 + 2) + 1000 by positivity]
          exact mul_le_mul hCB hlog_sq_le hlogn_pos.le (by dsimp only [C_B]; positivity))
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith only [hε10]))
          (Real.rpow_nonneg hn_pos.le _) (by positivity)
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hNB_n (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) := hsqrt_sq
    exact_mod_cast hR
  have hclean := abs_fullSpaceWalshCorrK_le_clean_unif (K := K) hk hd1 h hinj hh_lt γ
    h4096 h16d h16r0 (by dsimp only [j₀, E_A, K_top, A]; omega) h32dj0 h32R h1024E
  have h4_le_neps : (4 : ℝ) ≤ (n : ℝ) ^ ε := by
    have h1 : Real.log 4 ≤ ε * Real.log (n : ℝ) := by linarith only [(div_le_iff₀ hεpos).mp hL3]
    rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
    calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (ε * Real.log (n : ℝ)) := Real.exp_le_exp.mpr h1
  have hbd1 : ((d : ℝ) * (2 : ℝ) ^ (24 * k + 11) + 13 * (d : ℝ) * (k : ℝ)) * (4 / (n : ℝ)) ^ (2 * d) ≤
      (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) := by
    have hpref : (d : ℝ) * (2 : ℝ) ^ (24 * k + 11) + 13 * (d : ℝ) * (k : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (d : ℝ) * (2 : ℝ) ^ (24 * k + 11) + 13 * (d : ℝ) * (k : ℝ) ≤ C_D * (Real.log (n : ℝ)) ^ 2 := by
        have hCD : (2 : ℝ) ^ (24 * k + 11) + 13 * (k : ℝ) ≤ C_D := by
          dsimp only [C_D]
          have hpow : (2 : ℝ) ^ (24 * k + 11) ≤ (2 : ℝ) ^ (24 * k + 12) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith only [hpow]
        calc (d : ℝ) * (2 : ℝ) ^ (24 * k + 11) + 13 * (d : ℝ) * (k : ℝ)
            = ((2 : ℝ) ^ (24 * k + 11) + 13 * (k : ℝ)) * (d : ℝ) := by ring
          _ ≤ C_D * (Real.log (n : ℝ)) ^ 2 :=
              mul_le_mul hCD (hd_le_logn.trans hlog_sq_le) (Nat.cast_nonneg d) (by dsimp only [C_D]; positivity)
      exact h1.trans hND_n
    have h4sq : (4 : ℝ) ^ (2 * d) ≤ ((n : ℝ) ^ ε) ^ (2 * d) := pow_le_pow_left₀ (by norm_num) h4_le_neps (2 * d)
    have h2d_eq : (4 / (n : ℝ)) ^ (2 * d) ≤ (n : ℝ) ^ (-2 * (1 - ε) * (d : ℝ)) := by
      rw [div_pow]
      calc (4 : ℝ) ^ (2 * d) / (n : ℝ) ^ (2 * d)
          ≤ ((n : ℝ) ^ ε) ^ (2 * d) / (n : ℝ) ^ (2 * d) :=
            div_le_div_of_nonneg_right h4sq (pow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (-2 * (1 - ε) * (d : ℝ)) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ ε), ← Real.rpow_mul hn_pos.le,
              ← Real.rpow_natCast (n : ℝ) (2 * d), ← Real.rpow_sub hn_pos]
            congr 1; push_cast; ring
    have hexp_le : (1 / 2 : ℝ) + (-2 * (1 - ε) * (d : ℝ)) ≤ -(1 - ε) * (d : ℝ) := by
      have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      nlinarith only [hε10, hd1R]
    calc ((d : ℝ) * (2 : ℝ) ^ (24 * k + 11) + 13 * (d : ℝ) * (k : ℝ)) * (4 / (n : ℝ)) ^ (2 * d)
        ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-2 * (1 - ε) * (d : ℝ)) :=
          mul_le_mul hpref h2d_eq (by positivity) (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ ((1 / 2 : ℝ) + (-2 * (1 - ε) * (d : ℝ))) := (Real.rpow_add hn_pos _ _).symm
      _ ≤ (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hexp_le
  set jMin := Nat.log 2 (2 * d) + 1
  set B_det := d ^ 3 * k ^ 3 * (5 * r₀ + n + 1)
  set T_det := max jMin (Nat.log 2 (B_det + 1) + 1)
  have hTdet_le : (T_det : ℝ) ≤ 9 * (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by
    have hjM : (jMin : ℝ) ≤ (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by
      have h1 : 2 * d ≤ n := by omega
      have h2 : Nat.log 2 (2 * d) ≤ Nat.log 2 n := Nat.log_mono_right h1
      have h3 : ((Nat.log 2 n : ℕ) : ℝ) + 1 ≤ (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by
        have hnat := nat_log2_le_real_log_35 (n := n) (by omega)
        have heq : Real.log (n : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (n : ℝ) := by ring
        linarith only [hnat, heq, hlogn_gt1]
      dsimp only [jMin]; exact le_trans (by exact_mod_cast (by omega : Nat.log 2 (2 * d) + 1 ≤ Nat.log 2 n + 1)) h3
    have hB_le : B_det + 1 ≤ n ^ 8 := by
      have ha : d ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hd_le_n 3
      have hb : k ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hk_le_n 3
      have hc : 5 * r₀ + n + 1 < n ^ 2 := by nlinarith
      have hmul : d ^ 3 * k ^ 3 * (5 * r₀ + n + 1) < n ^ 3 * n ^ 3 * n ^ 2 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hb))
          (Nat.mul_lt_mul_of_pos_left hc (by positivity))
      have h8 : n ^ 3 * n ^ 3 * n ^ 2 = n ^ 8 := by ring
      dsimp only [B_det]; omega
    have hlogB : ((Nat.log 2 (B_det + 1) + 1 : ℕ) : ℝ) ≤ 9 * (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by
      have h1 := nat_log2_le_real_log_35 (n := B_det + 1) (by omega)
      have h2 : Real.log ((B_det + 1 : ℕ) : ℝ) ≤ Real.log ((n ^ 8 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hB_le)
      rw [Nat.cast_pow, Real.log_pow] at h2
      have h3 := div_le_div_of_nonneg_right h2 hlog2_pos.le
      push_cast at h1 h3 ⊢; rw [mul_div_assoc] at h3
      have heq : Real.log (n : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (n : ℝ) := by ring
      have hinv0 : (0 : ℝ) ≤ 1 / Real.log 2 := by positivity
      nlinarith only [h1, h3, heq, hlogn_gt1, hinv0]
    dsimp only [T_det]
    push_cast at hlogB ⊢
    have hterm0 : (0 : ℝ) ≤ (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by positivity
    exact max_le (hjM.trans (by linarith only [hterm0])) hlogB
  have hbd2 : 2 * (16 * Real.exp 9 * (k : ℝ) * (d : ℝ) * (T_det : ℝ) * ((r₀ + j₀ + 1 : ℕ) : ℝ) / (n : ℝ)) ^ d ≤
      2 * (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) := by
    have hnum : 16 * Real.exp 9 * (k : ℝ) * (d : ℝ) * (T_det : ℝ) * ((r₀ + j₀ + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ε := by
      have hpref : 16 * Real.exp 9 * (k : ℝ) * (d : ℝ) * (T_det : ℝ) ≤ C_C * (Real.log (n : ℝ)) ^ 3 := by
        have h1 : (d : ℝ) * (T_det : ℝ) ≤ 9 * (1 / Real.log 2 + 2) * (Real.log (n : ℝ)) ^ 2 := by
          have := mul_le_mul hd_le_logn hTdet_le (Nat.cast_nonneg _) hlogn_pos.le
          linarith only [this]
        have h2 : 16 * Real.exp 9 * (k : ℝ) * ((d : ℝ) * (T_det : ℝ)) ≤
            (144 * Real.exp 9 * (k : ℝ) * (1 / Real.log 2 + 2)) * (Real.log (n : ℝ)) ^ 2 := by
          have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 16 * Real.exp 9 * (k : ℝ))
          linarith only [this]
        have hsq3 : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith only [hlogn_gt1]
        have h1le : (1 : ℝ) ≤ (1 / Real.log 2 + 2) := by linarith only [show (0 : ℝ) ≤ 1 / Real.log 2 by positivity]
        have hCC : 144 * Real.exp 9 * (k : ℝ) * (1 / Real.log 2 + 2) ≤ C_C := by
          dsimp only [C_C]
          have hsq_ge : (1 / Real.log 2 + 2) ≤ (1 / Real.log 2 + 2) ^ 2 := by nlinarith only [h1le]
          have hmul := mul_le_mul_of_nonneg_left hsq_ge (by positivity : (0 : ℝ) ≤ 144 * Real.exp 9 * (k : ℝ))
          have hpos := (by positivity : (0 : ℝ) ≤ 112 * Real.exp 9 * (k : ℝ) * (1 / Real.log 2 + 2) ^ 2)
          linarith only [hmul, hpos]
        calc 16 * Real.exp 9 * (k : ℝ) * (d : ℝ) * (T_det : ℝ)
            = 16 * Real.exp 9 * (k : ℝ) * ((d : ℝ) * (T_det : ℝ)) := by ring
          _ ≤ C_C * (Real.log (n : ℝ)) ^ 3 :=
              h2.trans (mul_le_mul hCC hsq3 (sq_nonneg _) (by positivity))
      calc _ ≤ (C_C * (Real.log (n : ℝ)) ^ 3) * (n : ℝ) ^ ((1 / 2 : ℝ) * ε) :=
            mul_le_mul hpref hj0_le_rpow (Nat.cast_nonneg _) (by positivity)
        _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ ((1 / 2 : ℝ) * ε) :=
            mul_le_mul_of_nonneg_right hNC_n (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ ε := by rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hbase : 16 * Real.exp 9 * (k : ℝ) * (d : ℝ) * (T_det : ℝ) * ((r₀ + j₀ + 1 : ℕ) : ℝ) / (n : ℝ) ≤
        (n : ℝ) ^ (-(1 - ε)) := by
      calc _ ≤ (n : ℝ) ^ ε / (n : ℝ) := div_le_div_of_nonneg_right hnum hn_pos.le
        _ = (n : ℝ) ^ (-(1 - ε)) := by
            rw [show (n : ℝ) ^ ε / (n : ℝ) = (n : ℝ) ^ ε / (n : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_sub hn_pos]; congr 1; ring
    calc _ ≤ 2 * ((n : ℝ) ^ (-(1 - ε))) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase d) (by norm_num)
      _ = 2 * (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ _) d, ← Real.rpow_mul hn_pos.le]
  calc |fullSpaceWalshCorrK K h n γ|
      ≤ (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) + 2 * (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) :=
        hclean.trans (add_le_add hbd1 hbd2)
    _ = 3 * (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) := by ring

set_option maxHeartbeats 600000 in
/-- **Theorem 5A-2b (Uniform Moving-Shift Super-Polynomial Walsh `L^∞` over Every `𝔽_{2^r}[T]`)**:
For every `k ≥ 1` and every `c < 1 / Real.log 2`, there exists `C = C(K, k, c) > 0` **completely
independent of `h` and `γ`** such that for all `n ≥ 3`, ALL injective `h : Fin k → K[X]` with
`∀ i, (h i).natDegree < n`, and ALL additive characters `γ : K[X] →+ ZMod 2`:
`|fullSpaceWalshCorrK K h n γ| ≤ C * Real.exp (-c * Real.log n * Real.log (Real.log n))`. -/
theorem thm_uniform_moving_shift_walsh_superpoly_Fq {k : ℕ} (hk : 1 ≤ k)
    {c : ℝ} (hc : c < 1 / Real.log 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∀ h : Fin k → K[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
      ∀ γ : K[X] →+ ZMod 2,
        |fullSpaceWalshCorrK K h n γ| ≤
          C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  by_cases hc0 : c ≤ 0
  · refine ⟨1, one_pos, fun n hn3 h _ _ γ => ?_⟩
    rw [one_mul]
    have hlogn_gt1 : 1 < Real.log (n : ℝ) :=
      lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
    have harg_nn : 0 ≤ -c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hll_pos.le
    exact (abs_fullSpaceWalshCorrK_le_one h n γ).trans (Real.one_le_exp harg_nn)
  push Not at hc0
  set δ : ℝ := 1 - c * Real.log 2
  have hδpos : 0 < δ := by have := (lt_div_iff₀ hlog2_pos).mp hc; linarith
  set ε : ℝ := min (1 / 10 : ℝ) (δ / 4)
  have hεpos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε10 : ε ≤ 1 / 10 := min_le_left _ _
  have hε_gap : 0 < (1 - ε) / Real.log 2 - c := by
    have hεd : ε ≤ δ / 4 := min_le_right _ _
    have h1 : c * Real.log 2 < 1 - ε := by linarith
    have h2 := (lt_div_iff₀ hlog2_pos).mpr h1
    linarith
  set C_d : ℝ := Real.log (16 * (k : ℝ) * Real.log 2 / ε) / Real.log 2 + 1
  -- Threshold A: `r₀ + j₀ + 1 ≤ n^{ε/2}`
  set C_A : ℝ := 32 * (1 / Real.log 2 + 2) + 200 * (k : ℝ) + 500
  obtain ⟨N_A, _, hN_A⟩ := log_pow_le_rpow_of_ge_35 (C := C_A) (α := ε / 16) (M := 2) (by positivity) (by positivity)
  -- Threshold B: `16 * d ≤ n`, `16 * r₀ ≤ n`, `32 * d * j₀ ≤ n`, `32 * K_top * (4*j₀ + 4*q*j₀^2) ≤ n`, `1024 * E_A * (log₂ n + 1) ≤ n`
  set C_B : ℝ := 64 * (k : ℝ) * (4 + 4 * (qK K : ℝ)) + 20000 * (1 / Real.log 2 + 2) + 1000
  obtain ⟨N_B, _, hN_B⟩ := log_pow_le_rpow_of_ge_35 (C := C_B) (α := (1 / 2 : ℝ)) (M := 2) (by positivity) (by norm_num)
  -- Threshold C: Term 2 base `16 * exp 9 * k * d * T_det * (r₀ + j₀ + 1) ≤ n^ε`
  set C_C : ℝ := 256 * Real.exp 9 * (k : ℝ) * (1 / Real.log 2 + 2) ^ 2 + 1000
  obtain ⟨N_C, _, hN_C⟩ := log_pow_le_rpow_of_ge_35 (C := C_C) (α := ε / 2) (M := 3) (by positivity) (by positivity)
  -- Threshold D: Term 1 prefactor
  set C_D : ℝ := (2 : ℝ) ^ (24 * k + 12) + 13 * (k : ℝ) + 100
  obtain ⟨N_D, _, hN_D⟩ := log_pow_le_rpow_of_ge_35 (C := C_D) (α := (1 / 2 : ℝ)) (M := 2) (by positivity) (by norm_num)
  -- Threshold E: `X ≥ 2`, `4 ≤ n^ε`, `((1-ε)/log 2 - c) * log (log n) ≥ (1-ε) * max 0 C_d`
  set L_need : ℝ := max (32 * (k : ℝ) * Real.log 2 / ε)
    (max (Real.exp ((1 - ε) * max 0 C_d / ((1 - ε) / Real.log 2 - c)))
      (max (Real.log 4 / ε) 1000))
  set N_E : ℕ := max 4096 (Nat.ceil (Real.exp L_need) + 1)
  set N₀ : ℕ := max (max N_A N_B) (max (max N_C N_D) N_E)
  set C_small : ℝ := Real.exp (c * Real.log (N₀ : ℝ) * Real.log (Real.log (N₀ : ℝ)))
  set C : ℝ := max 3 C_small
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun n hn3 h hinj hh_lt γ => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_gt1 : 1 < Real.log (n : ℝ) :=
    lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  by_cases hbig : N₀ ≤ n
  · have h4096 : 4096 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hbig
    have hlogn_ge_L : L_need ≤ Real.log (n : ℝ) := by
      have h1 : Nat.ceil (Real.exp L_need) ≤ n := by
        have := le_trans (le_trans (le_max_right 4096 _) (le_trans (le_max_right _ _) (le_max_right _ _))) hbig
        omega
      have h2 : Real.exp L_need ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
      rwa [Real.le_log_iff_exp_le hn_pos]
    set X : ℝ := ε * Real.log (n : ℝ) / (16 * (k : ℝ) * Real.log 2)
    have hX_ge2 : 2 ≤ X := by
      have hL1 : 32 * (k : ℝ) * Real.log 2 / ε ≤ Real.log (n : ℝ) :=
        le_trans (le_max_left _ _) hlogn_ge_L
      dsimp only [X]; rw [le_div_iff₀ (by positivity)]
      have := (div_le_iff₀ hεpos).mp hL1; linarith
    have hX_pos : 0 < X := by linarith
    set d : ℕ := Nat.floor (Real.log X / Real.log 2)
    have hd1 : 1 ≤ d := by
      have h1 : (1 : ℝ) ≤ Real.log X / Real.log 2 := by
        rw [one_le_div hlog2_pos]; exact Real.log_le_log (by norm_num) hX_ge2
      exact Nat.le_floor h1
    have hd_le_logX : (d : ℝ) ≤ Real.log X / Real.log 2 := Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le)
    have h2d_le_X : ((2 ^ d : ℕ) : ℝ) ≤ X := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      have h1 : (2 : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      rw [h1]
      calc Real.exp ((d : ℝ) * Real.log 2) ≤ Real.exp (Real.log X) :=
            Real.exp_le_exp.mpr ((le_div_iff₀ hlog2_pos).mp hd_le_logX)
        _ = X := Real.exp_log hX_pos
    have hd_le_logn : (d : ℝ) ≤ Real.log (n : ℝ) := by
      have h1 : (d : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
      have h2 : X ≤ Real.log (n : ℝ) := by
        dsimp only [X]; rw [div_le_iff₀ (by positivity)]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hl2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have h16 : (1 : ℝ) ≤ 16 * (k : ℝ) * Real.log 2 := by nlinarith only [hk1, hl2]
        nlinarith only [hε10, h16, hlogn_pos]
      linarith
    have hd_ge_ll : Real.log (Real.log (n : ℝ)) / Real.log 2 - C_d ≤ (d : ℝ) := by
      have hfl : Real.log X / Real.log 2 - 1 < (d : ℝ) := by
        linarith [Nat.lt_floor_add_one (Real.log X / Real.log 2)]
      have hlogX : Real.log X = Real.log (Real.log (n : ℝ)) - Real.log (16 * (k : ℝ) * Real.log 2 / ε) := by
        have hXeq : X = Real.log (n : ℝ) / (16 * (k : ℝ) * Real.log 2 / ε) := by
          dsimp only [X]; field_simp [hεpos.ne', hlog2_pos.ne', (by positivity : (k : ℝ) ≠ 0)]
        rw [hXeq, Real.log_div hlogn_pos.ne' (by positivity)]
      rw [hlogX, sub_div] at hfl
      dsimp only [C_d]; linarith
    have hNA_n : C_A * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (ε / 16) :=
      hN_A n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hbig)
    have hNB_n : C_B * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      hN_B n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hbig)
    have hNC_n : C_C * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (ε / 2) :=
      hN_C n (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hbig)
    have hND_n : C_D * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      hN_D n (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hbig)
    have hdepth := uniform_walsh_at_depth (K := K) hk hd1 h hinj hh_lt γ hεpos hε10
      h4096 hlogn_gt1 ((le_max_left _ _).trans hlogn_ge_L)
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlogn_ge_L)))
      hd_le_logn h2d_le_X hNA_n hNB_n hNC_n hND_n
    have hexp_final : (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) ≤
        Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
      rw [Real.rpow_def_of_pos hn_pos]
      refine Real.exp_le_exp.mpr ?_
      have hL2 : Real.exp ((1 - ε) * max 0 C_d / ((1 - ε) / Real.log 2 - c)) ≤ Real.log (n : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogn_ge_L
      have hll_ge : (1 - ε) * max 0 C_d / ((1 - ε) / Real.log 2 - c) ≤ Real.log (Real.log (n : ℝ)) := by
        rwa [Real.le_log_iff_exp_le hlogn_pos]
      have hmul := (div_le_iff₀ hε_gap).mp hll_ge
      have hd_comb : c * Real.log (Real.log (n : ℝ)) ≤ (1 - ε) * (d : ℝ) := by
        have h1 : (1 - ε) * (Real.log (Real.log (n : ℝ)) / Real.log 2 - C_d) ≤ (1 - ε) * (d : ℝ) :=
          mul_le_mul_of_nonneg_left hd_ge_ll (by linarith only [hε10])
        have h2 : (1 - ε) * C_d ≤ (1 - ε) * max 0 C_d :=
          mul_le_mul_of_nonneg_left (le_max_right 0 C_d) (by linarith only [hε10])
        have hdiv_eq : (1 - ε) * (Real.log (Real.log (n : ℝ)) / Real.log 2) =
            ((1 - ε) / Real.log 2) * Real.log (Real.log (n : ℝ)) := by ring
        linarith only [h1, h2, hmul, hdiv_eq]
      nlinarith only [hd_comb, hlogn_pos]
    have h3_le : (3 : ℝ) ≤ C := le_max_left _ _
    calc |fullSpaceWalshCorrK K h n γ|
        ≤ 3 * (n : ℝ) ^ (-(1 - ε) * (d : ℝ)) := hdepth
      _ ≤ C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
          mul_le_mul h3_le hexp_final (Real.rpow_nonneg hn_pos.le _) (by linarith only [h3_le])
  · push Not at hbig
    have hCs_le : C_small ≤ C := le_max_right _ _
    have hmon : c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        c * Real.log (N₀ : ℝ) * Real.log (Real.log (N₀ : ℝ)) := by
      have hl1 : Real.log (n : ℝ) ≤ Real.log (N₀ : ℝ) :=
        Real.log_le_log hn_pos (by exact_mod_cast le_of_lt hbig)
      have hl2 : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (N₀ : ℝ)) :=
        Real.log_le_log hlogn_pos hl1
      exact mul_le_mul (mul_le_mul_of_nonneg_left hl1 hc0.le) hl2 hll_pos.le (by positivity)
    have h1le : (1 : ℝ) ≤ C_small * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
      dsimp only [C_small]; rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc |fullSpaceWalshCorrK K h n γ| ≤ 1 := abs_fullSpaceWalshCorrK_le_one h n γ
      _ ≤ C_small * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := h1le
      _ ≤ C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hCs_le (Real.exp_pos _).le

/-- **Theorem 5A-2b over `𝔽₂[T]` (`ZMod 2`)**:
Uniform moving-shift super-polynomial Walsh `L^∞` over `𝔽₂[T]`, achieving the sharp exponent
`exp(-c (ln n)(ln ln n))` for every `c < 1 / ln 2`. -/
theorem thm_uniform_moving_shift_walsh_superpoly_F2 {k : ℕ} (hk : 1 ≤ k)
    {c : ℝ} (hc : c < 1 / Real.log 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∀ h : Fin k → (ZMod 2)[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
      ∀ γ : (ZMod 2)[X] →+ ZMod 2,
        |fullSpaceWalshCorrK (ZMod 2) h n γ| ≤
          C * Real.exp (-c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
  thm_uniform_moving_shift_walsh_superpoly_Fq (K := ZMod 2) hk hc

end SuperPolyChar2.Part35
