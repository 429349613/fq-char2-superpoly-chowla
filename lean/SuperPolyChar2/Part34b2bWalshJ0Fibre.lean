/-
Copyright (c) 2026 Changlong Du. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Depends on upstream `Char2Chowla` (`CappuChira/fq-char2-full-chowla-collapse`, MIT license).
-/
import SuperPolyChar2.Part34bDilatedAxisVdCAndSelberg
import Char2Chowla.Part25d1GowersNormAndParsevalLift

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Frontier 5A-1c — Part 34b2: Single-`μ` Walsh `L^∞` Multi-Axis Engine (Zero-Loss `c < 1 / ln 2`)

Proves the uniform single-Möbius Walsh `L^∞` bound over every characteristic-2 finite field `K`
without editing any `Part32*` file:
1. For `j ≥ 1`: the `j`-fold multiplicative difference of a linear Walsh character `walshSign (γ (X^{n'} + x))`
   is constant in `v` (and `±1`), so `Part32d.good_fibre_avg_le_genLam` applies verbatim!
2. For `j = 0`: one Cauchy–Schwarz step along `Y_0 = axisSubgroupK (π 0)` via
   `Part32b.d_step_cs_direction_elim` eliminates the linear Walsh character completely (`|walshSign (γ u)| = 1`)
   and reduces to a 2-shift single-fibre sum `μ(F + π₀ W²) μ(F + π₀ (W + W₀)²)`, handled directly by
   `Part32b.genLam_vdc_avg_le_of_params_pow` with `L := 2` and `compU P := {0, Lam * W₀}`!
3. Combines `j = 0` and `j ≥ 1` into `abs_singleMuWalshCorrK_le_clean` uniformly over ALL
   `γ : K[X] →+ ZMod 2`, directly powering both `O((ln n)^d / n^d)` (MF-5) and sharp
   `exp(-c (ln n)(ln ln n))` (`c < 1 / ln 2`) for single-Liouville Walsh `L^∞` and `U²` (`c < 1 / (2 ln 2)`).
-/

namespace SuperPolyChar2.Part34

open Polynomial Finset
open Char2Chowla.Part25d1
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C
open Char2Chowla.Part27b2D
open Char2Chowla.Part29c1
open SuperPolyChar2.Part32a
open SuperPolyChar2.Part32b
open SuperPolyChar2.Part32c
open SuperPolyChar2.Part32d
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance instFintypeDegreeLTK_34b2b (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (degreeLT F n) := fintypeDegreeLTK F n

noncomputable local instance instFintypeMonicDegK_34b2b (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n

/-! ## Section 1: Single-`μ` Walsh Correlation & `deltaListR` Phase Annihilation -/

/-- Single-Möbius Walsh-twisted correlation on `MonicDegK K n'`. -/
noncomputable def singleMuWalshCorrK (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (n' : ℕ) (γ : K[X] →+ ZMod 2) : ℝ :=
  (1 / (qK K : ℝ) ^ n') * ∑ F : MonicDegK K n', walshSign (γ F.1) * (muK F.1 : ℝ)

/-- Real-valued single-Möbius Walsh integrand on `degreeLT K n'`. -/
noncomputable def singleMuWalshIntegrandK (γ : K[X] →+ ZMod 2) (n' : ℕ) (x : degreeLT K n') : ℝ :=
  walshSign (γ (monicOfDegLT (K := K) n' x).1) * (muK (monicOfDegLT (K := K) n' x).1 : ℝ)

theorem abs_walshSign_eq_one (a : ZMod 2) : |walshSign a| = 1 := by
  unfold walshSign; split_ifs <;> norm_num

omit [Fintype K] in
theorem abs_singleMuWalshIntegrandK_le_one (γ : K[X] →+ ZMod 2) (n' : ℕ) (x : degreeLT K n') :
    |singleMuWalshIntegrandK γ n' x| ≤ 1 := by
  unfold singleMuWalshIntegrandK
  rw [abs_mul, abs_walshSign_eq_one, one_mul]
  have hmu : |muK (monicOfDegLT (K := K) n' x).1| ≤ 1 := by
    unfold muK; split_ifs <;> simp [abs_pow]
  exact_mod_cast hmu

theorem singleMuWalshCorrK_eq_avg_degLT (γ : K[X] →+ ZMod 2) (n' : ℕ) :
    singleMuWalshCorrK K n' γ =
      (∑ x : degreeLT K n', singleMuWalshIntegrandK γ n' x) / (Fintype.card (degreeLT K n') : ℝ) := by
  unfold singleMuWalshCorrK singleMuWalshIntegrandK
  rw [card_degreeLTK, Nat.cast_pow, one_div, inv_mul_eq_div]
  congr 1
  exact (Equiv.sum_comp (monicOfDegLT (K := K) n') (fun F : MonicDegK K n' =>
    walshSign (γ F.1) * (muK F.1 : ℝ))).symm

theorem abs_singleMuWalshCorrK_le_one (γ : K[X] →+ ZMod 2) (n' : ℕ) :
    |singleMuWalshCorrK K n' γ| ≤ 1 := by
  rw [singleMuWalshCorrK_eq_avg_degLT]
  have hGpos : (0 : ℝ) < (Fintype.card (degreeLT K n') : ℝ) := by
    rw [card_degreeLTK, Nat.cast_pow]; exact pow_pos (qK_cast_pos (K := K)) n'
  rw [abs_div, abs_of_pos hGpos, div_le_one hGpos]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun x _ => abs_singleMuWalshIntegrandK_le_one γ n' x)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]))

omit [Fintype K] in
theorem singleMuWalshIntegrandK_eq_zero_of_not_eventS (γ : K[X] →+ ZMod 2) (n' : ℕ) (x : degreeLT K n')
    (hns : ¬ eventS (fun _ : Fin 1 => (0 : K[X])) (monicOfDegLT (K := K) n' x).1) :
    singleMuWalshIntegrandK γ n' x = 0 := by
  unfold eventS at hns; push Not at hns
  obtain ⟨i, hi⟩ := hns; rw [add_zero] at hi
  unfold singleMuWalshIntegrandK
  have h0 : muK (monicOfDegLT (K := K) n' x).1 = 0 := by unfold muK; rw [ite_eq_right hi]
  rw [h0, Int.cast_zero, mul_zero]

private theorem deltaListR_mul {G : Type*} [AddCommGroup G] (us : List G) (f g : G → ℝ) (x : G) :
    deltaListR us (fun z => f z * g z) x = deltaListR us f x * deltaListR us g x := by
  simp_rw [deltaListR_eq_prod_bits]; exact Finset.prod_mul_distrib

omit [Fintype K] in
/-- For `1 ≤ us.length`, the multiplicative difference of a linear Walsh character `walshSign ∘ γ`
is invariant under translation `x ↦ x + v`! -/
theorem deltaListR_walshSign_add (γ : K[X] →+ ZMod 2) (n' : ℕ) (us : List (degreeLT K n'))
    (hus : 1 ≤ us.length) (x v : degreeLT K n') :
    deltaListR us (fun z => walshSign (γ (monicOfDegLT (K := K) n' z).1)) (x + v) =
      deltaListR us (fun z => walshSign (γ (monicOfDegLT (K := K) n' z).1)) x := by
  simp_rw [deltaListR_eq_prod_bits]
  have hpt : ∀ ε : Fin us.length → Bool,
      walshSign (γ (monicOfDegLT (K := K) n' (x + v + bitShiftSum us ε)).1) =
        walshSign (γ (monicOfDegLT (K := K) n' (x + bitShiftSum us ε)).1) * walshSign (γ v.1) := fun ε => by
    rw [show x + v + bitShiftSum us ε = (x + bitShiftSum us ε) + v by abel,
      monicOfDegLT_add, map_add, walshSign_add]
  simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hev : 2 ^ us.length = 2 * 2 ^ (us.length - 1) := by
    have : us.length = (us.length - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  rw [hev, pow_mul, walshSign_sq, one_pow, mul_one]

omit [Fintype K] in
theorem abs_deltaListR_walshSign (γ : K[X] →+ ZMod 2) (n' : ℕ) (us : List (degreeLT K n'))
    (x : degreeLT K n') :
    |deltaListR us (fun z => walshSign (γ (monicOfDegLT (K := K) n' z).1)) x| = 1 := by
  rw [deltaListR_eq_prod_bits, Finset.abs_prod]
  exact Finset.prod_eq_one (fun _ _ => abs_walshSign_eq_one _)

/-! ## Section 2: Pair-Shift `chiMultiPK` Identity & `j = 0` Single-Fibre Bound -/

/-- Exact multiplicative merge for two shifts `{0}` and `{u₀}` (`u₀ ≠ 0`):
`chiMultiPK M {0} P z * chiMultiPK M {0} P (z + splitPairK u₀) = chiMultiPK M {0, u₀} P z`. -/
theorem chiMultiPK_pair_eq_mul (M u₀ P : K[X]) (hu0 : u₀ ≠ 0) (z : K[X] × K[X]) :
    chiMultiPK M {0} P z * chiMultiPK M {0} P (z + splitPairK u₀) = chiMultiPK M {0, u₀} P z := by
  unfold chiMultiPK
  split_ifs with hIrr
  · let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    unfold chiMultiPKaux
    have hp1 : poleCoordK P z ∈ poleSetK P {0} ↔ P ∣ frobNormMapK z := by
      rw [poleCoordK_mem_poleSetK_iff]; simp
    have hp2 : poleCoordK P (z + splitPairK u₀) ∈ poleSetK P {0} ↔ P ∣ frobNormMapK z + u₀ := by
      rw [poleCoordK_mem_poleSetK_iff]; simp [frobNormMapK_add, frobNormMapK_splitPairK]
    have hp12 : poleCoordK P z ∈ poleSetK P {0, u₀} ↔ P ∣ frobNormMapK z ∨ P ∣ frobNormMapK z + u₀ := by
      rw [poleCoordK_mem_poleSetK_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, add_zero]
    by_cases h1 : poleCoordK P z ∈ poleSetK P {0}
    · have h12 : poleCoordK P z ∈ poleSetK P {0, u₀} := hp12.mpr (Or.inl (hp1.mp h1))
      rw [ite_eq_left h1, ite_eq_left h12, zero_mul]
    · by_cases h2 : poleCoordK P (z + splitPairK u₀) ∈ poleSetK P {0}
      · have h12 : poleCoordK P z ∈ poleSetK P {0, u₀} := hp12.mpr (Or.inr (hp2.mp h2))
        rw [ite_eq_left h2, ite_eq_left h12, mul_zero]
      · have h12 : poleCoordK P z ∉ poleSetK P {0, u₀} := fun h => by
          rcases hp12.mp h with ha | hb
          · exact h1 (hp1.mpr ha)
          · exact h2 (hp2.mpr hb)
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h12,
          Finset.sum_singleton, Finset.sum_singleton, Finset.sum_pair hu0.symm,
          ← Char2Chowla.Part1.signZ2_add]
        congr 1; congr 1
        have hs0 : split0K (0 : K[X]) = 0 := by
          have := frobNormMapK_splitPairK (0 : K[X])
          have h0 : splitPairK (0 : K[X]) = (0, 0) :=
            frobNormMapK_injective (by rw [frobNormMapK_splitPairK]; unfold frobNormMapK; simp)
          exact congrArg Prod.fst h0
        have hs1 : split1K (0 : K[X]) = 0 := by
          have h0 : splitPairK (0 : K[X]) = (0, 0) :=
            frobNormMapK_injective (by rw [frobNormMapK_splitPairK]; unfold frobNormMapK; simp)
          exact congrArg Prod.snd h0
        change localPhiSimpleK P M ((z.1 + split0K u₀) + split0K 0) ((z.2 + split1K u₀) + split1K 0) = _
        rw [hs0, hs1, add_zero, add_zero]
  · simp

theorem genLamLinearK_eq_splitPairK (Lam : K[X]) (y₀ : K[X] × K[X]) :
    genLamLinearK Lam y₀ = splitPairK (Lam * frobNormMapK y₀) := by
  apply frobNormMapK_injective
  rw [frobNormMapK_splitPairK]
  have h1 := frobNormMapK_genLamAffineK Lam (0, 0) y₀
  have h2 : genLamAffineK Lam (0, 0) y₀ = genLamLinearK Lam y₀ := by
    unfold genLamAffineK; ext <;> simp
  have h3 : frobNormMapK ((0 : K[X]), (0 : K[X])) = 0 := by unfold frobNormMapK; simp
  rw [h2, h3, add_zero] at h1
  exact h1

theorem chiMultiPK_genLam_pair_eq_mul (Lam : K[X]) (caff : K[X] × K[X]) (M P : K[X])
    (y y₀ : K[X] × K[X]) (hu0 : Lam * frobNormMapK y₀ ≠ 0) :
    chiMultiPK_genLam Lam caff M {0} P y * chiMultiPK_genLam Lam caff M {0} P (y + y₀) =
      chiMultiPK_genLam Lam caff M {0, Lam * frobNormMapK y₀} P y := by
  unfold chiMultiPK_genLam
  rw [genLamAffineK_add, genLamLinearK_eq_splitPairK]
  exact chiMultiPK_pair_eq_mul M (Lam * frobNormMapK y₀) P hu0 (genLamAffineK Lam caff y)

private theorem card_degreeLTK_dvd_le_34 {mW j₀ : ℕ} {P : K[X]}
    (hPm : P.Monic) (hPj0 : j₀ < P.natDegree) (hj0mW : j₀ ≤ mW) :
    ((univ : Finset (degreeLT K mW)).filter (fun w => P ∣ w.1)).card ≤ qK K ^ (mW - j₀) := by
  have h1 := card_degreeLTK_congr_le (K := K) (N := mW) hPm 0
  have heq : (univ : Finset (degreeLT K mW)).filter (fun w => P ∣ w.1) =
      (univ : Finset (degreeLT K mW)).filter (fun w => P ∣ w.1 - 0) := by simp
  rw [heq]
  have hq2 : 2 ≤ qK K := two_le_qK (K := K)
  by_cases hle : P.natDegree ≤ mW
  · have hdiv : qK K ^ mW / qK K ^ P.natDegree = qK K ^ (mW - P.natDegree) := by
      have hmul : qK K ^ mW = qK K ^ P.natDegree * qK K ^ (mW - P.natDegree) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hmul, Nat.mul_div_right _ (Nat.pow_pos qK_pos)]
    have hpow_le : qK K ^ (mW - P.natDegree) ≤ qK K ^ (mW - j₀ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h1le : 1 ≤ qK K ^ (mW - j₀ - 1) := Nat.one_le_pow _ _ qK_pos
    have hmul2 : 2 * qK K ^ (mW - j₀ - 1) ≤ qK K ^ (mW - j₀) := by
      have hsucc : mW - j₀ = (mW - j₀ - 1) + 1 := by omega
      calc 2 * qK K ^ (mW - j₀ - 1) ≤ qK K * qK K ^ (mW - j₀ - 1) := Nat.mul_le_mul_right _ hq2
        _ = qK K ^ ((mW - j₀ - 1) + 1) := by rw [pow_succ, mul_comm]
        _ = qK K ^ (mW - j₀) := by rw [← hsucc]
    omega
  · push Not at hle
    have hdiv0 : qK K ^ mW / qK K ^ P.natDegree = 0 := Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) hle)
    have h1le : 1 ≤ qK K ^ (mW - j₀) := Nat.one_le_pow _ _ qK_pos
    omega

omit [Fintype K] [CharP K 2] in
private theorem sqfull_mul_j0smooth_deg_le_of_div_w {D π : K[X]} {j₀ : ℕ}
    (hDm : D.Monic) (hπm : π.Monic) (hπD : π ∣ D) :
    (sqfullPartK (D /ₘ π)).natDegree + (j0SmoothSqfK j₀ (D /ₘ π)).natDegree ≤
      (sqfullPartK D).natDegree + (j0SmoothSqfK j₀ D).natDegree := by
  have hmul : π * (D /ₘ π) = D := by
    have h1 := Polynomial.modByMonic_add_div D π
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hπm).mpr hπD, zero_add] at h1; exact h1
  have hqm : (D /ₘ π).Monic := by
    rw [Polynomial.Monic]
    have hlc := congrArg Polynomial.leadingCoeff hmul
    rw [Polynomial.leadingCoeff_mul, hπm.leadingCoeff, one_mul, hDm.leadingCoeff] at hlc; exact hlc
  set A := sqfullPartK (D /ₘ π) * j0SmoothSqfK j₀ (D /ₘ π)
  set B := sqfullPartK D * j0SmoothSqfK j₀ D
  have hAm : A.Monic := (sqfullPartK_monic _).mul (j0SmoothSqfK_monic j₀ _)
  have hBm : B.Monic := (sqfullPartK_monic _).mul (j0SmoothSqfK_monic j₀ _)
  have hAB : A ∣ B := by
    rw [monic_eq_prod_irredSuppK hAm]
    refine Finset.prod_dvd_of_coprime ?_ (fun P hP => ?_)
    · intro P hP Q hQ hne
      exact ((irreducible_of_mem_irredSuppK hP).coprime_iff_not_dvd.mpr (fun hd =>
        hne (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hP) (monic_of_mem_irredSuppK hQ)
          (prime_of_mem_irredSuppK hP) (prime_of_mem_irredSuppK hQ) hd))).pow_left.pow_right
    · have hPm := monic_of_mem_irredSuppK hP
      have hPi := irreducible_of_mem_irredSuppK hP
      have hPr := prime_of_mem_irredSuppK hP
      have hPA : P ∣ A := ((mem_irredSuppK_iff hAm.ne_zero).mp hP).2.2
      have hAq : A ∣ D /ₘ π := by
        have h1 : j0SmoothSqfK j₀ (D /ₘ π) ∣ sqfreePartK (D /ₘ π) := by
          unfold j0SmoothSqfK
          rw [prod_monic_primes_dvd_iff_K
            (fun Q hQ => monic_of_mem_irredSuppK (Finset.mem_filter.mp hQ).1)
            (fun Q hQ => prime_of_mem_irredSuppK (Finset.mem_filter.mp hQ).1)]
          intro Q hQ
          exact ((mem_irredSuppK_iff (sqfreePartK_monic _).ne_zero).mp (Finset.mem_filter.mp hQ).1).2.2
        have h2 : sqfullPartK (D /ₘ π) * j0SmoothSqfK j₀ (D /ₘ π) ∣
            sqfullPartK (D /ₘ π) * sqfreePartK (D /ₘ π) := mul_dvd_mul_left _ h1
        rw [mul_comm (sqfullPartK (D /ₘ π)) (sqfreePartK (D /ₘ π)),
          ← monic_eq_sqfreePartK_mul_sqfullPartK hqm] at h2
        exact h2
      have hmA_le : multK A P ≤ multK (D /ₘ π) P :=
        (pow_dvd_iff_multK_le hPm hPr hqm.ne_zero _).mp
          (dvd_trans ((pow_dvd_iff_multK_le hPm hPr hAm.ne_zero _).mpr (le_refl _)) hAq)
      have hm_le : multK (D /ₘ π) P ≤ multK D P := by
        conv_rhs => rw [← hmul]
        rw [multK_mul hπm.ne_zero hqm.ne_zero]; omega
      have hP_in_D : P ∈ irredSuppK D :=
        (mem_irredSuppK_iff hDm.ne_zero).mpr ⟨hPm, hPi, dvd_trans (dvd_trans hPA hAq) ⟨π, by rw [mul_comm, hmul]⟩⟩
      by_cases h2D : 2 ≤ multK D P
      · have hPsq : P ^ multK D P ∣ sqfullPartK D :=
          Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hP_in_D, h2D⟩)
        exact dvd_trans (pow_dvd_pow P (hmA_le.trans hm_le)) (dvd_mul_of_dvd_left hPsq _)
      · have hmD1 : multK D P = 1 := by have := multK_pos_of_mem_irredSuppK hP_in_D; omega
        have hmA1 : multK A P = 1 := by have := multK_pos_of_mem_irredSuppK hP; omega
        have hnd_sqf : ¬ (P ∣ sqfullPartK (D /ₘ π)) := by
          intro hdsq
          have h2q : 2 ≤ multK (D /ₘ π) P := by
            unfold sqfullPartK at hdsq
            have hex : ∃ Q ∈ (irredSuppK (D /ₘ π)).filter (fun Q => 2 ≤ multK (D /ₘ π) Q),
                P ∣ Q ^ multK (D /ₘ π) Q := by
              by_contra hall; push Not at hall
              exact hPr.not_isUnit ((IsCoprime.prod_right (fun Q hQ =>
                hPi.coprime_iff_not_dvd.mpr (hall Q hQ))).isUnit_of_dvd' dvd_rfl hdsq)
            obtain ⟨Q, hQ, hPQ⟩ := hex
            have heq := monic_prime_dvd_prime_eq hPm (monic_of_mem_irredSuppK (Finset.mem_filter.mp hQ).1)
              hPr (prime_of_mem_irredSuppK (Finset.mem_filter.mp hQ).1) (hPr.dvd_of_dvd_pow hPQ)
            rw [heq]; exact (Finset.mem_filter.mp hQ).2
          omega
        have hPsm : P ∣ j0SmoothSqfK j₀ (D /ₘ π) := (hPr.dvd_or_dvd hPA).resolve_left hnd_sqf
        have hPdeg : P.natDegree ≤ j₀ := by
          unfold j0SmoothSqfK at hPsm
          have hex : ∃ Q ∈ (irredSuppK (sqfreePartK (D /ₘ π))).filter (fun Q => Q.natDegree ≤ j₀), P ∣ Q := by
            by_contra hall; push Not at hall
            exact hPr.not_isUnit ((IsCoprime.prod_right (fun Q hQ =>
              hPi.coprime_iff_not_dvd.mpr (hall Q hQ))).isUnit_of_dvd' dvd_rfl hPsm)
          obtain ⟨Q, hQ, hPQ⟩ := hex
          have heq := monic_prime_dvd_prime_eq hPm (monic_of_mem_irredSuppK (Finset.mem_filter.mp hQ).1)
            hPr (prime_of_mem_irredSuppK (Finset.mem_filter.mp hQ).1) hPQ
          rw [heq]; exact (Finset.mem_filter.mp hQ).2
        have hPmemB : P ∈ (irredSuppK (sqfreePartK D)).filter (fun Q => Q.natDegree ≤ j₀) :=
          Finset.mem_filter.mpr ⟨mem_irredSuppK_sqfreePartK.mpr ⟨hP_in_D, hmD1⟩, hPdeg⟩
        rw [hmA1, pow_one]
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hPmemB) _
  have hdeg := Polynomial.natDegree_le_of_dvd hAB hBm.ne_zero
  dsimp only [A, B] at hdeg
  rw [Polynomial.natDegree_mul (sqfullPartK_monic _).ne_zero (j0SmoothSqfK_monic j₀ _).ne_zero,
    Polynomial.natDegree_mul (sqfullPartK_monic _).ne_zero (j0SmoothSqfK_monic j₀ _).ne_zero] at hdeg
  exact hdeg

set_option maxHeartbeats 800000 in
/-- **2-Shift Single-Fibre Bound (`j = 0`, `L := 2`)**:
For a good `F : MonicDegK K n'` under `π0` and any `W₀ : degreeLT K mW` with `W₀ ≠ 0` and
`∀ P ∈ irredSuppK (sqfreePartK M), j₀ < P.natDegree → ¬ (P ∣ W₀)`,
`|(1 / q^{mW}) * ∑ W, μ(F + π₀ W²) μ(F + π₀ (W + W₀)²)| ≤ vdcPowConst 4 2 2 / mW^{A0}`! -/
theorem good_fibre_walsh_j0_le {n' r₀ dD mW hstar j₀ D₀ Wstar y_min A0 E_A : ℕ}
    (hodd : n' + r₀ = 2 * dD + 1) (hmW : dD + mW = n') (hmW48 : 48 ≤ mW)
    (_hj01 : 1 ≤ j₀) (hr0j0 : r₀ ≤ j₀)
    (hDrem_lo : (mW + 1) / 2 + hstar + D₀ + 1 ≤ mW)
    (hslack : 2 * dD + 6 * j₀ < 3 * mW)
    (hj0_qtr : j₀ ≤ mW / 4)
    (hWstar : r₀ + j₀ ≤ Wstar) (hymin : y_min ≤ mW / 2 - j₀) (hymin_hi : y_min ≤ mW - j₀)
    (hRdeg_bd : r₀ + (hstar + D₀) ≤ mW / 2)
    (hpack_bd : 2 * dD < 5 * (mW - j₀ + 1))
    (hdD_le : dD ≤ 2 * mW)
    (hE_thresh : vdcExpThreshold 4 A0 ≤ E_A)
    (hB2_gap : 240 ≤ j₀)
    (hj0_m : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)))
    (hR_m : (qK K : ℝ) ^ (-((mW - 2 * (r₀ + (hstar + D₀)) : ℕ) : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)))
    (hmW16_m : (qK K : ℝ) ^ (-((mW / 16 : ℕ) : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)))
    (π0 : K[X]) (hπm : π0.Monic) (hπi : Irreducible π0) (hπd : π0.natDegree = r₀)
    (F : MonicDegK K n')
    (hgood : ¬ isAxisBadK π0 (fun _ : Fin 1 => (0 : K[X])) hstar j₀ D₀ Wstar y_min F.1)
    (W₀ : degreeLT K mW) (hW0_ne : W₀.1 ≠ 0)
    (hW0_cop : ∀ P ∈ (irredSuppK (axisD π0 F.1)).filter (fun P => j₀ < P.natDegree), ¬ (P ∣ W₀.1)) :
    |(1 / (qK K : ℝ) ^ mW) *
      ∑ W : degreeLT K mW, ((muK (F.1 + π0 * W.1 ^ 2) * muK (F.1 + π0 * (W.1 + W₀.1) ^ 2) : ℤ) : ℝ)| ≤
      vdcPowConst 4 2 2 / (mW : ℝ) ^ A0 := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K))
  set D := axisD π0 F.1
  set E := axisE π0 F.1
  have hDE : D.Monic ∧ D.natDegree = dD ∧ E.natDegree ≤ dD := by
    have hmul : (π0 * F.1).natDegree = 2 * dD + 1 := by
      rw [Polynomial.natDegree_mul hπm.ne_zero F.2.1.ne_zero, hπd, F.2.2]; omega
    exact axisD_monic_and_deg_of_odd_prod hπm F.2.1 hmul
  have hg : (sqfullPartK D).natDegree ≤ hstar ∧ (j0SmoothSqfK j₀ D).natDegree ≤ D₀ ∧
      ¬ isRoughEventK Wstar y_min D := by
    unfold isAxisBadK at hgood; push Not at hgood
    have h0 := hgood 0; simp only [add_zero] at h0; exact h0
  set M := if π0 ∣ D then D /ₘ π0 else D
  set Lam := if π0 ∣ D then (1 : K[X]) else π0
  set caff := if π0 ∣ D then splitPairK (E /ₘ π0) else splitPairK E
  set eps : ℤ := if π0 ∣ D then -(oddInfSignK K (mW - 1)) else -(oddInfSignK K dD)
  set ind : (K[X] × K[X]) → ℤ := fun y =>
    if π0 ∣ D then case2IndicatorK π0 (E /ₘ π0) (D /ₘ π0) (frobNormMapK y) else 1
  have hLam_m : Lam.Monic := by dsimp only [Lam]; split_ifs; exact Polynomial.monic_one; exact hπm
  have hM_props : M.Monic ∧ M ∣ D ∧ mW - 1 ≤ M.natDegree ∧ M.natDegree ≤ dD ∧
      (sqfullPartK M).natDegree + (j0SmoothSqfK j₀ M).natDegree ≤ hstar + D₀ := by
    dsimp only [M]; split_ifs with hπD
    · have hmul : π0 * (D /ₘ π0) = D := by
        have h1 := Polynomial.modByMonic_add_div D π0
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hπm).mpr hπD, zero_add] at h1; exact h1
      have hqm : (D /ₘ π0).Monic := by
        rw [Polynomial.Monic]
        have hlc := congrArg Polynomial.leadingCoeff hmul
        rw [Polynomial.leadingCoeff_mul, hπm.leadingCoeff, one_mul, hDE.1.leadingCoeff] at hlc; exact hlc
      have hqd : (D /ₘ π0).natDegree = mW - 1 := by
        have hd := congrArg Polynomial.natDegree hmul
        rw [Polynomial.natDegree_mul hπm.ne_zero hqm.ne_zero, hπd, hDE.2.1] at hd; omega
      have hsum := sqfull_mul_j0smooth_deg_le_of_div_w (j₀ := j₀) hDE.1 hπm hπD
      exact ⟨hqm, ⟨π0, by rw [mul_comm, hmul]⟩, by omega, by omega, by omega⟩
    · exact ⟨hDE.1, dvd_rfl, by omega, by omega, by omega⟩
  set α := (mW + 1) / 2
  set β := mW / 2
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hαβ : α + β = mW := by dsimp only [α, β]; omega
  have hmu_fact : ∀ y : K[X] × K[X], y ∈ subBoxK α β 0 →
      muK (F.1 + π0 * (frobNormMapK y) ^ 2) =
        (eps * ind y * chiSingleHcanK M 0 (genLamAffineK Lam caff y)) *
          ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK_genLam Lam caff M {0} P y := by
    intro y hy
    have hWmem : frobNormMapK y ∈ degreeLT K mW := by
      have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal y).mp hy; rwa [hαβ] at this
    have hWdeg : (frobNormMapK y).natDegree ≤ mW - 1 := by
      by_cases h0 : frobNormMapK y = 0
      · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
      · have := natDegree_lt_of_mem_degreeLTK hWmem h0; omega
    dsimp only [M, Lam, caff, eps, ind]; split_ifs with hπD
    · rw [muK_axis_case2 hπm hπi hπD (frobNormMapK y)]
      have hEmul : π0 * (E /ₘ π0) = E := by
        have h1 := Polynomial.modByMonic_add_div E π0
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hπm).mpr (axis_case2_dvd_E hπi hπD), zero_add] at h1; exact h1
      have hEdeg : (E /ₘ π0).natDegree ≤ mW - 1 := by
        by_cases h0 : E /ₘ π0 = 0
        · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
        · have hd := congrArg Polynomial.natDegree hEmul
          rw [Polynomial.natDegree_mul hπm.ne_zero h0, hπd] at hd; omega
      have hGeq : E /ₘ π0 + frobNormMapK y = frobNormMapK (genLamAffineK 1 (splitPairK (E /ₘ π0)) y) + 0 := by
        rw [add_zero]; exact axis_case2_frobNorm_eq π0 F.1 y
      have hGdeg : (frobNormMapK (genLamAffineK 1 (splitPairK (E /ₘ π0)) y) + 0).natDegree ≤ mW - 1 := by
        rw [← hGeq]; exact (Polynomial.natDegree_add_le _ _).trans (max_le hEdeg hWdeg)
      have hDmul : π0 * (D /ₘ π0) = D := by
        have h1 := Polynomial.modByMonic_add_div D π0
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hπm).mpr hπD, zero_add] at h1; exact h1
      have hDm' : (D /ₘ π0).Monic := by
        rw [Polynomial.Monic]
        have hlc := congrArg Polynomial.leadingCoeff hDmul
        rw [Polynomial.leadingCoeff_mul, hπm.leadingCoeff, one_mul, hDE.1.leadingCoeff] at hlc; exact hlc
      have hDd' : (D /ₘ π0).natDegree = mW - 1 := by
        have hd := congrArg Polynomial.natDegree hDmul
        rw [Polynomial.natDegree_mul hπm.ne_zero hDm'.ne_zero, hπd, hDE.2.1] at hd; omega
      rw [hGeq]
      have hcrt := single_crt_split_of_sign_K (M := D /ₘ π0) (u := 0) hDm'
        (genLamAffineK 1 (splitPairK (E /ₘ π0)) y) (oddInfSignK K (mW - 1))
        (fun W hcop hW => muK_frob_single_odd (by omega) hGdeg hDm' hDd' hcop hW)
      rw [hcrt]; unfold chiMultiPK_genLam; ring
    · rw [muK_axis_case1 hπi hπD (frobNormMapK y)]
      have hGeq : E + π0 * frobNormMapK y = frobNormMapK (genLamAffineK π0 (splitPairK E) y) + 0 := by
        rw [add_zero]; exact axis_case1_frobNorm_eq π0 F.1 y
      have hπWdeg : (π0 * frobNormMapK y).natDegree ≤ dD :=
        Polynomial.natDegree_mul_le.trans (by rw [hπd]; omega)
      have hGdeg : (frobNormMapK (genLamAffineK π0 (splitPairK E) y) + 0).natDegree ≤ dD := by
        rw [← hGeq]; exact (Polynomial.natDegree_add_le _ _).trans (max_le hDE.2.2 hπWdeg)
      rw [hGeq]
      have hcrt := single_crt_split_of_sign_K (M := D) (u := 0) hDE.1
        (genLamAffineK π0 (splitPairK E) y) (oddInfSignK K dD)
        (fun W hcop hW => muK_frob_single_odd (by omega) hGdeg hDE.1 hDE.2.1 hcop hW)
      rw [hcrt]; unfold chiMultiPK_genLam; ring
  set S_lg := (irredSuppK (sqfreePartK M)).filter (fun P => j₀ < P.natDegree)
  set S_sm := (irredSuppK (sqfreePartK M)).filter (fun P => P.natDegree ≤ j₀)
  have hSlg_deg_le : ∀ P ∈ S_lg, P.natDegree ≤ mW - j₀ := by
    intro P hP; by_contra hgt; push Not at hgt
    have hPm := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
    have hPi := irreducible_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
    have hPD : P ∣ D := dvd_trans (dvd_trans ((mem_irredSuppK_iff (sqfreePartK_monic _).ne_zero).mp
      (Finset.mem_filter.mp hP).1).2.2 ⟨sqfullPartK M, monic_eq_sqfreePartK_mul_sqfullPartK hM_props.1⟩) hM_props.2.1
    set A_r := D /ₘ P
    have hPA : P * A_r = D := by
      have h1 := Polynomial.modByMonic_add_div D P
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hPD, zero_add] at h1; exact h1
    have hAm : A_r.Monic := by
      rw [Polynomial.Monic]
      have hlc := congrArg Polynomial.leadingCoeff hPA
      rw [Polynomial.leadingCoeff_mul, hPm.leadingCoeff, one_mul, hDE.1.leadingCoeff] at hlc; exact hlc
    have hAD : A_r ∣ D := ⟨P, by rw [mul_comm, hPA]⟩
    have hAdeg : A_r.natDegree ≤ Wstar := by
      have hd := congrArg Polynomial.natDegree hPA
      rw [Polynomial.natDegree_mul hPm.ne_zero hAm.ne_zero, hDE.2.1] at hd; omega
    have hdivA : D /ₘ A_r = P := by
      have h1 := Polynomial.modByMonic_add_div D A_r
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hAm).mpr hAD, zero_add] at h1
      exact mul_left_cancel₀ hAm.ne_zero (by rw [h1, mul_comm, hPA])
    exact hg.2.2 ⟨A_r, hAm, hAD, hAdeg, fun Q hQ => by
      rw [hdivA] at hQ
      have hQP := monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hQ) hPm
        (prime_of_mem_irredSuppK hQ) (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi)
        ((mem_irredSuppK_iff hPm.ne_zero).mp hQ).2.2
      rw [hQP]; omega⟩
  set Drem := ∏ P ∈ S_lg, P
  have hDrem_m : Drem.Monic := Polynomial.monic_prod_of_monic _ _ (fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
  have hDrem_dvdM : Drem ∣ sqfreePartK M := by
    dsimp only [Drem]
    rw [prod_monic_primes_dvd_iff_K
      (fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      (fun P hP => prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)]
    intro P hP; exact ((mem_irredSuppK_iff (sqfreePartK_monic _).ne_zero).mp (Finset.mem_filter.mp hP).1).2.2
  have hDrem_sqf : Squarefree Drem := (sqfreePartK_squarefree M).squarefree_of_dvd hDrem_dvdM
  have hDrem_dvdD : Drem ∣ D :=
    dvd_trans (dvd_trans hDrem_dvdM ⟨sqfullPartK M, monic_eq_sqfreePartK_mul_sqfullPartK hM_props.1⟩) hM_props.2.1
  have hDrem_supp : irredSuppK Drem = S_lg :=
    irredSuppK_prod_monic_primes _ (fun P hP =>
      ⟨monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1, prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1⟩)
  have hDrem_deg : (mW + 1) / 2 ≤ Drem.natDegree := by
    have hsplit : sqfreePartK M = j0SmoothSqfK j₀ M * Drem := by
      have heq := eq_prod_irredSuppK_of_monic_sqf (sqfreePartK_monic M) (sqfreePartK_squarefree M)
      conv_lhs => rw [heq]
      rw [← Finset.prod_filter_mul_prod_filter_not (irredSuppK (sqfreePartK M)) (fun P => P.natDegree ≤ j₀)]
      congr 1; exact Finset.prod_congr (by ext P; simp [S_lg, not_le]) (fun _ _ => rfl)
    have hM_eq := monic_eq_sqfreePartK_mul_sqfullPartK hM_props.1
    rw [hsplit] at hM_eq
    have hsm_m := j0SmoothSqfK_monic j₀ M
    have hd := congrArg Polynomial.natDegree hM_eq
    rw [Polynomial.natDegree_mul (hsm_m.mul hDrem_m).ne_zero (sqfullPartK_monic _).ne_zero,
      Polynomial.natDegree_mul hsm_m.ne_zero hDrem_m.ne_zero] at hd
    omega
  have hnotRough : ¬ isRoughEventK Wstar (mW / 2 - j₀) D := fun ⟨A, hAm, hAD, hAd, hAr⟩ =>
    hg.2.2 ⟨A, hAm, hAD, hAd, fun P hP => le_trans hymin (hAr P hP)⟩
  obtain ⟨Qstar, hQmon, hQsqf, hQdvd, hQlo, hQhi, hQ3⟩ := exists_three_case_target_of_not_rough
    hDE.1 hDrem_m hDrem_sqf hDrem_dvdD
    (fun P hP => by rw [hDrem_supp] at hP; exact (Finset.mem_filter.mp hP).2)
    hDrem_deg (by rw [hDE.2.1]; exact hslack) hj0_qtr (by omega)
    (by rw [hDE.2.1]; omega) hnotRough
  have hQsub : irredSuppK Qstar ⊆ S_lg := by
    intro P hP; rw [← hDrem_supp]
    exact (mem_irredSuppK_iff hDrem_m.ne_zero).mpr
      ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP,
        dvd_trans ((mem_irredSuppK_iff hQmon.ne_zero).mp hP).2.2 hQdvd⟩
  set U_lg := S_lg \ irredSuppK Qstar
  have hUlg_mon : ∀ P ∈ U_lg.toList, P.Monic := fun P hP =>
    monic_of_mem_irredSuppK (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hP)).1).1
  have hUlg_pr : ∀ P ∈ U_lg.toList, Prime P := fun P hP =>
    prime_of_mem_irredSuppK (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hP)).1).1
  have hUlg_cap : ∀ P ∈ U_lg.toList, P.natDegree ≤ mW - j₀ := fun P hP =>
    hSlg_deg_le P (Finset.mem_sdiff.mp (Finset.mem_toList.mp hP)).1
  have hUlg_deg_sum : (U_lg.toList.map Polynomial.natDegree).sum ≤ dD := by
    have hsum1 : (U_lg.toList.map Polynomial.natDegree).sum = ∑ P ∈ U_lg, P.natDegree := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [hsum1]
    have hle := Polynomial.natDegree_le_of_dvd hDrem_dvdD hDE.1.ne_zero
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1),
      hDE.2.1] at hle
    exact (Finset.sum_le_sum_of_subset Finset.sdiff_subset).trans hle
  set Bs := greedyBinPackK (mW - j₀) U_lg.toList
  have hBs_len : Bs.length ≤ 4 := by
    have hpack' : 2 * (U_lg.toList.map Polynomial.natDegree).sum < (2 * 2 + 1) * (mW - j₀ + 1) := by omega
    have h1 := card_greedyBinPackK_le_two_mul_s (W := mW - j₀) (s := 2) (by omega) hUlg_mon hpack'
    dsimp only [Bs]; omega
  set R := π0 * sqfullPartK M * j0SmoothSqfK j₀ M
  have hRm : R.Monic := (hπm.mul (sqfullPartK_monic _)).mul (j0SmoothSqfK_monic j₀ _)
  have hRdeg : R.natDegree ≤ r₀ + (hstar + D₀) := by
    dsimp only [R]
    rw [Polynomial.natDegree_mul (hπm.mul (sqfullPartK_monic _)).ne_zero (j0SmoothSqfK_monic j₀ _).ne_zero,
      Polynomial.natDegree_mul hπm.ne_zero (sqfullPartK_monic _).ne_zero, hπd]
    omega
  have hcopRQ : IsCoprime R Qstar := by
    rw [eq_prod_irredSuppK_of_monic_sqf hQmon hQsqf]
    refine IsCoprime.prod_right (fun Q hQ => ?_)
    have hQm := monic_of_mem_irredSuppK hQ; have hQi := irreducible_of_mem_irredSuppK hQ
    have hQlg := hQsub hQ; have hQj0 := (Finset.mem_filter.mp hQlg).2
    have hcop1 : IsCoprime π0 Q := (hQi.coprime_iff_not_dvd.mpr (fun hd => by
      have := Polynomial.natDegree_le_of_dvd hd hπm.ne_zero; rw [hπd] at this; omega)).symm
    have hcop2 : IsCoprime (sqfullPartK M) Q := (hQi.coprime_iff_not_dvd.mpr (fun hd => by
      have hQ1 : multK M Q = 1 := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hQlg).1).2
      have hQpr := prime_of_mem_irredSuppK hQ
      have hQ2 : 2 ≤ multK M Q := by
        unfold sqfullPartK at hd
        have hex : ∃ P ∈ (irredSuppK M).filter (fun P => 2 ≤ multK M P), Q ∣ P ^ multK M P := by
          by_contra hall; push Not at hall
          exact hQpr.not_isUnit ((IsCoprime.prod_right (fun P hP => hQi.coprime_iff_not_dvd.mpr (hall P hP))).isUnit_of_dvd' dvd_rfl hd)
        obtain ⟨P, hP, hQP⟩ := hex
        have heq := monic_prime_dvd_prime_eq hQm (monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
          hQpr (prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1) (hQpr.dvd_of_dvd_pow hQP)
        rw [heq]; exact (Finset.mem_filter.mp hP).2
      omega)).symm
    have hcop3 : IsCoprime (j0SmoothSqfK j₀ M) Q := IsCoprime.prod_left (fun P hP =>
      (hQi.coprime_iff_not_dvd.mpr (fun hd => by
        have hPm := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
        have := Polynomial.natDegree_le_of_dvd hd hPm.ne_zero
        have := (Finset.mem_filter.mp hP).2; omega)).symm)
    exact (hcop1.mul_left hcop2).mul_left hcop3
  set y₀ := splitPairK W₀.1
  set u₀ := Lam * W₀.1
  have hu0_ne : u₀ ≠ 0 := mul_ne_zero hLam_m.ne_zero hW0_ne
  have hu0_eq : Lam * frobNormMapK y₀ = u₀ := by dsimp only [y₀, u₀]; rw [frobNormMapK_splitPairK]
  let fR1 : (K[X] × K[X]) → ℤ := fun y =>
    eps * ind y * chiSingleHcanK M 0 (genLamAffineK Lam caff y) *
      ∏ P ∈ S_sm, chiMultiPK_genLam Lam caff M {0} P y
  let fR : (K[X] × K[X]) → ℤ := fun y => fR1 y * fR1 (y + y₀)
  have hfR1_abs : ∀ y, |fR1 y| ≤ 1 := fun y => by
    dsimp only [fR1]; rw [abs_mul, abs_mul, abs_mul]
    have h1 : |eps| ≤ 1 := by dsimp only [eps]; split_ifs <;> rw [abs_neg, abs_oddInfSignK]
    have h2 : |ind y| ≤ 1 := by dsimp only [ind]; split_ifs; exact abs_case2IndicatorK_le_one _ _ _ _; norm_num
    have h3 : |chiSingleHcanK M 0 (genLamAffineK Lam caff y)| ≤ 1 := abs_chiSingleHcanK_le_one _ _ _
    have h4 : |∏ P ∈ S_sm, chiMultiPK_genLam Lam caff M {0} P y| ≤ 1 := by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun P _ => abs_chiMultiPK_genLam_le_one _ _ _ _ _ _)).trans_eq Finset.prod_const_one
    have ha : |eps| * |ind y| ≤ 1 := (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have hb : |eps| * |ind y| * |chiSingleHcanK M 0 (genLamAffineK Lam caff y)| ≤ 1 :=
      (mul_le_mul ha h3 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    exact (mul_le_mul hb h4 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hfR1_inv : ∀ y t₁ t₂, fR1 (y.1 + R * t₁, y.2 + R * t₂) = fR1 y := fun y t₁ t₂ => by
    dsimp only [fR1]
    have hπR : π0 ∣ R := dvd_mul_of_dvd_left (dvd_mul_right π0 _) _
    have hsqR : sqfullPartK M ∣ R := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hsmR : j0SmoothSqfK j₀ M ∣ R := dvd_mul_left _ _
    have hind_eq : ind (y.1 + R * t₁, y.2 + R * t₂) = ind y := by
      dsimp only [ind]; split_ifs
      · have hfn : frobNormMapK (y.1 + R * t₁, y.2 + R * t₂) =
            frobNormMapK y + R ^ 2 * frobNormMapK (t₁, t₂) := by
          unfold frobNormMapK; rw [CharTwo.add_sq, CharTwo.add_sq]; ring
        rw [hfn]; obtain ⟨qR, hqR⟩ := hπR
        rw [show R ^ 2 * frobNormMapK (t₁, t₂) = π0 * (π0 * qR ^ 2 * frobNormMapK (t₁, t₂)) by rw [hqR]; ring]
        exact case2IndicatorK_periodic _ _ _ _ _
      · rfl
    have hchiH_eq : chiSingleHcanK M 0 (genLamAffineK Lam caff (y.1 + R * t₁, y.2 + R * t₂)) =
        chiSingleHcanK M 0 (genLamAffineK Lam caff y) := by
      have hyadd : (y.1 + R * t₁, y.2 + R * t₂) = y + (R * (t₁, t₂).1, R * (t₁, t₂).2) := rfl
      rw [hyadd, genLamAffineK_add, genLamLinearK_smul Lam R (t₁, t₂)]
      exact chiSingleHcanK_periodic hsqR _ _ (dvd_mul_right R _) (dvd_mul_right R _)
    have hsm_eq : (∏ P ∈ S_sm, chiMultiPK_genLam Lam caff M {0} P (y.1 + R * t₁, y.2 + R * t₂)) =
        ∏ P ∈ S_sm, chiMultiPK_genLam Lam caff M {0} P y := by
      refine Finset.prod_congr rfl (fun P hP => ?_)
      have hPm := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
      have hPR : P ∣ R := dvd_trans (Finset.dvd_prod_of_mem _ hP) hsmR
      rw [chiMultiPK_genLam_modByMonic _ _ _ _ hPm (y.1 + R * t₁, y.2 + R * t₂),
        chiMultiPK_genLam_modByMonic _ _ _ _ hPm y]
      have h1 : (y.1 + R * t₁) %ₘ P = y.1 %ₘ P :=
        modByMonic_eq_of_dvd_sub_K hPm (by rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_left hPR t₁)
      have h2 : (y.2 + R * t₂) %ₘ P = y.2 %ₘ P :=
        modByMonic_eq_of_dvd_sub_K hPm (by rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_left hPR t₂)
      rw [h1, h2]
    rw [hind_eq, hchiH_eq, hsm_eq]
  have hfR_abs : ∀ y, |fR y| ≤ 1 := fun y => by
    dsimp only [fR]; rw [abs_mul]
    exact (mul_le_mul (hfR1_abs y) (hfR1_abs (y + y₀)) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hfR_inv : ∀ y t₁ t₂, fR (y.1 + R * t₁, y.2 + R * t₂) = fR y := fun y t₁ t₂ => by
    dsimp only [fR]
    have h2 : ((y.1 + R * t₁, y.2 + R * t₂) + y₀) = ((y + y₀).1 + R * t₁, (y + y₀).2 + R * t₂) :=
      Prod.ext (by change y.1 + R * t₁ + y₀.1 = (y.1 + y₀.1) + R * t₁; ring)
        (by change y.2 + R * t₂ + y₀.2 = (y.2 + y₀.2) + R * t₂; ring)
    rw [h2, hfR1_inv y t₁ t₂, hfR1_inv (y + y₀) t₁ t₂]
  have hnd_Lam : ∀ P ∈ S_lg, ¬ (P ∣ Lam) := fun P hP => by
    have hPgt := (Finset.mem_filter.mp hP).2
    dsimp only [Lam]; split_ifs
    · exact (irreducible_of_mem_irredSuppK (Finset.mem_filter.mp hP).1).not_isUnit ∘ isUnit_of_dvd_one
    · intro hd; have := Polynomial.natDegree_le_of_dvd hd hπm.ne_zero; rw [hπd] at this; omega
  let data : GenLamFibreSplitDataK K :=
    { α := α
      β := β
      hbal := hbal
      x₀ := 0
      L := 2
      t := Bs.length
      j₀ := j₀
      R := R
      B := fun idx => Bs[idx]
      Qstar := Qstar
      fR := fR
      compLam := fun _ => Lam
      compCaff := fun _ => caff
      compM := fun _ => M
      compU := fun _ => {0, u₀}
      hRm := hRm
      hRdegA := by dsimp only [α]; omega
      hRdegB := by dsimp only [β]; omega
      hfR_abs := hfR_abs
      hfR_inv := hfR_inv
      hBm := fun idx => greedyBinPackK_monic hUlg_mon Bs[idx] (List.getElem_mem idx.2)
      hBdeg := fun idx => by have := greedyBinPackK_cap hUlg_mon hUlg_cap Bs[idx] (List.getElem_mem idx.2); omega
      hQmon := hQmon
      hQsqf := hQsqf
      hQdegA := by dsimp only [α]; omega
      hQdegB := by dsimp only [β]; omega
      hQdeg_lt := by omega
      hQdeg1 := by omega
      hcopRQ := hcopRQ
      hcopBQ := fun idx => greedyBinPackK_isCoprime_of_all (W := mW - j₀) (Q := Qstar) (fun P hP => by
        have hPnd : P ∉ irredSuppK Qstar := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hP)).2
        have hPm := hUlg_mon P hP; have hPr := hUlg_pr P hP
        exact hPr.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
          hPnd ((mem_irredSuppK_iff hQmon.ne_zero).mpr ⟨hPm, hPr.irreducible, hd⟩))) Bs[idx] (List.getElem_mem idx.2)
      hQ_lam := fun P hP => hnd_Lam P (hQsub hP)
      hB_lam := fun idx P hP => hnd_Lam P (Finset.mem_sdiff.mp (Finset.mem_toList.mp
        (greedyBinPackK_irredSuppK_subset hUlg_mon hUlg_pr Bs[idx] (List.getElem_mem idx.2) P hP))).1
      hQ_good := fun P hP => by
        have hPlg := hQsub hP
        have hPm := monic_of_mem_irredSuppK hP
        have hPi := irreducible_of_mem_irredSuppK hP
        have hPr := prime_of_mem_irredSuppK hP
        have hsq := mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPlg).1
        have hPD : P ∈ (irredSuppK D).filter (fun Q => j₀ < Q.natDegree) :=
          Finset.mem_filter.mpr ⟨(mem_irredSuppK_iff hDE.1.ne_zero).mpr ⟨hPm, hPi,
            dvd_trans ((mem_irredSuppK_iff hM_props.1.ne_zero).mp hsq.1).2.2 hM_props.2.1⟩,
            (Finset.mem_filter.mp hPlg).2⟩
        have hnd_u0 : ¬ (P ∣ u₀) := fun hd => by
          rcases hPr.dvd_or_dvd hd with hL | hW
          · exact hnd_Lam P hPlg hL
          · exact hW0_cop P hPD hW
        refine ⟨((mem_irredSuppK_iff hM_props.1.ne_zero).mp hsq.1).2.2, ?_,
          (Finset.mem_filter.mp hPlg).2, ⟨0, by simp⟩, Finset.card_le_two, fun u₁ hu₁ u₂ hu₂ hne => ?_⟩
        · intro h2; have := (pow_dvd_iff_multK_le hPm hPr hM_props.1.ne_zero 2).mp h2; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
          rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl
          · exact absurd rfl hne
          · rwa [zero_add]
          · rwa [add_zero]
          · exact absurd rfl hne
      hB_U := fun _ _ _ => Finset.card_le_two }
  have hsum_eq : (∑ W : degreeLT K mW, ((muK (F.1 + π0 * W.1 ^ 2) * muK (F.1 + π0 * (W.1 + W₀.1) ^ 2) : ℤ) : ℝ)) =
      (subBoxSumK_genLam data : ℝ) := by
    have hbij : (∑ W : degreeLT K mW, ((muK (F.1 + π0 * W.1 ^ 2) * muK (F.1 + π0 * (W.1 + W₀.1) ^ 2) : ℤ) : ℝ)) =
        ∑ y ∈ subBoxK data.α data.β data.x₀,
          ((data.fR y *
            (∏ idx : Fin data.t, chiProdK_genLam data.compLam data.compCaff data.compM data.compU (data.B idx) y) *
            chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar y : ℤ) : ℝ) := by
      refine Finset.sum_bij (fun W _ => splitPairK W.1)
        (fun W _ => (mem_subBoxK_zero_iff_frobNormMapK_mem hbal (splitPairK W.1)).mpr
          (by rw [frobNormMapK_splitPairK, hαβ]; exact W.2))
        (fun W₁ _ W₂ _ heq => Subtype.ext (by
          have := congrArg frobNormMapK heq; rwa [frobNormMapK_splitPairK, frobNormMapK_splitPairK] at this))
        (fun y hy => ⟨⟨frobNormMapK y, by
            have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal y).mp hy; rwa [hαβ] at this⟩,
          Finset.mem_univ _, frobNormMapK_injective (frobNormMapK_splitPairK _)⟩)
        (fun W _ => ?_)
      set y := splitPairK W.1
      have hy : y ∈ subBoxK α β 0 :=
        (mem_subBoxK_zero_iff_frobNormMapK_mem hbal y).mpr (by rw [frobNormMapK_splitPairK, hαβ]; exact W.2)
      have hy2 : y + y₀ ∈ subBoxK α β 0 :=
        (mem_subBoxK_zero_iff_frobNormMapK_mem hbal (y + y₀)).mpr (by
          rw [frobNormMapK_add, frobNormMapK_splitPairK, frobNormMapK_splitPairK, hαβ]
          exact Submodule.add_mem _ W.2 W₀.2)
      have hfn1 : frobNormMapK y = W.1 := frobNormMapK_splitPairK W.1
      have hfn2 : frobNormMapK (y + y₀) = W.1 + W₀.1 := by
        rw [frobNormMapK_add, frobNormMapK_splitPairK, frobNormMapK_splitPairK]
      congr 1
      rw [← hfn2, ← hfn1, hmu_fact y hy, hmu_fact (y + y₀) hy2]
      have hsplit : ∀ z : K[X] × K[X],
          (∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK_genLam Lam caff M {0} P z) =
          (∏ P ∈ S_sm, chiMultiPK_genLam Lam caff M {0} P z) *
          (∏ P ∈ S_lg, chiMultiPK_genLam Lam caff M {0} P z) := fun z => by
        rw [← Finset.prod_filter_mul_prod_filter_not (irredSuppK (sqfreePartK M)) (fun P => P.natDegree ≤ j₀)]
        congr 1; exact Finset.prod_congr (by ext P; simp [S_lg, not_le]) (fun _ _ => rfl)
      rw [hsplit y, hsplit (y + y₀)]
      have hmerge : (∏ P ∈ S_lg, chiMultiPK_genLam Lam caff M {0} P y) *
          (∏ P ∈ S_lg, chiMultiPK_genLam Lam caff M {0} P (y + y₀)) =
          ∏ P ∈ S_lg, chiMultiPK_genLam Lam caff M {0, u₀} P y := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun P _ => by
          rw [← hu0_eq]; exact chiMultiPK_genLam_pair_eq_mul Lam caff M P y y₀ (by rwa [hu0_eq]))
      have hSlg_split : (∏ P ∈ S_lg, chiMultiPK_genLam Lam caff M {0, u₀} P y) =
          (∏ P ∈ U_lg, chiMultiPK_genLam Lam caff M {0, u₀} P y) *
          chiProdK_genLam data.compLam data.compCaff data.compM data.compU data.Qstar y := by
        unfold chiProdK_genLam; rw [← Finset.prod_sdiff hQsub]
      have hBs_pw : Bs.Pairwise IsCoprime :=
        greedyBinPackK_pairwise_coprime hUlg_mon hUlg_pr (Finset.nodup_toList U_lg)
      have hBs_disj : ∀ (i₁ i₂ : Fin Bs.length), i₁ ≠ i₂ → Disjoint (irredSuppK Bs[i₁]) (irredSuppK Bs[i₂]) := by
        intro i₁ i₂ hne
        have hcop : IsCoprime Bs[i₁] Bs[i₂] := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact List.pairwise_iff_getElem.mp hBs_pw i₁.1 i₂.1 i₁.2 i₂.2 hlt
          · exact (List.pairwise_iff_getElem.mp hBs_pw i₂.1 i₁.1 i₂.2 i₁.2 hgt).symm
        rw [Finset.disjoint_left]; intro P hP1 hP2
        exact (prime_of_mem_irredSuppK hP1).not_isUnit (hcop.isUnit_of_dvd'
          ((mem_irredSuppK_iff (data.hBm i₁).ne_zero).mp hP1).2.2
          ((mem_irredSuppK_iff (data.hBm i₂).ne_zero).mp hP2).2.2)
      have hUlg_eq : U_lg = (univ : Finset (Fin Bs.length)).biUnion (fun idx => irredSuppK Bs[idx]) := by
        ext P; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]; constructor
        · intro hP
          have hPmem := Finset.mem_toList.mpr hP
          have hPm := hUlg_mon P hPmem; have hPr := hUlg_pr P hPmem
          have hPdvd : P ∣ Bs.prod := by rw [greedyBinPackK_prod]; exact List.dvd_prod hPmem
          have hlist : ∀ (l : List K[X]), P ∣ l.prod → ∃ idx : Fin l.length, P ∣ l[idx] := by
            intro l; induction l with
            | nil => intro h; exact absurd (isUnit_of_dvd_one h) hPr.not_isUnit
            | cons a l ih =>
              intro h; rw [List.prod_cons] at h
              rcases hPr.dvd_or_dvd h with ha | hl
              · exact ⟨⟨0, by simp⟩, ha⟩
              · obtain ⟨idx, hidx⟩ := ih hl; exact ⟨idx.succ, hidx⟩
          obtain ⟨idx, hidx⟩ := hlist Bs hPdvd
          exact ⟨idx, (mem_irredSuppK_iff (data.hBm idx).ne_zero).mpr ⟨hPm, hPr.irreducible, hidx⟩⟩
        · rintro ⟨idx, hP⟩
          exact Finset.mem_toList.mp (greedyBinPackK_irredSuppK_subset hUlg_mon hUlg_pr Bs[idx] (List.getElem_mem idx.2) P hP)
      have hUlg_prod : (∏ P ∈ U_lg, chiMultiPK_genLam Lam caff M {0, u₀} P y) =
          ∏ idx : Fin data.t, chiProdK_genLam data.compLam data.compCaff data.compM data.compU (data.B idx) y := by
        conv_lhs => rw [hUlg_eq]
        rw [Finset.prod_biUnion (fun i₁ _ i₂ _ hne => hBs_disj i₁ i₂ hne)]; rfl
      calc ((eps * ind y * chiSingleHcanK M 0 (genLamAffineK Lam caff y)) *
              ((∏ P ∈ S_sm, chiMultiPK_genLam Lam caff M {0} P y) * (∏ P ∈ S_lg, chiMultiPK_genLam Lam caff M {0} P y))) *
            ((eps * ind (y + y₀) * chiSingleHcanK M 0 (genLamAffineK Lam caff (y + y₀))) *
              ((∏ P ∈ S_sm, chiMultiPK_genLam Lam caff M {0} P (y + y₀)) *
                (∏ P ∈ S_lg, chiMultiPK_genLam Lam caff M {0} P (y + y₀))))
          = fR y * ((∏ P ∈ S_lg, chiMultiPK_genLam Lam caff M {0} P y) *
              (∏ P ∈ S_lg, chiMultiPK_genLam Lam caff M {0} P (y + y₀))) := by dsimp only [fR, fR1]; ring
        _ = _ := by rw [hmerge, hSlg_split, hUlg_prod]; ring
    rw [hbij, ← Int.cast_sum]; rfl
  rw [hsum_eq, one_div, inv_mul_eq_div, abs_div, abs_of_pos (pow_pos hqpos mW)]
  have hB_cnt : (∑ idx : Fin data.t, (irredSuppK (data.B idx)).card) ≤ 2 * mW := by
    calc ∑ idx : Fin data.t, (irredSuppK (data.B idx)).card
        ≤ ∑ idx : Fin data.t, (data.B idx).natDegree := Finset.sum_le_sum (fun idx _ => by
          have hpr_dvd : (∏ P ∈ irredSuppK (data.B idx), P) ∣ data.B idx := by
            refine Finset.prod_dvd_of_coprime ?_ (fun P hP => ((mem_irredSuppK_iff (data.hBm idx).ne_zero).mp hP).2.2)
            intro P hP Q hQ hne
            exact (irreducible_of_mem_irredSuppK hP).coprime_iff_not_dvd.mpr (fun hd =>
              hne (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hP) (monic_of_mem_irredSuppK hQ)
                (prime_of_mem_irredSuppK hP) (prime_of_mem_irredSuppK hQ) hd))
          have hle := Polynomial.natDegree_le_of_dvd hpr_dvd (data.hBm idx).ne_zero
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => monic_of_mem_irredSuppK hP)] at hle
          calc (irredSuppK (data.B idx)).card = ∑ _P ∈ irredSuppK (data.B idx), 1 := by simp
            _ ≤ ∑ P ∈ irredSuppK (data.B idx), P.natDegree :=
                Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP))
            _ ≤ (data.B idx).natDegree := hle)
      _ = (Bs.map Polynomial.natDegree).sum := by
          have hls : ∀ (l : List K[X]), (∑ idx : Fin l.length, l[idx].natDegree) = (l.map Polynomial.natDegree).sum := by
            intro l; induction l with
            | nil => simp
            | cons a l ih =>
                rw [show (∑ idx : Fin (a :: l).length, (a :: l)[idx].natDegree) =
                    (∑ idx : Fin (l.length + 1), (a :: l)[idx.1].natDegree) from rfl, Fin.sum_univ_succ]; simp
          exact hls Bs
      _ = (U_lg.toList.map Polynomial.natDegree).sum := greedyBinPackK_deg_sum hUlg_mon
      _ ≤ dD := hUlg_deg_sum
      _ ≤ 2 * mW := hdD_le
  have hω_le_Q : data.omegaStar ≤ Qstar.natDegree := by
    unfold GenLamFibreSplitDataK.omegaStar
    have hQd : Qstar.natDegree = ∑ P ∈ irredSuppK Qstar, P.natDegree := by
      conv_lhs => rw [eq_prod_irredSuppK_of_monic_sqf hQmon hQsqf]
      exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)
    rw [hQd]
    calc (irredSuppK Qstar).card = ∑ _P ∈ irredSuppK Qstar, 1 := by simp
      _ ≤ ∑ P ∈ irredSuppK Qstar, P.natDegree :=
          Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP))
  have hω_j0 : data.omegaStar * j₀ ≤ mW := by
    unfold GenLamFibreSplitDataK.omegaStar
    have hQd : Qstar.natDegree = ∑ P ∈ irredSuppK Qstar, P.natDegree := by
      conv_lhs => rw [eq_prod_irredSuppK_of_monic_sqf hQmon hQsqf]
      exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)
    calc (irredSuppK Qstar).card * j₀ = ∑ _P ∈ irredSuppK Qstar, j₀ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ P ∈ irredSuppK Qstar, P.natDegree :=
          Finset.sum_le_sum (fun P hP => le_of_lt (Finset.mem_filter.mp (hQsub hP)).2)
      _ = Qstar.natDegree := hQd.symm
      _ ≤ mW := by omega
  have hRterm' : (qK K : ℝ) ^ (-((data.mBox - 2 * data.R.natDegree : ℕ) : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ hR_m
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by
      have hmB : data.mBox = mW := hαβ; rw [hmB]; change mW - 2 * (r₀ + (hstar + D₀)) ≤ mW - 2 * R.natDegree; omega))
  have hbranch :
      (data.omegaStar ≤ 2 ∧ j₀ ≤ data.mBox - data.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ))) ∨
      (data.omegaStar * data.j₀ ≤ data.mBox ∧ 48 ≤ data.mBox ∧
        data.mBox / 6 - 1 ≤ data.mBox - data.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * 4 + 2) * (data.L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ data.j₀ ∧
        (qK K : ℝ) ^ (-((data.mBox / 16 : ℕ) : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ))) := by
    have hmB : data.mBox = mW := hαβ
    have hQd : data.Qstar = Qstar := rfl
    have hL2 : data.L = 2 := rfl
    have hj0d : data.j₀ = j₀ := rfl
    rcases hQ3 with h1 | h2 | h3
    · exact Or.inl ⟨by unfold GenLamFibreSplitDataK.omegaStar; rw [hQd]; omega, by rw [hmB, hQd]; omega, hj0_m⟩
    · exact Or.inl ⟨by unfold GenLamFibreSplitDataK.omegaStar; rw [hQd]; omega, by rw [hmB, hQd]; omega, hj0_m⟩
    · refine Or.inr ⟨by rw [hmB, hj0d]; exact hω_j0, by rw [hmB]; omega, by rw [hmB, hQd]; omega, ?_, by rw [hmB]; exact hmW16_m⟩
      rw [hL2, hj0d]; push_cast
      have hpow : ((2 : ℝ) ^ (3 * 4 + 2) * (2 : ℝ)) ^ 16 = (2 : ℝ) ^ 240 := by norm_num
      rw [hpow]
      calc (2 : ℝ) ^ 240 ≤ (2 : ℝ) ^ j₀ := pow_le_pow_right₀ (by norm_num) hB2_gap
        _ ≤ (qK K : ℝ) ^ j₀ := pow_le_pow_left₀ (by norm_num) (qK_cast_ge_two (K := K)) j₀
  have hvdc := genLam_vdc_avg_le_of_params_pow (K := K) (t_max := 4) (M_cnt := 2)
    (A := A0) (E_A := E_A) (m := mW) (K_gap := j₀) data
    (by change 1 ≤ 2; decide) (by omega) (by omega) hBs_len hE_thresh hB_cnt
    (fun idx P hP => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp
      (greedyBinPackK_irredSuppK_subset hUlg_mon hUlg_pr Bs[idx] (List.getElem_mem idx.2) P hP))).1).2)
    (le_trans hω_le_Q (by omega))
    (by have hmB : data.mBox = mW := hαβ; rw [hmB]; change 2 * R.natDegree ≤ mW; omega)
    hj0_m hRterm' hbranch
  have hmB : data.mBox = mW := hαβ
  have hL2 : data.L = 2 := rfl
  rwa [hmB, hL2] at hvdc

private theorem deltaListR_singleton_34 {G : Type*} [AddCommGroup G] (u : G) (f : G → ℝ) (x : G) :
    deltaListR [u] f x = f x * f (x + u) := rfl

set_option maxHeartbeats 800000 in
/-- **`j = 0` Single-`μ` Walsh Telescoping Term Bound (1-step `Y_0`-CS)**:
Bounds `|(∑ x, singleMuWalshIntegrandK γ n' x * (1 - E₀ x)) / |V_{n'}||^2` uniformly in `γ`! -/
theorem walsh_j0_term_le {n' r₀ dD mW hstar j₀ D₀ Wstar y_min A0 E_A : ℕ}
    (hodd : n' + r₀ = 2 * dD + 1) (hmW : dD + mW = n') (hmW48 : 48 ≤ mW)
    (hj01 : 1 ≤ j₀) (hr0j0 : r₀ ≤ j₀)
    (hDrem_lo : (mW + 1) / 2 + hstar + D₀ + 1 ≤ mW)
    (hslack : 2 * dD + 6 * j₀ < 3 * mW)
    (hj0_qtr : j₀ ≤ mW / 4)
    (hWstar : r₀ + j₀ ≤ Wstar) (hymin : y_min ≤ mW / 2 - j₀) (hymin_hi : y_min ≤ mW - j₀)
    (hRdeg_bd : r₀ + (hstar + D₀) ≤ mW / 2)
    (hpack_bd : 2 * dD < 5 * (mW - j₀ + 1))
    (hdD_le : dD ≤ 2 * mW)
    (hE_thresh : vdcExpThreshold 4 A0 ≤ E_A)
    (hB2_gap : 240 ≤ j₀)
    (hj0_m : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)))
    (hR_m : (qK K : ℝ) ^ (-((mW - 2 * (r₀ + (hstar + D₀)) : ℕ) : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)))
    (hmW16_m : (qK K : ℝ) ^ (-((mW / 16 : ℕ) : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)))
    (π0 : K[X]) (hπm : π0.Monic) (hπi : Irreducible π0) (hπd : π0.natDegree = r₀)
    (γ : K[X] →+ ZMod 2) :
    let E0 := axisBadIndK π0 (fun _ : Fin 1 => (0 : K[X])) hstar j₀ D₀ Wstar y_min n'
    |(∑ x : degreeLT K n', singleMuWalshIntegrandK γ n' x * (1 - E0 x)) /
      (Fintype.card (degreeLT K n') : ℝ)| ^ 2 ≤
      ((dD + 1 : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) + vdcPowConst 4 2 2 / (mW : ℝ) ^ A0 := by
  intro E0
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hGpos : (0 : ℝ) < (Fintype.card (degreeLT K n') : ℝ) := by
    rw [card_degreeLTK, Nat.cast_pow]; exact pow_pos hqpos n'
  have hdeg : π0.natDegree + 2 * mW ≤ n' + 1 := by rw [hπd]; omega
  set Y0 := axisSubgroupK π0 hdeg
  have hE0_inv : ∀ x y : degreeLT K n', y ∈ Y0 → (1 - E0 (x + y)) = 1 - E0 x := fun x y hy => by
    dsimp only [E0]; rw [axisBadIndK_inv _ _ _ _ _ _ _ _ x y hy]
  have hE0_sq : ∀ x : degreeLT K n', (1 - E0 x) * (1 - E0 x) = 1 - E0 x := fun x => by
    dsimp only [E0, axisBadIndK]; split_ifs <;> ring
  have hLHS : (∑ x : degreeLT K n', singleMuWalshIntegrandK γ n' x * (1 - E0 x)) =
      ∑ x : degreeLT K n', singleMuWalshIntegrandK γ n' x * (1 - E0 x) *
        ([(Y0, fun z => 1 - E0 z)].map (fun p => p.2 x)).prod :=
    Finset.sum_congr rfl (fun x _ => by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; rw [mul_assoc, hE0_sq x])
  rw [hLHS]
  have hcs := d_step_cs_direction_elim [(Y0, fun z => 1 - E0 z)]
    (fun p hp x => by
      simp only [List.mem_singleton] at hp; subst hp
      dsimp only [E0, axisBadIndK]; split_ifs <;> norm_num)
    (fun p hp x y hy => by
      simp only [List.mem_singleton] at hp; subst hp; exact hE0_inv x y hy)
    Y0 (fun z => 1 - E0 z) (singleMuWalshIntegrandK γ n') hE0_inv
  simp only [List.length_singleton, pow_one, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hcs
  have hsum_us : (∑ us ∈ listProd [Y0], (1 / (Fintype.card (degreeLT K n') : ℝ)) *
      ∑ x : degreeLT K n', |deltaListR us (fun z => 1 - E0 z) x| *
        |(1 / (subgroupCard Y0 : ℝ)) *
          ∑ v ∈ (univ : Finset (degreeLT K n')).filter (· ∈ Y0),
            deltaListR us (singleMuWalshIntegrandK γ n') (x + v)|) =
      ∑ W₀ : degreeLT K mW, (1 / (Fintype.card (degreeLT K n') : ℝ)) *
        ∑ x : degreeLT K n', |deltaListR [axisShiftEl π0 hdeg W₀] (fun z => 1 - E0 z) x| *
          |(1 / (qK K : ℝ) ^ mW) *
            ∑ W : degreeLT K mW,
              ((muK ((monicOfDegLT (K := K) n' x).1 + π0 * W.1 ^ 2) *
                muK ((monicOfDegLT (K := K) n' x).1 + π0 * (W.1 + W₀.1) ^ 2) : ℤ) : ℝ)| := by
    rw [sum_listProd_cons, sum_axisSubgroupK_eq hπm.ne_zero hdeg]
    refine Finset.sum_congr rfl (fun W₀ _ => ?_)
    simp only [listProd, Finset.sum_singleton]
    congr 1; refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 1
    rw [subgroupCard_axisSubgroupK hπm.ne_zero hdeg, Nat.cast_pow, sum_axisSubgroupK_eq hπm.ne_zero hdeg]
    have hfib_eq : (∑ W : degreeLT K mW, deltaListR [axisShiftEl π0 hdeg W₀] (singleMuWalshIntegrandK γ n')
        (x + axisShiftEl π0 hdeg W)) =
        walshSign (γ (axisShiftEl π0 hdeg W₀).1) *
        ∑ W : degreeLT K mW, ((muK ((monicOfDegLT (K := K) n' x).1 + π0 * W.1 ^ 2) *
          muK ((monicOfDegLT (K := K) n' x).1 + π0 * (W.1 + W₀.1) ^ 2) : ℤ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun W _ => ?_)
      rw [deltaListR_singleton_34]
      unfold singleMuWalshIntegrandK
      have hphase : walshSign (γ (monicOfDegLT (K := K) n' (x + axisShiftEl π0 hdeg W)).1) *
          walshSign (γ (monicOfDegLT (K := K) n' (x + axisShiftEl π0 hdeg W + axisShiftEl π0 hdeg W₀)).1) =
          walshSign (γ (axisShiftEl π0 hdeg W₀).1) := by
        rw [show (monicOfDegLT (K := K) n' (x + axisShiftEl π0 hdeg W + axisShiftEl π0 hdeg W₀)).1 =
            (monicOfDegLT (K := K) n' (x + axisShiftEl π0 hdeg W)).1 + (axisShiftEl π0 hdeg W₀).1 from
            monicOfDegLT_add _ _ _,
          γ.map_add, walshSign_add, ← mul_assoc, ← sq, walshSign_sq, one_mul]
      have harg1 : (monicOfDegLT (K := K) n' (x + axisShiftEl π0 hdeg W)).1 =
          (monicOfDegLT (K := K) n' x).1 + π0 * W.1 ^ 2 := by rw [monicOfDegLT_add]; rfl
      have harg2 : (monicOfDegLT (K := K) n' (x + axisShiftEl π0 hdeg W + axisShiftEl π0 hdeg W₀)).1 =
          (monicOfDegLT (K := K) n' x).1 + π0 * (W.1 + W₀.1) ^ 2 := by
        rw [monicOfDegLT_add, monicOfDegLT_add]; change _ + π0 * W.1 ^ 2 + π0 * W₀.1 ^ 2 = _
        rw [CharTwo.add_sq]; ring
      rw [Int.cast_mul, ← harg1, ← harg2]
      calc walshSign (γ (monicOfDegLT (K := K) n' (x + axisShiftEl π0 hdeg W)).1) *
            (muK (monicOfDegLT (K := K) n' (x + axisShiftEl π0 hdeg W)).1 : ℝ) *
            (walshSign (γ (monicOfDegLT (K := K) n' (x + axisShiftEl π0 hdeg W + axisShiftEl π0 hdeg W₀)).1) *
              (muK (monicOfDegLT (K := K) n' (x + axisShiftEl π0 hdeg W + axisShiftEl π0 hdeg W₀)).1 : ℝ))
          = (walshSign (γ (monicOfDegLT (K := K) n' (x + axisShiftEl π0 hdeg W)).1) *
              walshSign (γ (monicOfDegLT (K := K) n' (x + axisShiftEl π0 hdeg W + axisShiftEl π0 hdeg W₀)).1)) *
            ((muK (monicOfDegLT (K := K) n' (x + axisShiftEl π0 hdeg W)).1 : ℝ) *
              (muK (monicOfDegLT (K := K) n' (x + axisShiftEl π0 hdeg W + axisShiftEl π0 hdeg W₀)).1 : ℝ)) := by ring
        _ = _ := by rw [hphase]
    rw [hfib_eq, ← mul_assoc, mul_comm (1 / (qK K : ℝ) ^ mW), mul_assoc, abs_mul, abs_walshSign_eq_one, one_mul]
  have hcardY0 : (subgroupCard Y0 : ℝ) = (qK K : ℝ) ^ mW := by
    dsimp only [Y0]; rw [subgroupCard_axisSubgroupK hπm.ne_zero hdeg, Nat.cast_pow]
  rw [hsum_us, hcardY0] at hcs
  have hcomm : (1 / (qK K : ℝ) ^ mW) *
      ∑ W₀ : degreeLT K mW, (1 / (Fintype.card (degreeLT K n') : ℝ)) *
        ∑ x : degreeLT K n', |deltaListR [axisShiftEl π0 hdeg W₀] (fun z => 1 - E0 z) x| *
          |(1 / (qK K : ℝ) ^ mW) *
            ∑ W : degreeLT K mW,
              ((muK ((monicOfDegLT (K := K) n' x).1 + π0 * W.1 ^ 2) *
                muK ((monicOfDegLT (K := K) n' x).1 + π0 * (W.1 + W₀.1) ^ 2) : ℤ) : ℝ)| =
      (1 / (Fintype.card (degreeLT K n') : ℝ)) *
        ∑ x : degreeLT K n', (1 / (qK K : ℝ) ^ mW) *
          ∑ W₀ : degreeLT K mW, |deltaListR [axisShiftEl π0 hdeg W₀] (fun z => 1 - E0 z) x| *
            |(1 / (qK K : ℝ) ^ mW) *
              ∑ W : degreeLT K mW,
                ((muK ((monicOfDegLT (K := K) n' x).1 + π0 * W.1 ^ 2) *
                  muK ((monicOfDegLT (K := K) n' x).1 + π0 * (W.1 + W₀.1) ^ 2) : ℤ) : ℝ)| := by
    rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, mul_comm (1 / (qK K : ℝ) ^ mW), mul_assoc, Finset.mul_sum]
  rw [hcomm] at hcs
  suffices hfx : ∀ x : degreeLT K n',
      (1 / (qK K : ℝ) ^ mW) *
        ∑ W₀ : degreeLT K mW, |deltaListR [axisShiftEl π0 hdeg W₀] (fun z => 1 - E0 z) x| *
          |(1 / (qK K : ℝ) ^ mW) *
            ∑ W : degreeLT K mW,
              ((muK ((monicOfDegLT (K := K) n' x).1 + π0 * W.1 ^ 2) *
                muK ((monicOfDegLT (K := K) n' x).1 + π0 * (W.1 + W₀.1) ^ 2) : ℤ) : ℝ)| ≤
        ((dD + 1 : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) + vdcPowConst 4 2 2 / (mW : ℝ) ^ A0 by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    calc _ ≤ (1 / (Fintype.card (degreeLT K n') : ℝ)) *
            ∑ _x : degreeLT K n', (((dD + 1 : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) + vdcPowConst 4 2 2 / (mW : ℝ) ^ A0) :=
          hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hfx x)) (by positivity))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hGpos.ne', one_mul]
  intro x
  set F := monicOfDegLT (K := K) n' x
  by_cases hbad : isAxisBadK π0 (fun _ : Fin 1 => (0 : K[X])) hstar j₀ D₀ Wstar y_min F.1
  · have hzero : ∀ W₀ : degreeLT K mW, deltaListR [axisShiftEl π0 hdeg W₀] (fun z => 1 - E0 z) x = 0 := fun W₀ => by
      rw [deltaListR_singleton_34]
      have : E0 x = 1 := by dsimp only [E0, axisBadIndK]; exact ite_eq_left hbad
      rw [this]; ring
    simp_rw [hzero, abs_zero, zero_mul, Finset.sum_const_zero, mul_zero]
    unfold vdcPowConst vdcTailConst vdcWalshConst; positivity
  · set D := axisD π0 F.1
    have hDE : D.Monic ∧ D.natDegree = dD ∧ (axisE π0 F.1).natDegree ≤ dD := by
      have hmul : (π0 * F.1).natDegree = 2 * dD + 1 := by
        rw [Polynomial.natDegree_mul hπm.ne_zero F.2.1.ne_zero, hπd, F.2.2]; omega
      exact axisD_monic_and_deg_of_odd_prod hπm F.2.1 hmul
    set S_P := (irredSuppK D).filter (fun P => j₀ < P.natDegree)
    let isBadW0 : degreeLT K mW → Prop := fun W₀ => W₀.1 = 0 ∨ ∃ P ∈ S_P, P ∣ W₀.1
    have hpt : ∀ W₀ : degreeLT K mW,
        |deltaListR [axisShiftEl π0 hdeg W₀] (fun z => 1 - E0 z) x| *
          |(1 / (qK K : ℝ) ^ mW) *
            ∑ W : degreeLT K mW, ((muK (F.1 + π0 * W.1 ^ 2) * muK (F.1 + π0 * (W.1 + W₀.1) ^ 2) : ℤ) : ℝ)| ≤
          (if isBadW0 W₀ then (1 : ℝ) else 0) + vdcPowConst 4 2 2 / (mW : ℝ) ^ A0 := by
      intro W₀
      have hdel_le1 : |deltaListR [axisShiftEl π0 hdeg W₀] (fun z => 1 - E0 z) x| ≤ 1 := by
        rw [deltaListR_singleton_34, abs_mul]
        have h1 : |1 - E0 x| ≤ 1 := by dsimp only [E0, axisBadIndK]; split_ifs <;> norm_num
        have h2 : |1 - E0 (x + axisShiftEl π0 hdeg W₀)| ≤ 1 := by dsimp only [E0, axisBadIndK]; split_ifs <;> norm_num
        exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      by_cases hbW : isBadW0 W₀
      · rw [ite_eq_left hbW]
        have havg1 : |(1 / (qK K : ℝ) ^ mW) *
            ∑ W : degreeLT K mW, ((muK (F.1 + π0 * W.1 ^ 2) * muK (F.1 + π0 * (W.1 + W₀.1) ^ 2) : ℤ) : ℝ)| ≤ 1 := by
          rw [abs_mul, abs_of_pos (one_div_pos.mpr (pow_pos hqpos mW))]
          calc _ ≤ (1 / (qK K : ℝ) ^ mW) * ∑ _W : degreeLT K mW, (1 : ℝ) :=
                mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun W _ => by
                  have h1 : |muK (F.1 + π0 * W.1 ^ 2)| ≤ 1 := by unfold muK; split_ifs <;> simp [abs_pow]
                  have h2 : |muK (F.1 + π0 * (W.1 + W₀.1) ^ 2)| ≤ 1 := by unfold muK; split_ifs <;> simp [abs_pow]
                  have hm : |muK (F.1 + π0 * W.1 ^ 2) * muK (F.1 + π0 * (W.1 + W₀.1) ^ 2)| ≤ 1 := by
                    rw [abs_mul]; exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
                  exact_mod_cast hm))) (by positivity)
            _ = 1 := by
                rw [Finset.sum_const, Finset.card_univ, card_degreeLTK, nsmul_eq_mul, mul_one, Nat.cast_pow]
                exact one_div_mul_cancel (pow_ne_zero mW hqpos.ne')
        have h1 := (mul_le_mul hdel_le1 havg1 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
        have hnn : 0 ≤ vdcPowConst 4 2 2 / (mW : ℝ) ^ A0 := by unfold vdcPowConst vdcTailConst vdcWalshConst; positivity
        linarith
      · rw [ite_eq_right hbW, zero_add]
        dsimp only [isBadW0] at hbW; push Not at hbW
        have hfib := good_fibre_walsh_j0_le hodd hmW hmW48 hj01 hr0j0 hDrem_lo hslack hj0_qtr
          hWstar hymin hymin_hi hRdeg_bd hpack_bd hdD_le hE_thresh hB2_gap hj0_m hR_m hmW16_m
          π0 hπm hπi hπd F hbad W₀ hbW.1 hbW.2
        exact (mul_le_mul hdel_le1 hfib (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hcard_bad : ((univ : Finset (degreeLT K mW)).filter isBadW0).card ≤ (dD + 1) * qK K ^ (mW - j₀) := by
      have hcov : (univ : Finset (degreeLT K mW)).filter isBadW0 ⊆
          ({0} : Finset (degreeLT K mW)) ∪ S_P.biUnion (fun P => (univ : Finset (degreeLT K mW)).filter (fun W₀ => P ∣ W₀.1)) := by
        intro W₀ hW₀; rcases (Finset.mem_filter.mp hW₀).2 with h0 | ⟨P, hP, hd⟩
        · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (Subtype.ext h0))
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩)
      have hcard_SP : S_P.card ≤ dD := by
        have hpr_dvd : (∏ P ∈ irredSuppK D, P) ∣ D := by
          refine Finset.prod_dvd_of_coprime ?_ (fun P hP => ((mem_irredSuppK_iff hDE.1.ne_zero).mp hP).2.2)
          intro P hP Q hQ hPQ
          exact (irreducible_of_mem_irredSuppK hP).coprime_iff_not_dvd.mpr (fun hd =>
            hPQ (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hP) (monic_of_mem_irredSuppK hQ)
              (prime_of_mem_irredSuppK hP) (prime_of_mem_irredSuppK hQ) hd))
        have hle := Polynomial.natDegree_le_of_dvd hpr_dvd hDE.1.ne_zero
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => monic_of_mem_irredSuppK hP), hDE.2.1] at hle
        calc S_P.card ≤ (irredSuppK D).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = ∑ _P ∈ irredSuppK D, 1 := by simp
          _ ≤ ∑ P ∈ irredSuppK D, P.natDegree :=
              Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP))
          _ ≤ dD := hle
      have hbi : (S_P.biUnion (fun P => (univ : Finset (degreeLT K mW)).filter (fun W₀ => P ∣ W₀.1))).card ≤
          dD * qK K ^ (mW - j₀) := by
        calc _ ≤ ∑ P ∈ S_P, ((univ : Finset (degreeLT K mW)).filter (fun W₀ => P ∣ W₀.1)).card := Finset.card_biUnion_le
          _ ≤ ∑ _P ∈ S_P, qK K ^ (mW - j₀) := Finset.sum_le_sum (fun P hP =>
              card_degreeLTK_dvd_le_34 (monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
                (Finset.mem_filter.mp hP).2 (by omega))
          _ = S_P.card * qK K ^ (mW - j₀) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ dD * qK K ^ (mW - j₀) := Nat.mul_le_mul_right _ hcard_SP
      have h1le : 1 ≤ qK K ^ (mW - j₀) := Nat.one_le_pow _ _ qK_pos
      calc _ ≤ ({0} : Finset (degreeLT K mW)).card +
              (S_P.biUnion (fun P => (univ : Finset (degreeLT K mW)).filter (fun W₀ => P ∣ W₀.1))).card :=
            (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        _ ≤ qK K ^ (mW - j₀) + dD * qK K ^ (mW - j₀) := by rw [Finset.card_singleton]; omega
        _ = (dD + 1) * qK K ^ (mW - j₀) := by ring
    have hcard_mW : (Fintype.card (degreeLT K mW) : ℝ) = (qK K : ℝ) ^ mW := by rw [card_degreeLTK, Nat.cast_pow]
    calc _ ≤ (1 / (qK K : ℝ) ^ mW) *
            ∑ W₀ : degreeLT K mW, ((if isBadW0 W₀ then (1 : ℝ) else 0) + vdcPowConst 4 2 2 / (mW : ℝ) ^ A0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun W₀ _ => hpt W₀)) (by positivity)
      _ = (1 / (qK K : ℝ) ^ mW) * (((univ : Finset (degreeLT K mW)).filter isBadW0).card : ℝ) +
          vdcPowConst 4 2 2 / (mW : ℝ) ^ A0 := by
          rw [Finset.sum_add_distrib, mul_add, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one,
            hcard_mW, ← mul_assoc, one_div_mul_cancel (pow_ne_zero mW hqpos.ne'), one_mul]
      _ ≤ (1 / (qK K : ℝ) ^ mW) * (((dD + 1) * qK K ^ (mW - j₀) : ℕ) : ℝ) + vdcPowConst 4 2 2 / (mW : ℝ) ^ A0 :=
          add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_bad) (by positivity)) le_rfl
      _ = ((dD + 1 : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) + vdcPowConst 4 2 2 / (mW : ℝ) ^ A0 := by
          congr 1; rw [Nat.cast_mul, Nat.cast_pow, zpow_neg, zpow_natCast]
          have hpm : (qK K : ℝ) ^ mW = (qK K : ℝ) ^ j₀ * (qK K : ℝ) ^ (mW - j₀) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          rw [hpm]; field_simp [hqpos.ne']

end SuperPolyChar2.Part34
