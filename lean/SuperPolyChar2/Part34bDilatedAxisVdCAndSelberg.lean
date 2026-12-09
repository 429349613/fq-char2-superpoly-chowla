/-
Copyright (c) 2026 Changlong Du. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Depends on upstream `Char2Chowla` (`CappuChira/fq-char2-full-chowla-collapse`, MIT license).
-/
import SuperPolyChar2.Part34b2aDilatedGoodFibre

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Frontier 5A-1 — Part 34b: Dilated Multi-Axis Master Inequality & Clean Wrapper (MF-3 & MF-4)

Combines `Part34b1aDilatedSelberg`, `Part34b1bDilatedBadSetAndCrossColl`, and
`Part34b2aDilatedGoodFibre` into:
1. `abs_dilatedCorrK_le_of_params`: explicit-$d$ dilated multi-axis master inequality.
2. `abs_dilatedCorrK_le_clean`: clean parameter-to-decay wrapper with zero-`q^δ`-loss AP tail
   absorption (MF-3 `exp_detMertensSum_monic_le` & MF-4 `25 * d * L` + `exp 11`).
-/

namespace SuperPolyChar2.Part34

open Polynomial Finset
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

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (degreeLT F n) := fintypeDegreeLTK F n

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n
/-! ## Section 3: Explicit-$d$ Dilated Multi-Axis Master Inequality -/

set_option maxHeartbeats 200000 in
/-- **Frontier 5A-1 Explicit-$d$ Dilated Master Inequality**:
Combines `Part32b.d_step_cs_direction_elim`, `Part32d.multi_axis_telescoping_bound_support`,
`good_fibre_avg_le_genLam_dil`, `dil_cross_collision_avg_le`, and
`prob_eventSDil_and_all_dilAxisBad_le` into ONE unified inequality for `dilatedCorrK K c a n'`. -/
theorem abs_dilatedCorrK_le_of_params
    {L d n' r₀ dD mW δ hstar j₀ D₀ Wstar y_min Dsieve z jMin A E_A Hmax : ℕ}
    (hL : 1 ≤ L) (hd : 1 ≤ d) (hDpos : 1 ≤ Dsieve) (hmW48 : 48 ≤ mW) (hn'pos : 0 < n')
    (hj01 : 1 ≤ j₀) (hjMin1 : 1 ≤ jMin) (hjz : jMin ≤ z) (hdz : 2 * d * z ≤ Dsieve)
    (hzy : z < y_min) (hbudget : 2 * (d * Wstar + 2 * Dsieve) ≤ n')
    (hjMin_gt : 2 * d < qK K ^ jMin)
    (hodd : n' + r₀ = 2 * dD + 1) (hmW : dD + mW = n')
    (hδdD : δ ≤ dD) (hD0j0 : D₀ + j₀ ≤ dD)
    (hHlt : Hmax < r₀) (hδr0H : δ + r₀ + Hmax ≤ j₀) (h2r0 : 2 * r₀ ≤ j₀)
    (hDrem_lo : (mW + 1) / 2 + hstar + D₀ + 3 * δ + 1 ≤ mW)
    (hslack : 2 * (dD + δ) + 6 * j₀ < 3 * mW)
    (hj0_qtr : j₀ ≤ mW / 4)
    (hWstar : r₀ + δ + j₀ ≤ Wstar) (hymin : y_min ≤ mW / 2 - j₀) (hymin_hi : y_min ≤ mW - j₀)
    (hRdeg_bd : r₀ + (L * 2 ^ (d - 1)) * (hstar + D₀ + 3 * δ) ≤ mW / 2)
    (hdDδ_le : dD + δ ≤ 2 * mW)
    (hE_thresh : vdcExpThreshold (4 * (L * 2 ^ (d - 1))) A ≤ E_A)
    (hB2_gap : 16 * (3 * (4 * (L * 2 ^ (d - 1))) + 3) ≤ j₀)
    (hj0_m : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)))
    (hR_m : (qK K : ℝ) ^ (-((mW - 2 * (r₀ + (L * 2 ^ (d - 1)) * (hstar + D₀ + 3 * δ)) : ℕ) : ℤ)) ≤
      (mW : ℝ) ^ (-(E_A : ℤ)))
    (hmW16_m : (qK K : ℝ) ^ (-((mW / 16 : ℕ) : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)))
    (h d_tup c a : Fin L → K[X]) {D r_res : K[X]} (hinj : Function.Injective h)
    (hDm : D.Monic) (hDdeg : D.natDegree = δ)
    (hdc : ∀ i, d_tup i * c i = D) (hda : ∀ i, (d_tup i) ^ 2 * a i = r_res + h i)
    (hcm : ∀ i, (c i).Monic) (hcδ : ∀ i, (c i).natDegree ≤ δ)
    (hh_H : ∀ i, (h i).natDegree ≤ Hmax) (ha_lt : ∀ i, (a i).natDegree < n')
    (π : Fin d → K[X])
    (hπm : ∀ j, (π j).Monic) (hπi : ∀ j, Irreducible (π j)) (hπd : ∀ j, (π j).natDegree = r₀)
    (ha_ax_lt : ∀ j i, (axisD (π j) (a i)).natDegree < dD)
    (hdet2_ne : ∀ a' b' : Fin d, a' ≠ b' → axisDet (π a') (π b') ≠ 0)
    (hdet3_ne : ∀ a' b' c' : Fin d, a' ≠ b' → a' ≠ c' → b' ≠ c' →
      ∀ ia ib ic : Fin L, ia ≠ ib → ia ≠ ic → ib ≠ ic →
        axis3x3Det (π a') (π b') (π c') (h ia) (h ib) (h ic) ≠ 0) :
    let K_top := L * 2 ^ (d - 1)
    |dilatedCorrK (K := K) c a n'| ≤
      (d : ℝ) * (((K_top : ℝ) ^ 2 * ((dD + δ : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) +
        vdcPowConst (4 * K_top) 1 (2 * K_top) / (mW : ℝ) ^ A) ^ (1 / ((2 ^ (d - 1) : ℕ) : ℝ))) +
      (d : ℝ) * (L : ℝ) * (12 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
        12 * (δ : ℝ) * (qK K : ℝ) ^ (-((dD - δ : ℕ) : ℝ) / 2) +
        (qK K : ℝ) ^ (-(D₀ : ℝ) / (j₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ))) +
      2 * ((L : ℝ) * Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
        Real.exp (detMertensSum K d jMin (D * axisDbad h π)) := by
  intro K_top
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K))
  have hdeg : ∀ l : Fin d, (π l).natDegree + 2 * mW ≤ n' + 1 := fun l => by rw [hπd l]; omega
  let E : Fin d → degreeLT K n' → ℝ := fun j => dilAxisBadIndK (π j) c a hstar j₀ D₀ Wstar y_min δ n'
  rw [dilatedCorrK_eq_avg_degLT]
  have htel := multi_axis_telescoping_bound_support d (dilCorrIntegrandK c a n')
    (fun x => eventSDil c a (monicOfDegLT (K := K) n' x).1)
    (abs_dilCorrIntegrandK_le_one c a n')
    (fun x hx => dilCorrIntegrandK_eq_zero_of_not_eventSDil hx)
    E (fun j x => by unfold E dilAxisBadIndK; split_ifs <;> simp)
  have hrem_eq : (∑ x : degreeLT K n', if eventSDil c a (monicOfDegLT (K := K) n' x).1 ∧ ∀ j : Fin d, E j x = 1 then (1 : ℝ) else 0) /
      (Fintype.card (degreeLT K n') : ℝ) =
      probMonicDegK K n' (fun G => eventSDil c a G ∧ ∀ j : Fin d, isDilAxisBadK (π j) c a hstar j₀ D₀ Wstar y_min δ G) := by
    rw [probMonicDegK_eq_avg_degLT]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hiff : (eventSDil c a (monicOfDegLT (K := K) n' x).1 ∧ ∀ j : Fin d, E j x = 1) ↔
        (eventSDil c a (monicOfDegLT (K := K) n' x).1 ∧
          ∀ j : Fin d, isDilAxisBadK (π j) c a hstar j₀ D₀ Wstar y_min δ (monicOfDegLT (K := K) n' x).1) := by
      constructor <;> rintro ⟨hS, hall⟩ <;> refine ⟨hS, fun j => ?_⟩
      · have hj := hall j; dsimp only [E, dilAxisBadIndK] at hj; split_ifs at hj with h; exact h; norm_num at hj
      · dsimp only [E, dilAxisBadIndK]; rw [ite_eq_left (hall j)]
    by_cases h1 : eventSDil c a (monicOfDegLT (K := K) n' x).1 ∧ ∀ j : Fin d, E j x = 1
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hiff.mpr h2))]
  have hrem_bd := prob_eventSDil_and_all_dilAxisBad_le (hstar := hstar) (D₀ := D₀)
    hd hDpos hj01 hjMin1 hjz hdz hzy hbudget hjMin_gt hodd hmW hn'pos hδdD hD0j0
    h d_tup c a hDm hdc hda hcm hcδ ha_lt π hπm hπi hπd ha_ax_lt hdet2_ne hdet3_ne
  set B_top : ℝ := (K_top : ℝ) ^ 2 * ((dD + δ : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) +
    vdcPowConst (4 * K_top) 1 (2 * K_top) / (mW : ℝ) ^ A
  have hgood_j : ∀ j : Fin d,
      |(∑ x : degreeLT K n', dilCorrIntegrandK c a n' x *
          (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) /
        (Fintype.card (degreeLT K n') : ℝ)| ≤
        B_top ^ (1 / ((2 ^ (d - 1) : ℕ) : ℝ)) := by
    intro j
    have hj_le : j.1 ≤ d - 1 := by omega
    have hpow2_le : 2 ^ j.1 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) hj_le
    have hKeff_le : L * 2 ^ j.1 ≤ K_top := Nat.mul_le_mul_left L hpow2_le
    let steps : List (AddSubgroup (degreeLT K n') × (degreeLT K n' → ℝ)) :=
      (List.finRange j.1).map (fun l =>
        (axisSubgroupK (π ⟨l.1, Nat.lt_trans l.2 j.2⟩) (hdeg ⟨l.1, Nat.lt_trans l.2 j.2⟩),
          E ⟨l.1, Nat.lt_trans l.2 j.2⟩))
    have hsteps_len : steps.length = j.1 := by simp [steps]
    have hcs := d_step_cs_direction_elim steps
      (fun p hp x => by obtain ⟨l, _, rfl⟩ := List.mem_map.mp hp; exact abs_dilAxisBadIndK_le_one _ _ _ _ _ _ _ _ _ _ x)
      (fun p hp x y hy => by obtain ⟨l, _, rfl⟩ := List.mem_map.mp hp; exact dilAxisBadIndK_inv _ _ _ _ _ _ _ _ _ _ x y hy)
      (axisSubgroupK (π j) (hdeg j)) (fun x => 1 - E j x) (dilCorrIntegrandK c a n')
      (fun x y hy => by dsimp only [E]; rw [dilAxisBadIndK_inv _ _ _ _ _ _ _ _ _ _ x y hy])
    have hprod_steps : ∀ x : degreeLT K n',
        (steps.map (fun p => p.2 x)).prod = ∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x := by
      intro x; dsimp only [steps]; rw [List.map_map]
      have hlist : ∀ (t : ℕ) (f : Fin t → ℝ), ((List.finRange t).map f).prod = ∏ l : Fin t, f l := by
        intro t; induction t with
        | zero => intro f; simp
        | succ t ih =>
          intro f; rw [List.finRange_succ, List.map_cons, List.prod_cons, Fin.prod_univ_succ, List.map_map]
          exact congrArg (f 0 * ·) (ih (fun l => f l.succ))
      exact hlist j.1 (fun l => E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x)
    have hLHS_eq : (∑ x : degreeLT K n', dilCorrIntegrandK c a n' x *
          (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) =
        ∑ x : degreeLT K n', dilCorrIntegrandK c a n' x * (1 - E j x) * (steps.map (fun p => p.2 x)).prod :=
      Finset.sum_congr rfl (fun x _ => by rw [hprod_steps x]; ring)
    rw [hLHS_eq]; rw [hsteps_len] at hcs
    have hYs_eq : steps.map Prod.fst = (List.finRange j.1).map (fun l =>
        axisSubgroupK (π ⟨l.1, Nat.lt_trans l.2 j.2⟩) (hdeg ⟨l.1, Nat.lt_trans l.2 j.2⟩)) := by
      dsimp only [steps]; rw [List.map_map]; rfl
    set Ys := (List.finRange j.1).map (fun l =>
      axisSubgroupK (π ⟨l.1, Nat.lt_trans l.2 j.2⟩) (hdeg ⟨l.1, Nat.lt_trans l.2 j.2⟩))
    rw [hYs_eq] at hcs
    have hKeff_vdc_le : vdcPowConst (4 * (L * 2 ^ j.1)) 1 (2 * (L * 2 ^ j.1)) ≤
        vdcPowConst (4 * K_top) 1 (2 * K_top) := by
      unfold vdcPowConst vdcTailConst vdcWalshConst
      have h1 : (2 : ℝ) ^ (3 * (4 * (L * 2 ^ j.1)) + 1) ≤ (2 : ℝ) ^ (3 * (4 * K_top) + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (3 * (4 * (L * 2 ^ j.1)) + 2) ≤ (2 : ℝ) ^ (3 * (4 * K_top) + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : ((2 * (L * 2 ^ j.1) : ℕ) : ℝ) ≤ ((2 * K_top : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * (L * 2 ^ j.1) ≤ 2 * K_top)
      have ha : 3 * (2 : ℝ) ^ (3 * (4 * (L * 2 ^ j.1)) + 1) * (1 : ℝ) * ((2 * (L * 2 ^ j.1) : ℕ) : ℝ) ≤
          3 * (2 : ℝ) ^ (3 * (4 * K_top) + 1) * (1 : ℝ) * ((2 * K_top : ℕ) : ℝ) := by
        have := mul_le_mul h1 h3 (by positivity) (by positivity); linarith
      have hb : ((2 : ℝ) ^ (3 * (4 * (L * 2 ^ j.1)) + 2) * (1 : ℝ)) ^ 2 ≤
          ((2 : ℝ) ^ (3 * (4 * K_top) + 2) * (1 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [Nat.cast_one]; linarith
    have hpt_us_x : ∀ us ∈ listProd Ys, ∀ x : degreeLT K n',
        |deltaListR us (fun x => 1 - E j x) x| *
          |(1 / (subgroupCard (axisSubgroupK (π j) (hdeg j)) : ℝ)) *
            ∑ v ∈ (univ : Finset (degreeLT K n')).filter (· ∈ axisSubgroupK (π j) (hdeg j)),
              deltaListR us (dilCorrIntegrandK c a n') (x + v)| ≤
          (if hlen : us.length = j.1 then
            (if hasDilCrossCollK (π j) c a j₀ us hlen x then (1 : ℝ) else 0)
          else 0) + vdcPowConst (4 * K_top) 1 (2 * K_top) / (mW : ℝ) ^ A := by
      intro us hus x
      have hlen : us.length = j.1 := by have := mem_listProd_length hus; simpa [Ys] using this
      rw [dite_eq_left hlen]
      have havg_le1 : |(1 / (subgroupCard (axisSubgroupK (π j) (hdeg j)) : ℝ)) *
          ∑ v ∈ (univ : Finset (degreeLT K n')).filter (· ∈ axisSubgroupK (π j) (hdeg j)),
            deltaListR us (dilCorrIntegrandK c a n') (x + v)| ≤ 1 := by
        have hYpos : (0 : ℝ) < (subgroupCard (axisSubgroupK (π j) (hdeg j)) : ℝ) := by exact_mod_cast subgroupCard_pos _
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hYpos)]
        calc _ ≤ (1 / (subgroupCard (axisSubgroupK (π j) (hdeg j)) : ℝ)) *
              ∑ _v ∈ (univ : Finset (degreeLT K n')).filter (· ∈ axisSubgroupK (π j) (hdeg j)), (1 : ℝ) :=
              mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum (fun v _ => by
                  rw [deltaListR_eq_prod_bits, Finset.abs_prod]
                  exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
                    (fun _ _ => abs_dilCorrIntegrandK_le_one c a n' _)).trans_eq Finset.prod_const_one))) (by positivity)
          _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact one_div_mul_cancel hYpos.ne'
      have hdel_le1 : |deltaListR us (fun x => 1 - E j x) x| ≤ 1 := by
        rw [deltaListR_eq_prod_bits, Finset.abs_prod]
        refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => ?_)).trans_eq Finset.prod_const_one
        dsimp only [E, dilAxisBadIndK]; split_ifs <;> norm_num
      by_cases hcc : hasDilCrossCollK (π j) c a j₀ us hlen x
      · rw [ite_eq_left hcc]
        have h1 : |deltaListR us (fun x => 1 - E j x) x| *
            |(1 / (subgroupCard (axisSubgroupK (π j) (hdeg j)) : ℝ)) *
              ∑ v ∈ (univ : Finset (degreeLT K n')).filter (· ∈ axisSubgroupK (π j) (hdeg j)),
                deltaListR us (dilCorrIntegrandK c a n') (x + v)| ≤ 1 :=
          (mul_le_mul hdel_le1 havg_le1 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
        have hnn : 0 ≤ vdcPowConst (4 * K_top) 1 (2 * K_top) / (mW : ℝ) ^ A := by
          unfold vdcPowConst vdcTailConst vdcWalshConst; positivity
        linarith
      · rw [ite_eq_right hcc, zero_add]
        by_cases hgood_all : ∀ ε : Fin j.1 → Bool,
            ¬ isDilAxisBadK (π j) c a hstar j₀ D₀ Wstar y_min δ
              (monicOfDegLT (K := K) n' (x + bitShiftSum us (ε ∘ Fin.cast hlen))).1
        · have hR_j : r₀ + L * 2 ^ j.1 * (hstar + D₀ + 3 * δ) ≤ mW / 2 :=
            (Nat.add_le_add_left (Nat.mul_le_mul_right (hstar + D₀ + 3 * δ) hKeff_le) r₀).trans hRdeg_bd
          have hpack_j : 2 * (L * 2 ^ j.1) * (dD + δ) < (4 * (L * 2 ^ j.1) + 1) * (mW - j₀ + 1) := by
            have h1 : 2 * (dD + δ) ≤ 4 * (mW - j₀ + 1) := by omega
            have h2 := Nat.mul_le_mul_left (L * 2 ^ j.1) h1
            have h3 : 2 * (L * 2 ^ j.1) * (dD + δ) = L * 2 ^ j.1 * (2 * (dD + δ)) := by ring
            have h4 : (4 * (L * 2 ^ j.1) + 1) * (mW - j₀ + 1) =
                L * 2 ^ j.1 * (4 * (mW - j₀ + 1)) + (mW - j₀ + 1) := by ring
            omega
          have hE_j : vdcExpThreshold (4 * (L * 2 ^ j.1)) A ≤ E_A := by
            refine le_trans ?_ hE_thresh
            unfold vdcExpThreshold
            exact Nat.add_le_add_right (Nat.mul_le_mul_left (2 * A)
              (Nat.pow_le_pow_right (by decide) (by dsimp only [K_top] at hKeff_le; omega))) 8
          have hRm_j : (qK K : ℝ) ^ (-((mW - 2 * (r₀ + L * 2 ^ j.1 * (hstar + D₀ + 3 * δ)) : ℕ) : ℤ)) ≤
              (mW : ℝ) ^ (-(E_A : ℤ)) := by
            refine le_trans ?_ hR_m
            rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
            exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1
              (Nat.sub_le_sub_left (Nat.mul_le_mul_left 2
                (Nat.add_le_add_left (Nat.mul_le_mul_right (hstar + D₀ + 3 * δ) hKeff_le) r₀)) mW))
          have hfib := good_fibre_avg_le_genLam_dil hL hodd hmW hmW48 hj01 (by omega) (by omega) hDrem_lo hslack hj0_qtr
            hWstar hymin hymin_hi hR_j hpack_j hdDδ_le hE_j
            (by dsimp only [K_top] at hKeff_le; omega) hj0_m hRm_j
            hmW16_m (π j) (hπm j) (hπi j) (hπd j) c a hcm hcδ ha_lt us hlen x hgood_all hcc
          have hfib' := hfib.trans (div_le_div_of_nonneg_right hKeff_vdc_le (by positivity))
          exact (mul_le_mul hdel_le1 hfib' (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        · push Not at hgood_all
          obtain ⟨ε, hbad_ε⟩ := hgood_all
          have hdel0 : deltaListR us (fun x => 1 - E j x) x = 0 := by
            rw [deltaListR_eq_prod_bits]
            refine Finset.prod_eq_zero (Finset.mem_univ (ε ∘ Fin.cast hlen)) ?_
            dsimp only [E, dilAxisBadIndK]; rw [ite_eq_left hbad_ε]; ring
          rw [hdel0, abs_zero, zero_mul]
          unfold vdcPowConst vdcTailConst vdcWalshConst; positivity
    have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
      List.prod_nonneg (fun _ ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; positivity)
    have hprod_one : (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * ((listProd Ys).card : ℝ) = 1 := by
      rw [card_listProd]; clear hcs hpt_us_x
      induction Ys with
      | nil => simp
      | cons Y Zs ih =>
        simp only [List.map_cons, List.prod_cons]
        have hYp : (0 : ℝ) < (subgroupCard Y : ℝ) := by exact_mod_cast subgroupCard_pos Y
        calc (1 / (subgroupCard Y : ℝ) * (Zs.map (fun Z => 1 / (subgroupCard Z : ℝ))).prod) *
              ((subgroupCard Y : ℝ) * (Zs.map (fun Z => (subgroupCard Z : ℝ))).prod)
            = ((1 / (subgroupCard Y : ℝ)) * (subgroupCard Y : ℝ)) *
              ((Zs.map (fun Z => 1 / (subgroupCard Z : ℝ))).prod * (Zs.map (fun Z => (subgroupCard Z : ℝ))).prod) := by ring
          _ = 1 := by rw [one_div_mul_cancel hYp.ne', ih, one_mul]
    have hGpos : (0 : ℝ) < (Fintype.card (degreeLT K n') : ℝ) := by
      rw [card_degreeLTK, Nat.cast_pow]; exact pow_pos hqpos n'
    have hcc_bd := dil_cross_collision_avg_le j hodd hmW (by omega) hHlt hδr0H h2r0
      h d_tup c a hinj hDm hDdeg hdc hda hcm hcδ hh_H ha_lt π hπm hπi hπd hdet2_ne
    have hpow2_bd : |(∑ x : degreeLT K n', dilCorrIntegrandK c a n' x * (1 - E j x) * (steps.map (fun p => p.2 x)).prod) /
        (Fintype.card (degreeLT K n') : ℝ)| ^ (2 ^ j.1) ≤ B_top := by
      calc _ ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
              ∑ us ∈ listProd Ys, (1 / (Fintype.card (degreeLT K n') : ℝ)) *
                ∑ x : degreeLT K n',
                  ((if hlen : us.length = j.1 then
                      (if hasDilCrossCollK (π j) c a j₀ us hlen x then (1 : ℝ) else 0)
                    else 0) + vdcPowConst (4 * K_top) 1 (2 * K_top) / (mW : ℝ) ^ A) :=
            hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun us hus =>
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hpt_us_x us hus x)) (by positivity))) hprod_nn)
        _ = (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
              (∑ us ∈ listProd Ys, (1 / (Fintype.card (degreeLT K n') : ℝ)) *
                ∑ x : degreeLT K n', (if hlen : us.length = j.1 then
                    (if hasDilCrossCollK (π j) c a j₀ us hlen x then (1 : ℝ) else 0) else 0)) +
            vdcPowConst (4 * K_top) 1 (2 * K_top) / (mW : ℝ) ^ A := by
            simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← mul_assoc, one_div_mul_cancel hGpos.ne', one_mul, Finset.sum_add_distrib, mul_add]
            congr 1; rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hprod_one, one_mul]
        _ ≤ (((L * 2 ^ j.1 : ℕ) : ℝ) ^ 2) * ((dD + δ : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) +
              vdcPowConst (4 * K_top) 1 (2 * K_top) / (mW : ℝ) ^ A :=
            add_le_add hcc_bd le_rfl
        _ ≤ B_top := by
            have hKeff_R : ((L * 2 ^ j.1 : ℕ) : ℝ) ≤ (K_top : ℝ) := Nat.cast_le.mpr hKeff_le
            exact add_le_add (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hKeff_R 2)
                (Nat.cast_nonneg _)) (zpow_nonneg hqpos.le _)) le_rfl
    set T_j := |(∑ x : degreeLT K n', dilCorrIntegrandK c a n' x * (1 - E j x) * (steps.map (fun p => p.2 x)).prod) /
        (Fintype.card (degreeLT K n') : ℝ)|
    have hTj_le1 : T_j ≤ 1 := by
      dsimp only [T_j]
      rw [abs_div, abs_of_pos hGpos, div_le_one hGpos]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun x _ => ?_)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]))
      rw [abs_mul, abs_mul, hprod_steps x, Finset.abs_prod]
      have h1 := abs_dilCorrIntegrandK_le_one c a n' x
      have h2 : |1 - E j x| ≤ 1 := by dsimp only [E, dilAxisBadIndK]; split_ifs <;> norm_num
      have h3 : ∏ l : Fin j.1, |E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x| ≤ 1 :=
        (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun _ _ => abs_dilAxisBadIndK_le_one _ _ _ _ _ _ _ _ _ _ x)).trans_eq Finset.prod_const_one
      have h12 : |dilCorrIntegrandK c a n' x| * |1 - E j x| ≤ 1 :=
        (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      exact (mul_le_mul h12 h3 (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) zero_le_one).trans_eq (mul_one 1)
    have hTj_pow : T_j ^ (2 ^ (d - 1)) ≤ B_top := by
      calc T_j ^ (2 ^ (d - 1)) ≤ T_j ^ (2 ^ j.1) := pow_le_pow_of_le_one (abs_nonneg _) hTj_le1 hpow2_le
        _ ≤ B_top := hpow2_bd
    have hroot := Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) hTj_pow
      (by positivity : (0 : ℝ) ≤ 1 / ((2 ^ (d - 1) : ℕ) : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
      mul_one_div_cancel (by positivity : ((2 ^ (d - 1) : ℕ) : ℝ) ≠ 0), Real.rpow_one] at hroot
    exact hroot
  have hsum_good : (∑ j : Fin d,
      |(∑ x : degreeLT K n', dilCorrIntegrandK c a n' x *
          (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) /
        (Fintype.card (degreeLT K n') : ℝ)|) ≤
      (d : ℝ) * (B_top ^ (1 / ((2 ^ (d - 1) : ℕ) : ℝ))) := by
    calc _ ≤ ∑ _j : Fin d, (B_top ^ (1 / ((2 ^ (d - 1) : ℕ) : ℝ))) :=
          Finset.sum_le_sum (fun j _ => hgood_j j)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hrem_eq] at htel
  linarith only [htel, hsum_good, hrem_bd]

/-! ## Section 4: Unified Clean Dilated Wrapper (MF-3 & MF-4) -/

omit [Field K] [Fintype K] [CharP K 2] in
private theorem vdcPowConst_le_two_pow_34 {K_top : ℕ} (hK : 1 ≤ K_top) :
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
  push_cast at htail ⊢; linarith

private theorem qpow_neg_le_pow_neg_of_log_34 {mW n' E_A e : ℕ}
    (hmW1 : 1 ≤ mW) (hmWn : mW ≤ n') (he : E_A * (Nat.log 2 n' + 1) ≤ e) :
    (qK K : ℝ) ^ (-(e : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)) := by
  have hmWpos : (0 : ℝ) < (mW : ℝ) := by exact_mod_cast (by omega : 0 < mW)
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  refine inv_anti₀ (pow_pos hmWpos E_A) ?_
  have h1 : mW ≤ qK K ^ (Nat.log 2 n' + 1) := by
    calc mW ≤ n' := hmWn
      _ ≤ 2 ^ (Nat.log 2 n' + 1) := le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n')
      _ ≤ qK K ^ (Nat.log 2 n' + 1) := Nat.pow_le_pow_left (two_le_qK (K := K)) _
  have h2 : mW ^ E_A ≤ qK K ^ e := by
    calc mW ^ E_A ≤ (qK K ^ (Nat.log 2 n' + 1)) ^ E_A := Nat.pow_le_pow_left h1 E_A
      _ = qK K ^ ((Nat.log 2 n' + 1) * E_A) := (pow_mul _ _ _).symm
      _ ≤ qK K ^ e := Nat.pow_le_pow_right (le_trans (by decide) (two_le_qK (K := K))) (by rw [mul_comm]; exact he)
  exact_mod_cast h2

set_option maxHeartbeats 200000 in
/-- **Unified Clean Dilated Parameter-to-Decay Wrapper (MF-3 & MF-4)**:
Instantiates `Part32c1.exists_generic_directions` (tuple-independent `π` depending only on `h`),
`abs_dilatedCorrK_le_of_params`, `detMertensSum_mul_le`, `exp_detMertensSum_monic_le` (MF-3),
and `detMertensSum_le`, giving a clean explicit bound on `|dilatedCorrK K c a n'|` with ZERO `q^δ` loss! -/
theorem abs_dilatedCorrK_le_clean {L d n' δ j₀ : ℕ}
    (hL : 1 ≤ L) (hd : 1 ≤ d)
    (h d_tup c a : Fin L → K[X]) {D r_res : K[X]}
    (hinj : Function.Injective h) (Hmax : ℕ) (hH : ∀ i, (h i).natDegree ≤ Hmax)
    (hDm : D.Monic) (hDdeg : D.natDegree = δ)
    (hdc : ∀ i, d_tup i * c i = D) (hda : ∀ i, (d_tup i) ^ 2 * a i = r_res + h i)
    (hcm : ∀ i, (c i).Monic) (hcδ : ∀ i, (c i).natDegree ≤ δ)
    (ha_deg : ∀ i, (a i).natDegree ≤ max (2 * δ) Hmax)
    (h4096 : 4096 ≤ n') (h16d : 16 * d ≤ n') (h16δ : 16 * δ ≤ n')
    (h16r0 : 16 * r0Target d L Hmax (decide (Even n')) ≤ n')
    (hj0_lo : 2 * vdcExpThreshold (4 * (L * 2 ^ (d - 1))) (2 * d * 2 ^ (d - 1)) * (Nat.log 2 n' + 1) +
        16 * (3 * (4 * (L * 2 ^ (d - 1))) + 3) + 2 * r0Target d L Hmax (decide (Even n')) + δ + Hmax + 10 ≤ j₀)
    (h32dj0 : 32 * d * j₀ ≤ n')
    (h32R : 32 * (L * 2 ^ (d - 1)) * (4 * j₀ + 4 * qK K * j₀ ^ 2 + 3 * δ) ≤ n')
    (h1024E : 1024 * vdcExpThreshold (4 * (L * 2 ^ (d - 1))) (2 * d * 2 ^ (d - 1)) * (Nat.log 2 n' + 1) ≤ n') :
    let r₀ := r0Target d L Hmax (decide (Even n'))
    let jMin := Nat.log 2 (2 * d) + 1
    let B_det := d ^ 3 * L ^ 3 * (5 * r₀ + Hmax + 1)
    let T_det := max jMin (Nat.log 2 (B_det + 1) + 1)
    |dilatedCorrK (K := K) c a n'| ≤
      ((d : ℝ) * (2 : ℝ) ^ (24 * L + 11) + 25 * (d : ℝ) * (L : ℝ)) * (4 / (n' : ℝ)) ^ (2 * d) +
      2 * (16 * Real.exp 11 * (L : ℝ) * (d : ℝ) * (T_det : ℝ) *
        ((δ + 1 : ℕ) : ℝ) * ((r₀ + δ + j₀ + 1 : ℕ) : ℝ) / (n' : ℝ)) ^ d := by
  intro r₀ jMin B_det T_det
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hq2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hn_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (by omega : 0 < n')
  set K_top := L * 2 ^ (d - 1)
  set A := 2 * d * 2 ^ (d - 1)
  set E_A := vdcExpThreshold (4 * K_top) A
  set dD := (n' + r₀ - 1) / 2
  set mW := n' - dD
  set hstar := 4 * j₀
  set D₀ := 4 * qK K * j₀ ^ 2
  set Wstar := r₀ + δ + j₀
  set z := n' / (16 * d)
  set Dsieve := 2 * d * z
  set y_min := z + 1
  have hKtop1 : 1 ≤ K_top := Nat.mul_pos hL (Nat.pos_of_ne_zero (by positivity))
  have hHlt : Hmax < r₀ := Hmax_lt_r0Target d L Hmax (decide (Even n'))
  have hpar := r0Target_parity d L Hmax (decide (Even n'))
  have hodd : n' + r₀ = 2 * dD + 1 := by
    by_cases hev : Even n'
    · have hpar1 : r₀ % 2 = 1 := by simpa [r₀, hev] using hpar
      have hn0 : n' % 2 = 0 := Nat.even_iff.mp hev
      dsimp only [dD]; omega
    · have hpar0 : r₀ % 2 = 0 := by simpa [r₀, hev] using hpar
      have hn1 : n' % 2 = 1 := Nat.mod_two_ne_zero.mp (fun h0 => hev (Nat.even_iff.mpr h0))
      dsimp only [dD]; omega
  have hmW_add : dD + mW = n' := by dsimp only [mW, dD]; omega
  have h4mW_ge : n' ≤ 4 * mW := by omega
  have hmW_le : mW ≤ n' := by omega
  have hmW48 : 48 ≤ mW := by omega
  have hmW_pos : (0 : ℝ) < (mW : ℝ) := by exact_mod_cast (by omega : 0 < mW)
  have hmW_ge1 : (1 : ℝ) ≤ (mW : ℝ) := by exact_mod_cast (by omega : 1 ≤ mW)
  have hDpos : 1 ≤ Dsieve := by
    have hz1 : 1 ≤ z := Nat.div_pos h16d (by omega)
    dsimp only [Dsieve]; exact Nat.mul_pos (by omega) hz1
  have hjMin_le_j0 : jMin ≤ j₀ := by
    have hlog_le : Nat.log 2 (2 * d) ≤ 2 * d := Nat.log_le_self 2 (2 * d)
    have h2d_le : d ≤ 2 ^ (d - 1) := by have h1 := Nat.lt_two_pow_self (n := d - 1); omega
    have h2d_le_K : 2 * d ≤ 2 * K_top := by have : d ≤ K_top := h2d_le.trans (Nat.le_mul_of_pos_left _ hL); omega
    dsimp only [jMin]; omega
  have hj0_le_z : j₀ ≤ z := by
    dsimp only [z]
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    have h1 : j₀ * (16 * d) ≤ 32 * d * j₀ := by
      have : j₀ * (16 * d) = 16 * (d * j₀) := by ring
      have : 32 * d * j₀ = 32 * (d * j₀) := by ring
      omega
    exact h1.trans h32dj0
  have hbudget : 2 * (d * Wstar + 2 * Dsieve) ≤ n' := by
    have h1 : 16 * d * z ≤ n' := Nat.mul_div_le n' (16 * d)
    have h4D : 4 * Dsieve * 2 = 16 * d * z := by dsimp only [Dsieve]; ring
    have h2 : 4 * Dsieve ≤ n' / 2 := by omega
    have h3 : 2 * d * Wstar ≤ n' / 4 := by
      have hW3 : Wstar ≤ 3 * j₀ := by dsimp only [Wstar]; omega
      have hWmul : 2 * d * Wstar ≤ 6 * d * j₀ := by
        calc 2 * d * Wstar ≤ 2 * d * (3 * j₀) := Nat.mul_le_mul_left _ hW3
          _ = 6 * d * j₀ := by ring
      have h4le : 4 * (6 * d * j₀) ≤ 32 * d * j₀ := by
        have : 4 * (6 * d * j₀) = 24 * (d * j₀) := by ring
        have : 32 * d * j₀ = 32 * (d * j₀) := by ring
        omega
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
        (by rw [mul_comm]; exact (Nat.mul_le_mul_left 4 hWmul).trans (h4le.trans h32dj0))
    have hcomb : 2 * (d * Wstar + 2 * Dsieve) = 2 * d * Wstar + 4 * Dsieve := by ring
    omega
  have hjMin_gt : 2 * d < qK K ^ jMin := by
    calc 2 * d < 2 ^ jMin := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * d)
      _ ≤ qK K ^ jMin := Nat.pow_le_pow_left (two_le_qK (K := K)) jMin
  have hR_mul : 32 * (K_top * (hstar + D₀ + 3 * δ)) ≤ n' := by rw [← mul_assoc]; exact h32R
  have hDrem_lo : (mW + 1) / 2 + hstar + D₀ + 3 * δ + 1 ≤ mW := by
    have h1 : hstar + D₀ + 3 * δ ≤ K_top * (hstar + D₀ + 3 * δ) := Nat.le_mul_of_pos_left _ hKtop1
    have h2 : 32 * (hstar + D₀ + 3 * δ) ≤ n' := (Nat.mul_le_mul_left 32 h1).trans hR_mul
    omega
  have hj0_mul : 32 * j₀ ≤ n' := by
    have : 32 * j₀ ≤ 32 * d * j₀ := by
      calc 32 * j₀ = 32 * 1 * j₀ := by ring
        _ ≤ 32 * d * j₀ := Nat.mul_le_mul_right j₀ (Nat.mul_le_mul_left 32 hd)
    exact this.trans h32dj0
  have hz_mul : 16 * z ≤ n' := by
    have h1 : 16 * d * z ≤ n' := Nat.mul_div_le n' (16 * d)
    have h2 : 16 * z ≤ 16 * d * z := by
      calc 16 * z = 16 * 1 * z := by ring
        _ ≤ 16 * d * z := Nat.mul_le_mul_right z (Nat.mul_le_mul_left 16 hd)
    exact h2.trans h1
  have hymin_le : y_min ≤ mW / 2 - j₀ := by dsimp only [y_min]; omega
  have hD0j0 : D₀ + j₀ ≤ dD := by
    have h1 : hstar + D₀ + 3 * δ ≤ K_top * (hstar + D₀ + 3 * δ) := Nat.le_mul_of_pos_left _ hKtop1
    have h2 : 32 * (hstar + D₀ + 3 * δ) ≤ n' := (Nat.mul_le_mul_left 32 h1).trans hR_mul
    omega
  have hE_mul : 1024 * (E_A * (Nat.log 2 n' + 1)) ≤ n' := by rw [← mul_assoc]; exact h1024E
  have hj0_m : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)) :=
    qpow_neg_le_pow_neg_of_log_34 (by omega) hmW_le (by
      have h2E : 2 * (E_A * (Nat.log 2 n' + 1)) = 2 * E_A * (Nat.log 2 n' + 1) := by ring
      omega)
  have hR_m : (qK K : ℝ) ^ (-((mW - 2 * (r₀ + K_top * (hstar + D₀ + 3 * δ)) : ℕ) : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)) :=
    qpow_neg_le_pow_neg_of_log_34 (by omega) hmW_le (by omega)
  have hmW16_m : (qK K : ℝ) ^ (-((mW / 16 : ℕ) : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)) :=
    qpow_neg_le_pow_neg_of_log_34 (by omega) hmW_le
      ((Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr (by rw [mul_comm]; omega))
  -- Tuple-independent generic directions `π : Fin d → K[X]` via `Part32c1`
  obtain ⟨π, hπ_all, _, hdet2, hdet3⟩ := exists_generic_directions (K := K) hd hL h hinj hH (decide (Even n'))
  have hj0_lo' : 16 * (3 * (4 * K_top) + 3) + 2 * r₀ + δ + Hmax + 10 ≤ j₀ := by
    have h1 : 2 * E_A * (Nat.log 2 n' + 1) + 16 * (3 * (4 * K_top) + 3) + 2 * r₀ + δ + Hmax + 10 ≤ j₀ := hj0_lo
    have h0 : 0 ≤ 2 * E_A * (Nat.log 2 n' + 1) := Nat.zero_le _
    linarith only [h1, h0]
  have hRdeg_bd : r₀ + K_top * (hstar + D₀ + 3 * δ) ≤ mW / 2 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by
      have h1 : 4 * r₀ ≤ mW := by linarith only [h16r0, h4mW_ge]
      have h2 : 8 * (K_top * (hstar + D₀ + 3 * δ)) ≤ mW := by linarith only [hR_mul, h4mW_ge]
      linarith only [h1, h2])
  have hB2_gap : 16 * (3 * (4 * K_top) + 3) ≤ j₀ := by linarith only [hj0_lo']
  have hj0_qtr : j₀ ≤ mW / 4 := (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by linarith only [hj0_mul, h4mW_ge])
  have ha_lt : ∀ i : Fin L, (a i).natDegree < n' := fun i => by
    have h1 := ha_deg i
    have hmax : max (2 * δ) Hmax ≤ 2 * δ + Hmax := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    linarith only [h1, hmax, h16δ, h16r0, hHlt, h4096]
  have ha_ax_lt : ∀ (j : Fin d) (i : Fin L), (axisD (π j) (a i)).natDegree < dD := fun j i => by
    have h1 := axisD_natDegree_le (le_of_eq (hπ_all j).2.2) (ha_deg i)
    have hmax : max (2 * δ) Hmax ≤ 2 * δ + Hmax := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    linarith only [h1, hmax, h16δ, h16r0, hHlt, hodd, h4096]
  have hn'pos : 0 < n' := Nat.lt_of_lt_of_le (by decide) h4096
  have hj01 : 1 ≤ j₀ := by linarith only [hj0_lo']
  have hjMin1 : 1 ≤ jMin := Nat.succ_pos _
  have hzy : z < y_min := Nat.lt_succ_self z
  have hδdD : δ ≤ dD := by linarith only [h16δ, hodd, h4096]
  have hδr0H : δ + r₀ + Hmax ≤ j₀ := by linarith only [hj0_lo']
  have h2r0 : 2 * r₀ ≤ j₀ := by linarith only [hj0_lo']
  have hslack : 2 * (dD + δ) + 6 * j₀ < 3 * mW := by
    have h2mW : 2 * mW + r₀ = n' + 1 := by linarith only [hodd, hmW_add]
    have h1 : dD ≤ mW + r₀ := by linarith only [hodd, hmW_add]
    have h15n : 15 * n' ≤ 32 * mW := by linarith only [h2mW, h16r0, h4096]
    have hr : 15 * r₀ ≤ 2 * mW := by linarith only [h16r0, h15n]
    have hδ : 15 * δ ≤ 2 * mW := by linarith only [h16δ, h15n]
    have hj : 15 * j₀ ≤ mW := by linarith only [hj0_mul, h15n]
    linarith only [h1, hr, hδ, hj, hmW48]
  have hymin_hi : y_min ≤ mW - j₀ := le_trans hymin_le (Nat.sub_le_sub_right (Nat.div_le_self mW 2) j₀)
  have hdDδ_le : dD + δ ≤ 2 * mW := by
    have h1 : dD ≤ mW + r₀ := by linarith only [hodd, hmW_add]
    have h2 : 4 * r₀ ≤ mW := by linarith only [h16r0, h4mW_ge]
    have h3 : 4 * δ ≤ mW := by linarith only [h16δ, h4mW_ge]
    linarith only [h1, h2, h3]
  have hmaster := abs_dilatedCorrK_le_of_params (K := K) (L := L) (d := d) (n' := n')
    (r₀ := r₀) (dD := dD) (mW := mW) (δ := δ) (hstar := hstar) (j₀ := j₀) (D₀ := D₀)
    (Wstar := Wstar) (y_min := y_min) (Dsieve := Dsieve) (z := z) (jMin := jMin)
    (A := A) (E_A := E_A) (Hmax := Hmax)
    hL hd hDpos hmW48 hn'pos hj01 hjMin1 (hjMin_le_j0.trans hj0_le_z)
    (le_refl _) hzy hbudget hjMin_gt hodd hmW_add hδdD hD0j0 hHlt
    hδr0H h2r0 hDrem_lo hslack hj0_qtr (le_refl _) hymin_le hymin_hi
    hRdeg_bd hdDδ_le (le_refl _) hB2_gap hj0_m hR_m hmW16_m
    h d_tup c a hinj hDm hDdeg hdc hda hcm hcδ hH ha_lt
    π (fun j => (hπ_all j).1) (fun j => (hπ_all j).2.1) (fun j => (hπ_all j).2.2) ha_ax_lt hdet2 hdet3
  -- Bound Term 1 (Good-fibre VdC + dilated cross-collision)
  have hinv_mW_le : (1 : ℝ) / (mW : ℝ) ≤ 4 / (n' : ℝ) := by
    rw [div_le_div_iff₀ hmW_pos hn_pos, one_mul]; exact_mod_cast h4mW_ge
  have hEA_ge_A1 : A + 1 ≤ E_A := by
    unfold E_A vdcExpThreshold
    have h1 : A ≤ 2 * A * 2 ^ (3 * (4 * K_top) + 1) :=
      le_trans (by omega : A ≤ 2 * A) (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
    omega
  have hEA_ge_2d1 : 2 * d + 1 ≤ E_A := by
    have : 2 * d ≤ A := by dsimp only [A]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by positivity))
    omega
  have hBtop_le : (K_top : ℝ) ^ 2 * ((dD + δ : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) +
      vdcPowConst (4 * K_top) 1 (2 * K_top) / (mW : ℝ) ^ A ≤
      (2 : ℝ) ^ (24 * K_top + 11) / (mW : ℝ) ^ A := by
    have hcc : (K_top : ℝ) ^ 2 * ((dD + δ : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤
        (2 : ℝ) ^ (24 * K_top + 10) / (mW : ℝ) ^ A := by
      have h1 : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (mW : ℝ) ^ (-((A + 1 : ℕ) : ℤ)) := by
        refine hj0_m.trans ?_
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos hmW_pos _) (pow_le_pow_right₀ hmW_ge1 hEA_ge_A1)
      have h2 : ((dD + δ : ℕ) : ℝ) * (mW : ℝ) ^ (-((A + 1 : ℕ) : ℤ)) ≤ 2 / (mW : ℝ) ^ A := by
        rw [zpow_neg, zpow_natCast, pow_succ', mul_inv, ← mul_assoc, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (pow_nonneg hmW_pos.le A))
        rw [← div_eq_mul_inv, div_le_iff₀ hmW_pos]
        exact_mod_cast (by omega : dD + δ ≤ 2 * mW)
      have hK2 : (K_top : ℝ) ^ 2 * 2 ≤ (2 : ℝ) ^ (24 * K_top + 10) := by
        have hKp : (K_top : ℝ) ≤ (2 : ℝ) ^ K_top := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
        calc (K_top : ℝ) ^ 2 * 2 ≤ ((2 : ℝ) ^ K_top) ^ 2 * 2 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hKp 2) (by norm_num)
          _ = (2 : ℝ) ^ (2 * K_top + 1) := by rw [← pow_mul, ← pow_succ]; congr 1; ring
          _ ≤ (2 : ℝ) ^ (24 * K_top + 10) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc (K_top : ℝ) ^ 2 * ((dD + δ : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ))
          ≤ (K_top : ℝ) ^ 2 * (((dD + δ : ℕ) : ℝ) * (mW : ℝ) ^ (-((A + 1 : ℕ) : ℤ))) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) (sq_nonneg _)
        _ ≤ (K_top : ℝ) ^ 2 * (2 / (mW : ℝ) ^ A) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = ((K_top : ℝ) ^ 2 * 2) / (mW : ℝ) ^ A := by ring
        _ ≤ (2 : ℝ) ^ (24 * K_top + 10) / (mW : ℝ) ^ A :=
            div_le_div_of_nonneg_right hK2 (pow_nonneg hmW_pos.le A)
    have hvdc := div_le_div_of_nonneg_right (vdcPowConst_le_two_pow_34 hKtop1) (pow_nonneg hmW_pos.le A)
    have hadd : (2 : ℝ) ^ (24 * K_top + 10) / (mW : ℝ) ^ A + (2 : ℝ) ^ (24 * K_top + 10) / (mW : ℝ) ^ A =
        (2 : ℝ) ^ (24 * K_top + 11) / (mW : ℝ) ^ A := by rw [← add_div, ← two_mul, ← pow_succ']
    linarith only [hcc, hvdc, hadd]
  have hterm1 : (d : ℝ) * (((K_top : ℝ) ^ 2 * ((dD + δ : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) +
      vdcPowConst (4 * K_top) 1 (2 * K_top) / (mW : ℝ) ^ A) ^ (1 / ((2 ^ (d - 1) : ℕ) : ℝ))) ≤
      (d : ℝ) * (2 : ℝ) ^ (24 * L + 11) * (4 / (n' : ℝ)) ^ (2 * d) := by
    have hroot := Real.rpow_le_rpow (by unfold vdcPowConst vdcTailConst vdcWalshConst; positivity) hBtop_le
      (by positivity : (0 : ℝ) ≤ 1 / ((2 ^ (d - 1) : ℕ) : ℝ))
    have h2d_pos : (0 : ℝ) < ((2 ^ (d - 1) : ℕ) : ℝ) := by positivity
    have hnum_root : ((2 : ℝ) ^ (24 * K_top + 11)) ^ (1 / ((2 ^ (d - 1) : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (24 * L + 11) := by
      rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast (2 : ℝ)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [mul_one_div, div_le_iff₀ h2d_pos]
      have hge1 : (1 : ℝ) ≤ ((2 ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      have hKeq : (K_top : ℝ) = (L : ℝ) * ((2 ^ (d - 1) : ℕ) : ℝ) := by dsimp only [K_top]; push_cast; rfl
      push_cast at hge1 hKeq ⊢; rw [hKeq]; nlinarith only [hge1]
    have hden_root : ((mW : ℝ) ^ A) ^ (1 / ((2 ^ (d - 1) : ℕ) : ℝ)) = (mW : ℝ) ^ (2 * d) := by
      rw [← Real.rpow_natCast (mW : ℝ), ← Real.rpow_mul hmW_pos.le, ← Real.rpow_natCast (mW : ℝ)]
      congr 1; dsimp only [A]; push_cast; field_simp [h2d_pos.ne']
    have hBroot : (((2 : ℝ) ^ (24 * K_top + 11)) / (mW : ℝ) ^ A) ^ (1 / ((2 ^ (d - 1) : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (24 * L + 11) * (4 / (n' : ℝ)) ^ (2 * d) := by
      rw [Real.div_rpow (by positivity) (by positivity), hden_root, div_eq_mul_inv, ← inv_pow, ← one_div]
      exact mul_le_mul hnum_root (pow_le_pow_left₀ (by positivity) hinv_mW_le (2 * d)) (by positivity) (by positivity)
    calc _ ≤ (d : ℝ) * ((2 : ℝ) ^ (24 * L + 11) * (4 / (n' : ℝ)) ^ (2 * d)) :=
          mul_le_mul_of_nonneg_left (hroot.trans hBroot) (Nat.cast_nonneg d)
      _ = _ := by ring
  -- Bound Term 2 (MF-4: `sqfull` + `δ * q^{-(dD-δ)/2}` + `smooth` ≤ `25 * d * L * (4 / n')^(2*d)`)
  have hq_inv_le : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (4 / (n' : ℝ)) ^ (2 * d) := by
    calc (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (mW : ℝ) ^ (-(E_A : ℤ)) := hj0_m
      _ ≤ (mW : ℝ) ^ (-((2 * d : ℕ) : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (pow_pos hmW_pos _) (pow_le_pow_right₀ hmW_ge1 (by omega))
      _ = (1 / (mW : ℝ)) ^ (2 * d) := by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      _ ≤ (4 / (n' : ℝ)) ^ (2 * d) := pow_le_pow_left₀ (by positivity) hinv_mW_le (2 * d)
  have hsqf_le : (qK K : ℝ) ^ (-(hstar : ℝ) / 2) ≤ (4 / (n' : ℝ)) ^ (2 * d) := by
    have heq : -(hstar : ℝ) / 2 = -((2 * j₀ : ℕ) : ℝ) := by dsimp only [hstar]; push_cast; ring
    rw [heq]
    have hle1 : (qK K : ℝ) ^ (-((2 * j₀ : ℕ) : ℝ)) ≤ (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
      rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hq2]) (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) j₀])
    exact hle1.trans hq_inv_le
  have hδ_tail_le : (δ : ℝ) * (qK K : ℝ) ^ (-((dD - δ : ℕ) : ℝ) / 2) ≤ (4 / (n' : ℝ)) ^ (2 * d) := by
    have hexp : -((dD - δ : ℕ) : ℝ) / 2 ≤ -((mW / 16 : ℕ) : ℝ) := by
      have hnat : 2 * (mW / 16) ≤ dD - δ := by omega
      have hR : (2 : ℝ) * ((mW / 16 : ℕ) : ℝ) ≤ ((dD - δ : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hq_le : (qK K : ℝ) ^ (-((dD - δ : ℕ) : ℝ) / 2) ≤ (mW : ℝ) ^ (-((2 * d + 1 : ℕ) : ℤ)) := by
      calc (qK K : ℝ) ^ (-((dD - δ : ℕ) : ℝ) / 2)
          ≤ (qK K : ℝ) ^ (-((mW / 16 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hq2]) hexp
        _ = (qK K : ℝ) ^ (-((mW / 16 : ℕ) : ℤ)) := by rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
        _ ≤ (mW : ℝ) ^ (-(E_A : ℤ)) := hmW16_m
        _ ≤ (mW : ℝ) ^ (-((2 * d + 1 : ℕ) : ℤ)) := by
            rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
            exact inv_anti₀ (pow_pos hmW_pos _) (pow_le_pow_right₀ hmW_ge1 hEA_ge_2d1)
    have hδmW : (δ : ℝ) ≤ (mW : ℝ) := by exact_mod_cast (by omega : δ ≤ mW)
    calc (δ : ℝ) * (qK K : ℝ) ^ (-((dD - δ : ℕ) : ℝ) / 2)
        ≤ (mW : ℝ) * (mW : ℝ) ^ (-((2 * d + 1 : ℕ) : ℤ)) :=
          mul_le_mul hδmW hq_le (Real.rpow_nonneg hqpos.le _) hmW_pos.le
      _ = (1 / (mW : ℝ)) ^ (2 * d) := by
          rw [zpow_neg, zpow_natCast, pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hmW_pos.ne', one_mul, one_div, inv_pow]
      _ ≤ (4 / (n' : ℝ)) ^ (2 * d) := pow_le_pow_left₀ (by positivity) hinv_mW_le (2 * d)
  have hsm_le : (qK K : ℝ) ^ (-(D₀ : ℝ) / (j₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ)) ≤
      (4 / (n' : ℝ)) ^ (2 * d) := by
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
  have hterm2 : (d : ℝ) * (L : ℝ) * (12 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
      12 * (δ : ℝ) * (qK K : ℝ) ^ (-((dD - δ : ℕ) : ℝ) / 2) +
      (qK K : ℝ) ^ (-(D₀ : ℝ) / (j₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ))) ≤
      25 * (d : ℝ) * (L : ℝ) * (4 / (n' : ℝ)) ^ (2 * d) := by
    have h12δ : 12 * (δ : ℝ) * (qK K : ℝ) ^ (-((dD - δ : ℕ) : ℝ) / 2) ≤ 12 * (4 / (n' : ℝ)) ^ (2 * d) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hδ_tail_le (by norm_num)
    calc _ ≤ (d : ℝ) * (L : ℝ) * (12 * (4 / (n' : ℝ)) ^ (2 * d) + 12 * (4 / (n' : ℝ)) ^ (2 * d) + (4 / (n' : ℝ)) ^ (2 * d)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsqf_le (by norm_num)) h12δ) hsm_le) (by positivity)
      _ = _ := by ring
  -- Bound Term 3 (MF-3: `detMertensSum (D * axisDbad)` splits into `exp(2)*(δ+1)` and `exp(2)*T_det/jMin`, giving `exp 11`)
  have hterm3 : 2 * ((L : ℝ) * Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
      Real.exp (detMertensSum K d jMin (D * axisDbad h π)) ≤
      2 * (16 * Real.exp 11 * (L : ℝ) * (d : ℝ) * (T_det : ℝ) *
        ((δ + 1 : ℕ) : ℝ) * ((r₀ + δ + j₀ + 1 : ℕ) : ℝ) / (n' : ℝ)) ^ d := by
    have hB1 : 1 ≤ B_det := by
      dsimp only [B_det]; exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hd) (Nat.pow_pos hL)) (by omega)
    have hDbad_deg : (axisDbad h π).natDegree ≤ B_det :=
      axisDbad_natDegree_le hd hL hH (fun j => le_of_eq (hπ_all j).2.2)
    have hmert_h := detMertensSum_le (K := K) (d := d) (jMin := jMin) (B := B_det)
      (by dsimp only [jMin]; omega) hB1 (axisDbad_ne_zero h π) hDbad_deg
    have hjMin_pos : (0 : ℝ) < (jMin : ℝ) := by dsimp only [jMin]; positivity
    have hTdet_pos : (0 : ℝ) < (T_det : ℝ) := by
      have : 1 ≤ T_det := le_trans (by dsimp only [jMin]; omega) (le_max_left _ _)
      exact_mod_cast (by omega : 0 < T_det)
    have hexp_h : Real.exp (detMertensSum K d jMin (axisDbad h π)) ≤
        (Real.exp 2 * ((T_det : ℝ) / (jMin : ℝ))) ^ d := by
      calc Real.exp (detMertensSum K d jMin (axisDbad h π))
          ≤ Real.exp ((d : ℝ) * (Real.log ((T_det : ℝ) / (jMin : ℝ)) + 2)) := Real.exp_le_exp.mpr hmert_h
        _ = (Real.exp (Real.log ((T_det : ℝ) / (jMin : ℝ)) + 2)) ^ d := by rw [← Real.exp_nat_mul]
        _ = (Real.exp 2 * ((T_det : ℝ) / (jMin : ℝ))) ^ d := by
            rw [Real.exp_add, Real.exp_log (div_pos hTdet_pos hjMin_pos), mul_comm]
    have hexp_D : Real.exp (detMertensSum K d jMin D) ≤ (Real.exp 2 * ((δ + 1 : ℕ) : ℝ)) ^ d :=
      exp_detMertensSum_monic_le (K := K) (d := d) (jMin := jMin) hjMin1 hDm hDdeg
    have hexp_prod : Real.exp (detMertensSum K d jMin (D * axisDbad h π)) ≤
        (Real.exp 4 * ((T_det : ℝ) / (jMin : ℝ)) * ((δ + 1 : ℕ) : ℝ)) ^ d := by
      have hadd := detMertensSum_mul_le (K := K) (d := d) (jMin := jMin) hDm.ne_zero (axisDbad_ne_zero h π)
      have hexp4 : Real.exp 2 * Real.exp 2 = Real.exp 4 := by rw [← Real.exp_add]; norm_num
      calc Real.exp (detMertensSum K d jMin (D * axisDbad h π))
          ≤ Real.exp (detMertensSum K d jMin D + detMertensSum K d jMin (axisDbad h π)) := Real.exp_le_exp.mpr hadd
        _ = Real.exp (detMertensSum K d jMin D) * Real.exp (detMertensSum K d jMin (axisDbad h π)) := Real.exp_add _ _
        _ ≤ (Real.exp 2 * ((δ + 1 : ℕ) : ℝ)) ^ d * (Real.exp 2 * ((T_det : ℝ) / (jMin : ℝ))) ^ d :=
            mul_le_mul hexp_D hexp_h (Real.exp_pos _).le (by positivity)
        _ = ((Real.exp 2 * ((δ + 1 : ℕ) : ℝ)) * (Real.exp 2 * ((T_det : ℝ) / (jMin : ℝ)))) ^ d := (mul_pow _ _ d).symm
        _ = (Real.exp 4 * ((T_det : ℝ) / (jMin : ℝ)) * ((δ + 1 : ℕ) : ℝ)) ^ d := by
            congr 1; rw [show (Real.exp 2 * ((δ + 1 : ℕ) : ℝ)) * (Real.exp 2 * ((T_det : ℝ) / (jMin : ℝ))) =
              (Real.exp 2 * Real.exp 2) * ((T_det : ℝ) / (jMin : ℝ)) * ((δ + 1 : ℕ) : ℝ) by ring, hexp4]
    have hz1_ge : (n' : ℝ) / (16 * (d : ℝ)) ≤ ((z + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hnat : n' ≤ 16 * d * (z + 1) := by dsimp only [z]; have := Nat.lt_mul_div_succ n' (by omega : 0 < 16 * d); omega
      have hnatR : (n' : ℝ) ≤ ((16 * d * (z + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hnatR ⊢; linarith only [hnatR]
    have hbase : ((L : ℝ) * Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) *
        (Real.exp 4 * ((T_det : ℝ) / (jMin : ℝ)) * ((δ + 1 : ℕ) : ℝ)) ≤
        16 * Real.exp 11 * (L : ℝ) * (d : ℝ) * (T_det : ℝ) * ((δ + 1 : ℕ) : ℝ) * ((r₀ + δ + j₀ + 1 : ℕ) : ℝ) / (n' : ℝ) := by
      have hexp11 : Real.exp 7 * Real.exp 4 = Real.exp 11 := by rw [← Real.exp_add]; norm_num
      have hsimp : ((L : ℝ) * Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) *
          (Real.exp 4 * ((T_det : ℝ) / (jMin : ℝ)) * ((δ + 1 : ℕ) : ℝ)) =
          ((L : ℝ) * Real.exp 11 * (T_det : ℝ) * ((δ + 1 : ℕ) : ℝ) * ((r₀ + δ + j₀ + 1 : ℕ) : ℝ)) / ((z + 1 : ℕ) : ℝ) := by
        dsimp only [Wstar]
        field_simp [hjMin_pos.ne', (by positivity : ((z + 1 : ℕ) : ℝ) ≠ 0)]
        rw [← hexp11]
      rw [hsimp, div_le_div_iff₀ (by positivity) hn_pos]
      have hmul := mul_le_mul_of_nonneg_left hz1_ge
        (by positivity : 0 ≤ 16 * Real.exp 11 * (L : ℝ) * (d : ℝ) * (T_det : ℝ) *
          ((δ + 1 : ℕ) : ℝ) * ((r₀ + δ + j₀ + 1 : ℕ) : ℝ))
      have hcancel : 16 * Real.exp 11 * (L : ℝ) * (d : ℝ) * (T_det : ℝ) *
          ((δ + 1 : ℕ) : ℝ) * ((r₀ + δ + j₀ + 1 : ℕ) : ℝ) * ((n' : ℝ) / (16 * (d : ℝ))) =
          (L : ℝ) * Real.exp 11 * (T_det : ℝ) * ((δ + 1 : ℕ) : ℝ) * ((r₀ + δ + j₀ + 1 : ℕ) : ℝ) * (n' : ℝ) := by
        have hdne : (d : ℝ) ≠ 0 := by positivity
        field_simp [hdne]
      linarith only [hmul, hcancel]
    calc _ ≤ 2 * ((L : ℝ) * Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
          (Real.exp 4 * ((T_det : ℝ) / (jMin : ℝ)) * ((δ + 1 : ℕ) : ℝ)) ^ d :=
          mul_le_mul_of_nonneg_left hexp_prod (by positivity)
      _ = 2 * (((L : ℝ) * Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) *
          (Real.exp 4 * ((T_det : ℝ) / (jMin : ℝ)) * ((δ + 1 : ℕ) : ℝ))) ^ d := by rw [mul_assoc, ← mul_pow]
      _ ≤ 2 * (16 * Real.exp 11 * (L : ℝ) * (d : ℝ) * (T_det : ℝ) *
          ((δ + 1 : ℕ) : ℝ) * ((r₀ + δ + j₀ + 1 : ℕ) : ℝ) / (n' : ℝ)) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase d) (by norm_num)
  calc |dilatedCorrK (K := K) c a n'|
      ≤ (d : ℝ) * (2 : ℝ) ^ (24 * L + 11) * (4 / (n' : ℝ)) ^ (2 * d) +
        25 * (d : ℝ) * (L : ℝ) * (4 / (n' : ℝ)) ^ (2 * d) +
        2 * (16 * Real.exp 11 * (L : ℝ) * (d : ℝ) * (T_det : ℝ) *
          ((δ + 1 : ℕ) : ℝ) * ((r₀ + δ + j₀ + 1 : ℕ) : ℝ) / (n' : ℝ)) ^ d :=
        hmaster.trans (add_le_add (add_le_add hterm1 hterm2) hterm3)
    _ = _ := by ring

end SuperPolyChar2.Part34
