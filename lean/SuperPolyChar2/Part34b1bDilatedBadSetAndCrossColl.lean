/-
Copyright (c) 2026 Changlong Du. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Depends on upstream `Char2Chowla` (`CappuChira/fq-char2-full-chowla-collapse`, MIT license).
-/
import SuperPolyChar2.Part34b1aDilatedSelberg

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Frontier 5A-1 — Part 34b1b: Dilated Bad-Set Density & Dilated Cross-Collision Bounds

Continues `Part34b1aDilatedSelberg` with:
1. Dilated single-axis bad event `isDilAxisBadK` (shifted thresholds `hstar + 2 * δ`, `D₀ + δ`),
   invariance under `axisSubgroupK`, and `d`-way bad-set intersection bound
   `prob_eventSDil_and_all_dilAxisBad_le`.
2. Dilated cross-collision density bound `dil_cross_collision_avg_le`
   (`≤ (L * 2^j)^2 * (dD + δ) * q^{-j₀}`), using Lemma 1.2 Case A identity and Case B linear shift.
-/

namespace SuperPolyChar2.Part34

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2D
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
/-! ## Section 3: Dilated Single-Axis Bad Event & Dilated Cross-Collision Density -/

/-- Dilated single-axis bad event with shifted thresholds `hstar + 2 * δ` and `D₀ + δ`. -/
def isDilAxisBadK {L : ℕ} (π : K[X]) (c a : Fin L → K[X]) (hstar j₀ D₀ Wstar y_min δ : ℕ)
    (G : K[X]) : Prop :=
  ∃ i : Fin L,
    hstar + 2 * δ < (sqfullPartK (axisD π ((c i) ^ 2 * G + a i))).natDegree ∨
    D₀ + δ < (j0SmoothSqfK j₀ (axisD π ((c i) ^ 2 * G + a i))).natDegree ∨
    isRoughEventK Wstar y_min (axisD π ((c i) ^ 2 * G + a i))

/-- Real `{0, 1}` indicator of `isDilAxisBadK` on `degreeLT K n'`. -/
noncomputable def dilAxisBadIndK {L : ℕ} (π : K[X]) (c a : Fin L → K[X])
    (hstar j₀ D₀ Wstar y_min δ n' : ℕ) (x : degreeLT K n') : ℝ :=
  if isDilAxisBadK π c a hstar j₀ D₀ Wstar y_min δ (monicOfDegLT (K := K) n' x).1 then 1 else 0

theorem abs_dilAxisBadIndK_le_one {L : ℕ} (π : K[X]) (c a : Fin L → K[X])
    (hstar j₀ D₀ Wstar y_min δ n' : ℕ) (x : degreeLT K n') :
    |dilAxisBadIndK π c a hstar j₀ D₀ Wstar y_min δ n' x| ≤ 1 := by
  unfold dilAxisBadIndK; split_ifs <;> norm_num

theorem dilAxisBadIndK_inv {L n' mW : ℕ} (π : K[X]) (hdeg : π.natDegree + 2 * mW ≤ n' + 1)
    (c a : Fin L → K[X]) (hstar j₀ D₀ Wstar y_min δ : ℕ)
    (x v : degreeLT K n') (hv : v ∈ axisSubgroupK π hdeg) :
    dilAxisBadIndK π c a hstar j₀ D₀ Wstar y_min δ n' (x + v) =
      dilAxisBadIndK π c a hstar j₀ D₀ Wstar y_min δ n' x := by
  obtain ⟨W, rfl⟩ := hv
  unfold dilAxisBadIndK
  have hax : ∀ i : Fin L,
      axisD π ((c i) ^ 2 * (monicOfDegLT (K := K) n' (x + axisShiftEl π hdeg W)).1 + a i) =
        axisD π ((c i) ^ 2 * (monicOfDegLT (K := K) n' x).1 + a i) := fun i => by
    rw [monicOfDegLT_add]
    exact axisD_dil_shift π (c i) (monicOfDegLT (K := K) n' x).1 (a i) W.1
  exact if_congr (by unfold isDilAxisBadK; simp_rw [hax]) rfl rfl

/-- **`d`-Way Dilated Bad-Set Intersection Density Bound** (zero `q^δ` loss). -/
theorem prob_eventSDil_and_all_dilAxisBad_le
    {n' L d r₀ dD mW δ hstar j₀ D₀ Wstar y_min Dsieve z jMin : ℕ}
    (hd : 1 ≤ d) (hDpos : 1 ≤ Dsieve) (hj0 : 1 ≤ j₀) (hjMin1 : 1 ≤ jMin) (hjz : jMin ≤ z)
    (hdz : 2 * d * z ≤ Dsieve) (hzy : z < y_min)
    (hbudget : 2 * (d * Wstar + 2 * Dsieve) ≤ n')
    (hjMin_gt : 2 * d < qK K ^ jMin)
    (hodd : n' + r₀ = 2 * dD + 1) (hmW : dD + mW = n') (hn'pos : 0 < n')
    (hδdD : δ ≤ dD) (hD0j0 : D₀ + j₀ ≤ dD)
    (h d_tup c a : Fin L → K[X]) {D r_res : K[X]} (hDm : D.Monic)
    (hdc : ∀ i, d_tup i * c i = D) (hda : ∀ i, (d_tup i) ^ 2 * a i = r_res + h i)
    (hcm : ∀ i, (c i).Monic) (hcδ : ∀ i, (c i).natDegree ≤ δ)
    (ha_lt : ∀ i, (a i).natDegree < n')
    (π : Fin d → K[X])
    (hπm : ∀ j, (π j).Monic) (hπi : ∀ j, Irreducible (π j)) (hπd : ∀ j, (π j).natDegree = r₀)
    (ha_ax_lt : ∀ j i, (axisD (π j) (a i)).natDegree < dD)
    (hdet2_ne : ∀ a' b' : Fin d, a' ≠ b' → axisDet (π a') (π b') ≠ 0)
    (hdet3_ne : ∀ a' b' c' : Fin d, a' ≠ b' → a' ≠ c' → b' ≠ c' →
      ∀ ia ib ic : Fin L, ia ≠ ib → ia ≠ ic → ib ≠ ic →
        axis3x3Det (π a') (π b') (π c') (h ia) (h ib) (h ic) ≠ 0) :
    probMonicDegK K n' (fun G =>
      eventSDil c a G ∧ ∀ j : Fin d, isDilAxisBadK (π j) c a hstar j₀ D₀ Wstar y_min δ G) ≤
      (d : ℝ) * (L : ℝ) * (12 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
        12 * (δ : ℝ) * (qK K : ℝ) ^ (-((dD - δ : ℕ) : ℝ) / 2) +
        (qK K : ℝ) ^ (-(D₀ : ℝ) / (j₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ))) +
      2 * ((L : ℝ) * Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
        Real.exp (detMertensSum K d jMin (D * axisDbad h π)) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hDne0 : ∀ G : MonicDegK K n', ∀ j : Fin d, ∀ i : Fin L,
      axisD (π j) ((c i) ^ 2 * G.1 + a i) ≠ 0 := fun G j i =>
    (dil_axisD_monic_and_deg (hπm j) (hπd j) hodd (hcm i) G.2.1 G.2.2 (ha_lt i)).1.ne_zero
  set A_bad := (univ : Finset (MonicDegK K n')).filter (fun G =>
    eventSDil c a G.1 ∧ ∀ j : Fin d, isDilAxisBadK (π j) c a hstar j₀ D₀ Wstar y_min δ G.1)
  set A_sqf := ((univ : Finset (Fin d × Fin L))).biUnion (fun p =>
    (univ : Finset (MonicDegK K n')).filter (fun G =>
      hstar + 2 * δ < (sqfullPartK (axisD (π p.1) ((c p.2) ^ 2 * G.1 + a p.2))).natDegree))
  set A_sm := ((univ : Finset (Fin d × Fin L))).biUnion (fun p =>
    (univ : Finset (MonicDegK K n')).filter (fun G =>
      D₀ + δ < (j0SmoothSqfK j₀ (axisD (π p.1) ((c p.2) ^ 2 * G.1 + a p.2))).natDegree))
  set A_rgh := (univ : Finset (MonicDegK K n')).filter (fun G =>
    eventSDil c a G.1 ∧ ∀ j : Fin d, ∃ i : Fin L, isRoughEventK Wstar y_min (axisD (π j) ((c i) ^ 2 * G.1 + a i)))
  have hcov : A_bad ⊆ A_sqf ∪ A_sm ∪ A_rgh := by
    intro G hG; obtain ⟨hS, hall⟩ := (Finset.mem_filter.mp hG).2
    by_cases h1 : ∃ j : Fin d, ∃ i : Fin L, hstar + 2 * δ < (sqfullPartK (axisD (π j) ((c i) ^ 2 * G.1 + a i))).natDegree
    · obtain ⟨j, i, hji⟩ := h1
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨(j, i), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ G, hji⟩⟩))
    · by_cases h2 : ∃ j : Fin d, ∃ i : Fin L, D₀ + δ < (j0SmoothSqfK j₀ (axisD (π j) ((c i) ^ 2 * G.1 + a i))).natDegree
      · obtain ⟨j, i, hji⟩ := h2
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨(j, i), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ G, hji⟩⟩))
      · push Not at h1 h2
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ G, hS, fun j => ?_⟩)
        obtain ⟨i, hi⟩ := hall j
        rcases hi with hsq | hsm | hrgh
        · exact absurd hsq (not_lt.mpr (h1 j i))
        · exact absurd hsm (not_lt.mpr (h2 j i))
        · exact ⟨i, hrgh⟩
  have hcard : A_bad.card ≤ A_sqf.card + A_sm.card + A_rgh.card :=
    (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hprob_split : probMonicDegK K n' (fun G =>
      eventSDil c a G ∧ ∀ j : Fin d, isDilAxisBadK (π j) c a hstar j₀ D₀ Wstar y_min δ G) ≤
      (∑ p : Fin d × Fin L, probMonicDegK K n' (fun G =>
        hstar + 2 * δ < (sqfullPartK (axisD (π p.1) ((c p.2) ^ 2 * G + a p.2))).natDegree)) +
      (∑ p : Fin d × Fin L, probMonicDegK K n' (fun G =>
        D₀ + δ < (j0SmoothSqfK j₀ (axisD (π p.1) ((c p.2) ^ 2 * G + a p.2))).natDegree)) +
      probMonicDegK K n' (fun G =>
        eventSDil c a G ∧ ∀ j : Fin d, ∃ i : Fin L, isRoughEventK Wstar y_min (axisD (π j) ((c i) ^ 2 * G + a i))) := by
    rw [probMonicDegK_eq_div, probMonicDegK_eq_div]; simp_rw [probMonicDegK_eq_div, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (pow_nonneg hqpos.le n'))
    have htot : A_bad.card ≤
        (∑ p : Fin d × Fin L, ((univ : Finset (MonicDegK K n')).filter (fun G =>
          hstar + 2 * δ < (sqfullPartK (axisD (π p.1) ((c p.2) ^ 2 * G.1 + a p.2))).natDegree)).card) +
        (∑ p : Fin d × Fin L, ((univ : Finset (MonicDegK K n')).filter (fun G =>
          D₀ + δ < (j0SmoothSqfK j₀ (axisD (π p.1) ((c p.2) ^ 2 * G.1 + a p.2))).natDegree)).card) +
        A_rgh.card := hcard.trans (Nat.add_le_add_right (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le) _)
    exact_mod_cast htot
  have hsqf_bd : (∑ p : Fin d × Fin L, probMonicDegK K n' (fun G =>
      hstar + 2 * δ < (sqfullPartK (axisD (π p.1) ((c p.2) ^ 2 * G + a p.2))).natDegree)) ≤
      (d : ℝ) * (L : ℝ) * (12 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
        12 * (δ : ℝ) * (qK K : ℝ) ^ (-((dD - δ : ℕ) : ℝ) / 2)) := by
    calc _ ≤ ∑ _p : Fin d × Fin L, (12 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
            12 * (δ : ℝ) * (qK K : ℝ) ^ (-((dD - δ : ℕ) : ℝ) / 2)) :=
          Finset.sum_le_sum (fun p _ => prob_axisD_dil_sqfull_tail (hπm p.1) (hπi p.1) (hπd p.1)
            hodd hmW hn'pos (hcm p.2) (hcδ p.2) hδdD (ha_ax_lt p.1 p.2))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have hsm_bd : (∑ p : Fin d × Fin L, probMonicDegK K n' (fun G =>
      D₀ + δ < (j0SmoothSqfK j₀ (axisD (π p.1) ((c p.2) ^ 2 * G + a p.2))).natDegree)) ≤
      (d : ℝ) * (L : ℝ) * ((qK K : ℝ) ^ (-(D₀ : ℝ) / (j₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ))) := by
    calc _ ≤ ∑ _p : Fin d × Fin L, ((qK K : ℝ) ^ (-(D₀ : ℝ) / (j₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ))) :=
          Finset.sum_le_sum (fun p _ => prob_axisD_dil_smooth_tail hj0 (hπm p.1) (hπi p.1) (hπd p.1)
            hodd hmW hn'pos (hcm p.2) (hcδ p.2) hD0j0 (ha_ax_lt p.1 p.2))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have hrgh_bd := prob_eventSDil_and_all_rough_le (n' := n') hd hDpos hjMin1 hjz hdz hzy hbudget hjMin_gt
    h d_tup c a hDm hdc hda π hπi hdet2_ne hdet3_ne hDne0
  linarith

/-- Dilated cross-collision event across the `2^j * L` shifted fibres `(ε, i)` at direction `π_j`. -/
def hasDilCrossCollK {L n' j : ℕ} (πj : K[X]) (c a : Fin L → K[X]) (j₀ : ℕ)
    (us : List (degreeLT K n')) (hus : us.length = j) (x : degreeLT K n') : Prop :=
  ∃ (r₁ r₂ : (Fin j → Bool) × Fin L), r₁ ≠ r₂ ∧
    ∃ P : K[X], P.Monic ∧ Irreducible P ∧ j₀ < P.natDegree ∧
      P ∣ axisD πj ((c r₁.2) ^ 2 * (monicOfDegLT (K := K) n' (x + bitShiftSum us (r₁.1 ∘ Fin.cast hus))).1 + a r₁.2) ∧
      P ∣ axisD πj ((c r₂.2) ^ 2 * (monicOfDegLT (K := K) n' (x + bitShiftSum us (r₂.1 ∘ Fin.cast hus))).1 + a r₂.2)

private theorem card_degreeLTK_congr_le_qpow_sub_34 {mW j₀ : ℕ} {P : K[X]}
    (hPm : P.Monic) (hPj0 : j₀ < P.natDegree) (hj0mW : j₀ ≤ mW) (r : K[X]) :
    ((univ : Finset (degreeLT K mW)).filter (fun w => P ∣ w.1 - r)).card ≤ qK K ^ (mW - j₀) := by
  have h1 := card_degreeLTK_congr_le (K := K) (N := mW) hPm r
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

private theorem sum_listProd_axisSubgroups_34 {n' mW d : ℕ} (j : Fin d)
    (π : Fin d → K[X]) (hπ0 : ∀ l, π l ≠ 0)
    (hdeg : ∀ l, (π l).natDegree + 2 * mW ≤ n' + 1)
    (f : List (degreeLT K n') → ℝ) :
    let Ys := (List.finRange j.1).map (fun l =>
      axisSubgroupK (π ⟨l.1, Nat.lt_trans l.2 j.2⟩) (hdeg ⟨l.1, Nat.lt_trans l.2 j.2⟩))
    (∑ us ∈ listProd Ys, f us) =
      ∑ Ws : Fin j.1 → degreeLT K mW,
        f ((List.finRange j.1).map (fun l =>
          axisShiftEl (π ⟨l.1, Nat.lt_trans l.2 j.2⟩) (hdeg ⟨l.1, Nat.lt_trans l.2 j.2⟩) (Ws l))) := by
  have hgen : ∀ (t : ℕ) (πs : Fin t → K[X]) (h0 : ∀ l, πs l ≠ 0)
      (hd : ∀ l, (πs l).natDegree + 2 * mW ≤ n' + 1) (g : List (degreeLT K n') → ℝ),
      (∑ us ∈ listProd ((List.finRange t).map (fun l => axisSubgroupK (πs l) (hd l))), g us) =
        ∑ Ws : Fin t → degreeLT K mW,
          g ((List.finRange t).map (fun l => axisShiftEl (πs l) (hd l) (Ws l))) := by
    intro t; induction t with
    | zero =>
      intro πs _ _ g; simp only [List.finRange_zero, List.map_nil, listProd, Finset.sum_singleton]
      have huniq : (univ : Finset (Fin 0 → degreeLT K mW)) = {Fin.elim0} := by
        ext W; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact Fin.elim0 i
      rw [huniq, Finset.sum_singleton]
    | succ t ih =>
      intro πs h0 hd g
      rw [List.finRange_succ, List.map_cons, sum_listProd_cons, sum_axisSubgroupK_eq (h0 0) (hd 0)]
      have hmap_tail : ((List.finRange t).map Fin.succ).map (fun l => axisSubgroupK (πs l) (hd l)) =
          (List.finRange t).map (fun l => axisSubgroupK (πs l.succ) (hd l.succ)) := by rw [List.map_map]; rfl
      simp_rw [hmap_tail]
      have hinner : ∀ W₀ : degreeLT K mW,
          (∑ us ∈ listProd ((List.finRange t).map (fun l => axisSubgroupK (πs l.succ) (hd l.succ))),
            g (axisShiftEl (πs 0) (hd 0) W₀ :: us)) =
          ∑ Wt : Fin t → degreeLT K mW,
            g (axisShiftEl (πs 0) (hd 0) W₀ ::
              (List.finRange t).map (fun l => axisShiftEl (πs l.succ) (hd l.succ) (Wt l))) :=
        fun W₀ => ih (fun l => πs l.succ) (fun l => h0 l.succ) (fun l => hd l.succ) (fun us => g (axisShiftEl (πs 0) (hd 0) W₀ :: us))
      simp_rw [hinner]
      let e : (degreeLT K mW × (Fin t → degreeLT K mW)) ≃ (Fin (t + 1) → degreeLT K mW) :=
        { toFun := fun p i => Fin.cases p.1 p.2 i, invFun := fun W => (W 0, fun l => W l.succ),
          left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl),
          right_inv := fun _ => funext fun i => by refine Fin.cases rfl (fun _ => rfl) i }
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ (fun ⟨W₀, Wt⟩ => ?_)
      congr 1; simp only [List.map_cons, List.map_map]
      exact congrArg₂ List.cons rfl (List.map_congr_left (fun _ _ => rfl))
  exact hgen j.1 (fun l => π ⟨l.1, Nat.lt_trans l.2 j.2⟩)
    (fun l => hπ0 ⟨l.1, Nat.lt_trans l.2 j.2⟩) (fun l => hdeg ⟨l.1, Nat.lt_trans l.2 j.2⟩) f

/-- **Dilated Cross-Collision Density Bound**:
Average over `(us, x)` is at most `(L * 2^j)^2 * (dD + δ) * q^{-j₀}`. -/
theorem dil_cross_collision_avg_le {L d n' r₀ dD mW δ j₀ Hmax : ℕ} (j : Fin d)
    (hodd : n' + r₀ = 2 * dD + 1) (hmW : dD + mW = n')
    (hj0mW : j₀ ≤ mW) (hHlt : Hmax < r₀) (hδr0H : δ + r₀ + Hmax ≤ j₀) (h2r0 : 2 * r₀ ≤ j₀)
    (h d_tup c a : Fin L → K[X]) {D r_res : K[X]} (hinj : Function.Injective h)
    (hDm : D.Monic) (hDdeg : D.natDegree = δ)
    (hdc : ∀ i, d_tup i * c i = D) (hda : ∀ i, (d_tup i) ^ 2 * a i = r_res + h i)
    (hcm : ∀ i, (c i).Monic) (hcδ : ∀ i, (c i).natDegree ≤ δ)
    (hh_H : ∀ i, (h i).natDegree ≤ Hmax) (ha_lt : ∀ i, (a i).natDegree < n')
    (π : Fin d → K[X])
    (hπm : ∀ l, (π l).Monic) (hπi : ∀ l, Irreducible (π l)) (hπd : ∀ l, (π l).natDegree = r₀)
    (hdet2_ne : ∀ a' b' : Fin d, a' ≠ b' → axisDet (π a') (π b') ≠ 0) :
    let hdeg : ∀ l : Fin d, (π l).natDegree + 2 * mW ≤ n' + 1 := fun l => by rw [hπd l]; omega
    let Ys := (List.finRange j.1).map (fun l =>
      axisSubgroupK (π ⟨l.1, Nat.lt_trans l.2 j.2⟩) (hdeg ⟨l.1, Nat.lt_trans l.2 j.2⟩))
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ∑ us ∈ listProd Ys, (1 / (Fintype.card (degreeLT K n') : ℝ)) *
        ∑ x : degreeLT K n',
          (if hlen : us.length = j.1 then
            (if hasDilCrossCollK (π j) c a j₀ us hlen x then (1 : ℝ) else 0)
          else 0) ≤
      (((L * 2 ^ j.1 : ℕ) : ℝ) ^ 2) * ((dD + δ : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
  intro hdeg Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hGpos : (0 : ℝ) < (Fintype.card (degreeLT K n') : ℝ) := by
    rw [card_degreeLTK, Nat.cast_pow]; exact pow_pos hqpos n'
  have hprod_eq : (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod = ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 := by
    have hmap : Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ)) = List.replicate j.1 ((1 : ℝ) / (qK K : ℝ) ^ mW) := by
      dsimp only [Ys]; rw [List.map_map]
      refine List.ext_getElem (by simp) (fun i _ _ => ?_)
      simp only [List.getElem_map, List.getElem_replicate, Function.comp_apply]
      rw [subgroupCard_axisSubgroupK (hπm _).ne_zero (hdeg _), Nat.cast_pow]
    rw [hmap, List.prod_replicate]
  rw [hprod_eq, sum_listProd_axisSubgroups_34 j π (fun l => (hπm l).ne_zero) hdeg]
  let usOf : (Fin j.1 → degreeLT K mW) → List (degreeLT K n') := fun Ws =>
    (List.finRange j.1).map (fun l =>
      axisShiftEl (π ⟨l.1, Nat.lt_trans l.2 j.2⟩) (hdeg ⟨l.1, Nat.lt_trans l.2 j.2⟩) (Ws l))
  have husLen : ∀ Ws, (usOf Ws).length = j.1 := fun Ws => by simp [usOf]
  have hbit_eq : ∀ (Ws : Fin j.1 → degreeLT K mW) (ε : Fin j.1 → Bool),
      (bitShiftSum (usOf Ws) (ε ∘ Fin.cast (husLen Ws))).1 =
        ∑ l : Fin j.1, if ε l then π ⟨l.1, Nat.lt_trans l.2 j.2⟩ * (Ws l).1 ^ 2 else 0 := by
    intro Ws ε; unfold bitShiftSum
    have hval : ∀ (s : Finset (Fin (usOf Ws).length)) (g : Fin (usOf Ws).length → degreeLT K n'),
        (∑ i ∈ s, g i).1 = ∑ i ∈ s, (g i).1 := fun s g => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih
    rw [hval]
    refine Fintype.sum_equiv (finCongr (husLen Ws)) _ _ (fun i => ?_)
    simp only [finCongr_apply, Function.comp_apply]
    have hilt : i.1 < j.1 := by have h1 := i.2; have h2 := husLen Ws; omega
    by_cases hε : ε (Fin.cast (husLen Ws) i) = true
    · simp only [hε, ↓reduceIte]
      have hget : ((usOf Ws)[i.1]'(i.2)).1 =
          π ⟨i.1, Nat.lt_trans hilt j.2⟩ * (Ws (Fin.cast (husLen Ws) i)).1 ^ 2 := by
        simp only [usOf, List.getElem_map, List.getElem_finRange, axisShiftEl]; rfl
      exact hget
    · simp [hε]
  let pairColl : ((Fin j.1 → Bool) × Fin L) → ((Fin j.1 → Bool) × Fin L) →
      (Fin j.1 → degreeLT K mW) → degreeLT K n' → Prop := fun r₁ r₂ Ws x =>
    ∃ P : K[X], P.Monic ∧ Irreducible P ∧ j₀ < P.natDegree ∧
      P ∣ axisD (π j) ((c r₁.2) ^ 2 * (monicOfDegLT (K := K) n' (x + bitShiftSum (usOf Ws) (r₁.1 ∘ Fin.cast (husLen Ws)))).1 + a r₁.2) ∧
      P ∣ axisD (π j) ((c r₂.2) ^ 2 * (monicOfDegLT (K := K) n' (x + bitShiftSum (usOf Ws) (r₂.1 ∘ Fin.cast (husLen Ws)))).1 + a r₂.2)
  have hpair_bd : ∀ (r₁ r₂ : (Fin j.1 → Bool) × Fin L), r₁ ≠ r₂ →
      ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
        ∑ Ws : Fin j.1 → degreeLT K mW, (1 / (Fintype.card (degreeLT K n') : ℝ)) *
          ∑ x : degreeLT K n', (if pairColl r₁ r₂ Ws x then (1 : ℝ) else 0) ≤
        ((dD + δ : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
    intro r₁ r₂ hne
    by_cases hεeq : r₁.1 = r₂.1
    · -- Case A (`ε₁ = ε₂, i₁ ≠ i₂`): ZERO collisions via `dil_caseA_cross_identity`!
      have hi_ne : r₁.2 ≠ r₂.2 := fun hi => hne (Prod.ext hεeq hi)
      have hnone : ∀ Ws x, ¬ pairColl r₁ r₂ Ws x := by
        intro Ws x ⟨P, _, _, hPj0, hd1, hd2⟩
        rw [hεeq] at hd1
        have hP_D : P ∣ D * axisD (π j) (h r₁.2 + h r₂.2) := by
          rw [← dil_caseA_cross_identity (hdc r₁.2) (hdc r₂.2) (hda r₁.2) (hda r₂.2)]
          exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)) _
        have hg0 : h r₁.2 + h r₂.2 ≠ 0 := fun h0 => hi_ne (hinj (add_eq_zero_iff_eq_polyK.mp h0))
        have hgdeg : (h r₁.2 + h r₂.2).natDegree ≤ Hmax :=
          (Polynomial.natDegree_add_le _ _).trans (max_le (hh_H r₁.2) (hh_H r₂.2))
        have hax0 : axisD (π j) (h r₁.2 + h r₂.2) ≠ 0 := by
          intro hz
          have hsq : π j * (h r₁.2 + h r₂.2) = (axisE (π j) (h r₁.2 + h r₂.2)) ^ 2 := by
            have hid := axis_frob_identity (π j) (h r₁.2 + h r₂.2); rw [hz] at hid; simpa using hid
          have hPr : Prime (π j) := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hπi j)
          obtain ⟨Q, hQ⟩ := hPr.dvd_of_dvd_pow ⟨h r₁.2 + h r₂.2, hsq.symm⟩
          have hπg : π j ∣ h r₁.2 + h r₂.2 := ⟨Q ^ 2, mul_left_cancel₀ (hπm j).ne_zero (by rw [hsq, hQ]; ring)⟩
          have hle := Polynomial.natDegree_le_of_dvd hπg hg0; rw [hπd j] at hle; omega
        have hprod0 : D * axisD (π j) (h r₁.2 + h r₂.2) ≠ 0 := mul_ne_zero hDm.ne_zero hax0
        have hdeg_le : (D * axisD (π j) (h r₁.2 + h r₂.2)).natDegree ≤ δ + r₀ + Hmax := by
          refine Polynomial.natDegree_mul_le.trans ?_
          have haxdeg := axisD_natDegree_le (le_of_eq (hπd j)) hgdeg
          rw [hDdeg]; omega
        have hPle := Polynomial.natDegree_le_of_dvd hP_D hprod0
        omega
      have hsum0 : (∑ Ws : Fin j.1 → degreeLT K mW, (1 / (Fintype.card (degreeLT K n') : ℝ)) *
          ∑ x : degreeLT K n', (if pairColl r₁ r₂ Ws x then (1 : ℝ) else 0)) = 0 :=
        Finset.sum_eq_zero (fun Ws _ => by rw [Finset.sum_eq_zero (fun x _ => ite_eq_right (hnone Ws x)), mul_zero])
      rw [hsum0, mul_zero]; positivity
    · -- Case B (`ε₁ ≠ ε₂`): linear shift by `c i₂ * axisDet (π j) (π l₀) * W`, coprime to prime `P`!
      have hex_l0 : ∃ l₀ : Fin j.1, r₁.1 l₀ ≠ r₂.1 l₀ := by
        by_contra hall; push Not at hall; exact hεeq (funext hall)
      obtain ⟨l₀, hl0⟩ := hex_l0
      have hsymm : ∀ (p₁ p₂ : (Fin j.1 → Bool) × Fin L), p₁.1 l₀ = false → p₂.1 l₀ = true →
          ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
            ∑ Ws : Fin j.1 → degreeLT K mW, (1 / (Fintype.card (degreeLT K n') : ℝ)) *
              ∑ x : degreeLT K n', (if pairColl p₁ p₂ Ws x then (1 : ℝ) else 0) ≤
            ((dD + δ : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
        intro p₁ p₂ hp1 hp2
        rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc,
          mul_comm (((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1), mul_assoc, Finset.mul_sum]
        suffices hfx : ∀ x : degreeLT K n',
            ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
              ∑ Ws : Fin j.1 → degreeLT K mW, (if pairColl p₁ p₂ Ws x then (1 : ℝ) else 0) ≤
              ((dD + δ : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) by
          calc _ ≤ (1 / (Fintype.card (degreeLT K n') : ℝ)) *
                ∑ _x : degreeLT K n', (((dD + δ : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ))) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hfx x)) (by positivity)
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
                one_div_mul_cancel hGpos.ne', one_mul]
        intro x
        let eSplit := Equiv.piSplitAt l₀ (fun _ : Fin j.1 => degreeLT K mW)
        rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
        have hpow_split : ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 =
            ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ (j.1 - 1) * ((1 : ℝ) / (qK K : ℝ) ^ mW) := by
          have hjpos : 1 ≤ j.1 := Nat.pos_of_ne_zero (fun h0 => by have := l₀.2; omega)
          rw [← pow_succ, Nat.sub_add_cancel hjpos]
        rw [hpow_split, mul_assoc, Finset.mul_sum]
        have hcard_rest : (Fintype.card ({l : Fin j.1 // l ≠ l₀} → degreeLT K mW) : ℝ) = ((qK K : ℝ) ^ mW) ^ (j.1 - 1) := by
          rw [Fintype.card_fun, card_degreeLTK, Fintype.card_subtype_compl, Fintype.card_fin,
            Fintype.card_subtype_eq, Nat.cast_pow, Nat.cast_pow]
        suffices hinner : ∀ Wrest : {l : Fin j.1 // l ≠ l₀} → degreeLT K mW,
            ((1 : ℝ) / (qK K : ℝ) ^ mW) *
              ∑ W : degreeLT K mW, (if pairColl p₁ p₂ (eSplit.symm (W, Wrest)) x then (1 : ℝ) else 0) ≤
              ((dD + δ : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) by
          calc _ ≤ ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ (j.1 - 1) *
                ∑ _Wrest : {l : Fin j.1 // l ≠ l₀} → degreeLT K mW,
                  (((dD + δ : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ))) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun Wrest _ => hinner Wrest)) (by positivity)
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_rest, ← mul_assoc,
                  ← mul_pow, one_div_mul_cancel (pow_ne_zero mW hqpos.ne'), one_pow, one_mul]
        intro Wrest
        let Ws0 : Fin j.1 → degreeLT K mW := eSplit.symm (0, Wrest)
        let Da : K[X] := axisD (π j) ((c p₁.2) ^ 2 * (monicOfDegLT (K := K) n' (x + bitShiftSum (usOf Ws0) (p₁.1 ∘ Fin.cast (husLen Ws0)))).1 + a p₁.2)
        let Db0 : K[X] := axisD (π j) ((c p₂.2) ^ 2 * (monicOfDegLT (K := K) n' (x + bitShiftSum (usOf Ws0) (p₂.1 ∘ Fin.cast (husLen Ws0)))).1 + a p₂.2)
        let l0_d : Fin d := ⟨l₀.1, Nat.lt_trans l₀.2 j.2⟩
        have hl0_ne_j : j ≠ l0_d := fun h' => by have hv := congrArg Fin.val h'; dsimp only [l0_d] at hv; have := l₀.2; omega
        have hDa_indep : ∀ W : degreeLT K mW,
            axisD (π j) ((c p₁.2) ^ 2 * (monicOfDegLT (K := K) n' (x + bitShiftSum (usOf (eSplit.symm (W, Wrest))) (p₁.1 ∘ Fin.cast (husLen _)))).1 + a p₁.2) = Da := by
          intro W; dsimp only [Da]; congr 3; rw [monicOfDegLT_add, monicOfDegLT_add]; congr 1
          rw [hbit_eq, hbit_eq]; refine Finset.sum_congr rfl (fun l _ => ?_)
          by_cases hl : l = l₀
          · subst hl; simp [hp1]
          · simp [Ws0, eSplit, Equiv.piSplitAt_symm_apply, hl]
        have hDb_lin : ∀ W : degreeLT K mW,
            axisD (π j) ((c p₂.2) ^ 2 * (monicOfDegLT (K := K) n' (x + bitShiftSum (usOf (eSplit.symm (W, Wrest))) (p₂.1 ∘ Fin.cast (husLen _)))).1 + a p₂.2) =
              Db0 + (c p₂.2 * axisDet (π j) (π l0_d)) * W.1 := by
          intro W
          have hbit_diff : (bitShiftSum (usOf (eSplit.symm (W, Wrest))) (p₂.1 ∘ Fin.cast (husLen _))).1 =
              (bitShiftSum (usOf Ws0) (p₂.1 ∘ Fin.cast (husLen Ws0))).1 + π l0_d * W.1 ^ 2 := by
            rw [hbit_eq, hbit_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ l₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)]
            have hrest_eq : (∑ l ∈ univ.erase l₀,
                if p₂.1 l then π ⟨l.1, Nat.lt_trans l.2 j.2⟩ * (eSplit.symm (W, Wrest) l).1 ^ 2 else 0) =
                ∑ l ∈ univ.erase l₀, if p₂.1 l then π ⟨l.1, Nat.lt_trans l.2 j.2⟩ * (Ws0 l).1 ^ 2 else 0 :=
              Finset.sum_congr rfl (fun l hl => by
                have hne' : l ≠ l₀ := Finset.ne_of_mem_erase hl
                simp [Ws0, eSplit, Equiv.piSplitAt_symm_apply, hne'])
            rw [hrest_eq]; simp only [hp2, ↓reduceIte, Ws0, eSplit, Equiv.piSplitAt_symm_apply,
              ↓reduceDIte, ZeroMemClass.coe_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
            change π l0_d * W.1 ^ 2 + _ = _ + π l0_d * W.1 ^ 2; ring
          have hG_eq : (monicOfDegLT (K := K) n' (x + bitShiftSum (usOf (eSplit.symm (W, Wrest))) (p₂.1 ∘ Fin.cast (husLen _)))).1 =
              (monicOfDegLT (K := K) n' (x + bitShiftSum (usOf Ws0) (p₂.1 ∘ Fin.cast (husLen Ws0)))).1 + π l0_d * W.1 ^ 2 := by
            rw [monicOfDegLT_add, monicOfDegLT_add, hbit_diff]; ring
          rw [hG_eq, axisD_dil_other_shift]
        have hDa_deg : Da.Monic ∧ Da.natDegree ≤ dD + δ := by
          let G_a := monicOfDegLT (K := K) n' (x + bitShiftSum (usOf Ws0) (p₁.1 ∘ Fin.cast (husLen Ws0)))
          have hax := dil_axisD_monic_and_deg (hπm j) (hπd j) hodd (hcm p₁.2) G_a.2.1 G_a.2.2 (ha_lt p₁.2)
          exact ⟨hax.1, by have := hcδ p₁.2; dsimp only [Da]; rw [hax.2.1]; omega⟩
        have hcard_Da : (irredSuppK Da).card ≤ dD + δ := by
          have hprod_dvd : (∏ P ∈ irredSuppK Da, P) ∣ Da := by
            refine Finset.prod_dvd_of_coprime ?_ (fun P hP => ((mem_irredSuppK_iff hDa_deg.1.ne_zero).mp hP).2.2)
            intro P hP Q hQ hPQ
            exact (irreducible_of_mem_irredSuppK hP).coprime_iff_not_dvd.mpr (fun hd =>
              hPQ (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hP) (monic_of_mem_irredSuppK hQ)
                (prime_of_mem_irredSuppK hP) (prime_of_mem_irredSuppK hQ) hd))
          have hdeg_le := (Polynomial.natDegree_le_of_dvd hprod_dvd hDa_deg.1.ne_zero).trans hDa_deg.2
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => monic_of_mem_irredSuppK hP)] at hdeg_le
          calc (irredSuppK Da).card = ∑ _P ∈ irredSuppK Da, 1 := by simp
            _ ≤ ∑ P ∈ irredSuppK Da, P.natDegree :=
                Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP))
            _ ≤ dD + δ := hdeg_le
        set S_P := (irredSuppK Da).filter (fun P => j₀ < P.natDegree)
        have hcovW : (univ : Finset (degreeLT K mW)).filter (fun W => pairColl p₁ p₂ (eSplit.symm (W, Wrest)) x) ⊆
            S_P.biUnion (fun P => (univ : Finset (degreeLT K mW)).filter
              (fun W => P ∣ Db0 + (c p₂.2 * axisDet (π j) (π l0_d)) * W.1)) := by
          intro W hW; obtain ⟨P, hPm, hPi, hPj0, hd1, hd2⟩ := (Finset.mem_filter.mp hW).2
          rw [hDa_indep W] at hd1; rw [hDb_lin W] at hd2
          exact Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr
            ⟨(mem_irredSuppK_iff hDa_deg.1.ne_zero).mpr ⟨hPm, hPi, hd1⟩, hPj0⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ W, hd2⟩⟩
        have hPcnt : ∀ P ∈ S_P,
            ((univ : Finset (degreeLT K mW)).filter
              (fun W => P ∣ Db0 + (c p₂.2 * axisDet (π j) (π l0_d)) * W.1)).card ≤ qK K ^ (mW - j₀) := by
          intro P hP
          have hPmem := (Finset.mem_filter.mp hP).1; have hPj0 := (Finset.mem_filter.mp hP).2
          have hPm := monic_of_mem_irredSuppK hPmem; have hPi := irreducible_of_mem_irredSuppK hPmem
          have hPr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi
          have hnd_coeff : ¬ (P ∣ c p₂.2 * axisDet (π j) (π l0_d)) := by
            intro hdvd
            rcases hPr.dvd_or_dvd hdvd with hPc | hPdet
            · have hle := Polynomial.natDegree_le_of_dvd hPc (hcm p₂.2).ne_zero
              have := hcδ p₂.2; omega
            · have hle := Polynomial.natDegree_le_of_dvd hPdet (hdet2_ne j l0_d hl0_ne_j)
              have hdet_deg := axisDet_natDegree_le (le_of_eq (hπd j)) (le_of_eq (hπd l0_d)); omega
          obtain ⟨u, v, huv⟩ := (hPi.coprime_iff_not_dvd.mpr hnd_coeff).symm
          have hinv : P ∣ (c p₂.2 * axisDet (π j) (π l0_d)) * u - 1 := ⟨-v, by linear_combination huv⟩
          have hsub_W : (univ : Finset (degreeLT K mW)).filter (fun W => P ∣ Db0 + (c p₂.2 * axisDet (π j) (π l0_d)) * W.1) ⊆
              (univ : Finset (degreeLT K mW)).filter (fun W => P ∣ W.1 - u * Db0) := by
            intro W hW; have hd := (Finset.mem_filter.mp hW).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ W, ?_⟩
            have heq : W.1 - u * Db0 =
                u * (Db0 + (c p₂.2 * axisDet (π j) (π l0_d)) * W.1) - ((c p₂.2 * axisDet (π j) (π l0_d)) * u - 1) * W.1 -
                  (2 : K[X]) * (u * Db0) := by ring
            rw [heq, two_eq_zero_polyK, zero_mul, sub_zero]
            exact dvd_sub (dvd_mul_of_dvd_right hd u) (dvd_mul_of_dvd_left hinv W.1)
          exact (Finset.card_le_card hsub_W).trans (card_degreeLTK_congr_le_qpow_sub_34 hPm hPj0 hj0mW (u * Db0))
        have hsum_eq : (∑ W : degreeLT K mW, (if pairColl p₁ p₂ (eSplit.symm (W, Wrest)) x then (1 : ℝ) else 0)) =
            (((univ : Finset (degreeLT K mW)).filter (fun W => pairColl p₁ p₂ (eSplit.symm (W, Wrest)) x)).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum_eq]
        have hcardW : ((univ : Finset (degreeLT K mW)).filter (fun W => pairColl p₁ p₂ (eSplit.symm (W, Wrest)) x)).card ≤
            (dD + δ) * qK K ^ (mW - j₀) := by
          calc _ ≤ ∑ P ∈ S_P, ((univ : Finset (degreeLT K mW)).filter
                  (fun W => P ∣ Db0 + (c p₂.2 * axisDet (π j) (π l0_d)) * W.1)).card :=
                (Finset.card_le_card hcovW).trans Finset.card_biUnion_le
            _ ≤ ∑ _P ∈ S_P, qK K ^ (mW - j₀) := Finset.sum_le_sum hPcnt
            _ = S_P.card * qK K ^ (mW - j₀) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ (dD + δ) * qK K ^ (mW - j₀) :=
                Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.filter_subset _ _)).trans hcard_Da)
        calc ((1 : ℝ) / (qK K : ℝ) ^ mW) *
              (((univ : Finset (degreeLT K mW)).filter (fun W => pairColl p₁ p₂ (eSplit.symm (W, Wrest)) x)).card : ℝ)
            ≤ ((1 : ℝ) / (qK K : ℝ) ^ mW) * (((dD + δ) * qK K ^ (mW - j₀) : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hcardW) (by positivity)
          _ = ((dD + δ : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
              rw [Nat.cast_mul, Nat.cast_pow, zpow_neg, zpow_natCast]
              have hpm : (qK K : ℝ) ^ mW = (qK K : ℝ) ^ j₀ * (qK K : ℝ) ^ (mW - j₀) := by
                rw [← pow_add, Nat.add_sub_of_le hj0mW]
              rw [hpm]; field_simp [hqpos.ne']
      cases h1 : r₁.1 l₀ <;> cases h2 : r₂.1 l₀
      · exact absurd (h1.trans h2.symm) hl0
      · exact hsymm r₁ r₂ h1 h2
      · have heq_sym : ∀ Ws x, pairColl r₁ r₂ Ws x ↔ pairColl r₂ r₁ Ws x := fun Ws x => by
          unfold pairColl; exact ⟨fun ⟨P, a', b', c', d1, d2⟩ => ⟨P, a', b', c', d2, d1⟩,
            fun ⟨P, a', b', c', d1, d2⟩ => ⟨P, a', b', c', d2, d1⟩⟩
        simp_rw [heq_sym]; exact hsymm r₂ r₁ h2 h1
      · exact absurd (h1.trans h2.symm) hl0
  let Pairs := (univ : Finset (((Fin j.1 → Bool) × Fin L) × ((Fin j.1 → Bool) × Fin L))).filter (fun p => p.1 ≠ p.2)
  have hpt : ∀ Ws x,
      (if hlen : (usOf Ws).length = j.1 then (if hasDilCrossCollK (π j) c a j₀ (usOf Ws) hlen x then (1 : ℝ) else 0) else 0) ≤
      ∑ p ∈ Pairs, (if pairColl p.1 p.2 Ws x then (1 : ℝ) else 0) := by
    intro Ws x; rw [dite_eq_left (husLen Ws)]
    by_cases hc : hasDilCrossCollK (π j) c a j₀ (usOf Ws) (husLen Ws) x
    · rw [ite_eq_left hc]; obtain ⟨r₁, r₂, hne, hP⟩ := hc
      have hmemP : (r₁, r₂) ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      simpa [pairColl, hP] using Finset.single_le_sum
        (f := fun p : (((Fin j.1 → Bool) × Fin L) × ((Fin j.1 → Bool) × Fin L)) =>
          if pairColl p.1 p.2 Ws x then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hmemP
    · rw [ite_eq_right hc]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  calc _ ≤ ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
        ∑ Ws : Fin j.1 → degreeLT K mW, (1 / (Fintype.card (degreeLT K n') : ℝ)) *
          ∑ x : degreeLT K n', ∑ p ∈ Pairs, (if pairColl p.1 p.2 Ws x then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun Ws _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hpt Ws x)) (by positivity))) (by positivity)
    _ = ∑ p ∈ Pairs, ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
          ∑ Ws : Fin j.1 → degreeLT K mW, (1 / (Fintype.card (degreeLT K n') : ℝ)) *
            ∑ x : degreeLT K n', (if pairColl p.1 p.2 Ws x then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        have h1 : ∀ Ws : Fin j.1 → degreeLT K mW,
            (∑ x : degreeLT K n', ∑ p ∈ Pairs,
              ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
                ((1 / (Fintype.card (degreeLT K n') : ℝ)) * (if pairColl p.1 p.2 Ws x then (1 : ℝ) else 0))) =
            ∑ p ∈ Pairs, ∑ x : degreeLT K n',
              ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
                ((1 / (Fintype.card (degreeLT K n') : ℝ)) * (if pairColl p.1 p.2 Ws x then (1 : ℝ) else 0)) :=
          fun _ => Finset.sum_comm
        simp_rw [h1]; exact Finset.sum_comm
    _ ≤ ∑ _p ∈ Pairs, (((dD + δ : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ))) :=
        Finset.sum_le_sum (fun p hp => hpair_bd p.1 p.2 (Finset.mem_filter.mp hp).2)
    _ = (Pairs.card : ℝ) * (((dD + δ : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((L * 2 ^ j.1 : ℕ) : ℝ) ^ 2) * ((dD + δ : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hc : Pairs.card ≤ (L * 2 ^ j.1) ^ 2 :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]; ring)
        exact_mod_cast hc

end SuperPolyChar2.Part34
