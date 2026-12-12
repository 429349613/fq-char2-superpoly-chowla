import SuperPolyChar2.Part59Euler
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The singular series as a limit of finite Euler products

For a finite set of allowed primes, sum the support weights in order of
degree. Adding one allowed prime gives a recurrence at finite cutoff,
including all higher powers. A geometric majorant then permits a limit
first in the degree of the polynomial and then in the prime cutoff.
-/

namespace SuperPolyChar2.Part59

open Polynomial Finset Filter UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Part36b1b Part46f Part46h1
open Part58Euler (cum)
open scoped Classical Topology

noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- Local factor at a monic irreducible polynomial of positive degree. -/
def singularFactor (h P : K[X]) : ℝ :=
  if P ∣ h then (1 - 1 / (qK K : ℝ)^P.natDegree)⁻¹
  else 1 - 1 / ((qK K : ℝ)^P.natDegree - 1)^2

/-- Product over all monic irreducibles of degree at most D. -/
def singularPrefix (h : K[X]) (D : ℕ) : ℝ :=
  ∏ P ∈ (monicDegLeFinsetK K D).filter Irreducible, singularFactor h P

private def restrictedWeight (h : K[X]) (S : Finset K[X]) (F : K[X]) : ℝ :=
  if irredSuppK F ⊆ S then supportWeight h F else 0

private def restrictedTerm (h : K[X]) (S : Finset K[X]) (F : K[X]) : ℝ :=
  restrictedWeight h S F / (qK K : ℝ)^F.natDegree

private def restrictedCoeff (h : K[X]) (S : Finset K[X]) (m : ℕ) : ℝ :=
  ∑ F ∈ monics K m, restrictedTerm h S F

private def restrictedSum (h : K[X]) (S : Finset K[X]) (m : ℕ) : ℝ :=
  ∑ F ∈ monicDegLeFinsetK K m, restrictedTerm h S F

private def restrictedSeries (h : K[X]) (S : Finset K[X]) : ℝ :=
  ∑' m, restrictedCoeff h S m

private theorem restrictedCoeff_le {h : K[X]} (hh : h ≠ 0) (hd : h.natDegree ≤ 2)
    (hq : 4096 ≤ qK K) (S : Finset K[X]) (m : ℕ) :
    ‖restrictedCoeff h S m‖ ≤ 3 / 2 * (1 / 4 : ℝ)^m := by
  have hq0 : (0 : ℝ) < qK K := by exact_mod_cast (show 0 < qK K by omega)
  let t := (qK K : ℝ) ^ (-(1 : ℝ) / 4)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 / 4 := shortRatio_le (by exact_mod_cast hq)
  have sub : monics K m ⊆ monicDegLeFinsetK K m := by
    intro F hf
    obtain ⟨fm, fd⟩ := mem_monic_layer.mp hf
    exact mem_monicDegLeFinsetK.mpr ⟨fm, fd.le⟩
  have W (F : K[X]) : 0 ≤ weightedMass h F := by unfold weightedMass; positivity
  have hm : (∑ F ∈ monics K m, weightedMass h F) ≤ 3 / 2 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun F _ _ => W F)).trans
      (weightedMass_bound hh hd hq m)
  rw [Real.norm_eq_abs, restrictedCoeff]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ F ∈ monics K m, weightedMass h F * t^m := by
      refine sum_le_sum fun F hF => ?_
      unfold restrictedTerm restrictedWeight
      split
      · refine le_of_eq ?_
        unfold t
        rw [abs_div, abs_of_pos (pow_pos hq0 _), weightedMass, (mem_monic_layer.mp hF).2,
          mul_assoc, ← mul_pow, ← Real.rpow_add hq0, show -(3 : ℝ)/4 + -1/4 = -1 by norm_num,
          Real.rpow_neg_one, inv_pow, div_eq_mul_inv]
      · rw [zero_div, abs_zero]
        exact mul_nonneg (W _) (pow_nonneg ht _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul hm (pow_le_pow_left₀ ht ht' _) (by positivity) (by norm_num)

private theorem restrictedSum_tendsto {h : K[X]} (hh : h ≠ 0) (hd : h.natDegree ≤ 2)
    (hq : 4096 ≤ qK K) (S : Finset K[X]) :
    Tendsto (restrictedSum h S) atTop (𝓝 (restrictedSeries h S)) := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num)).mul_left (3 / 2 : ℝ)
  have hb : Summable (restrictedCoeff h S) :=
    hs.of_norm_bounded (restrictedCoeff_le hh hd hq S)
  apply (hb.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr'
  exact Eventually.of_forall fun m => (Part58CRT.sum_layers (D := m) (restrictedTerm h S)).symm

omit [Fintype K] in
private theorem support_subset_insert {F P : K[X]} {S : Finset K[X]}
    (hp : P ∉ irredSuppK F) : irredSuppK F ⊆ insert P S ↔ irredSuppK F ⊆ S := by
  refine ⟨fun h Q hQ => ?_, fun h => h.trans (subset_insert _ _)⟩
  rcases mem_insert.mp (h hQ) with rfl | h'
  · exact (hp hQ).elim
  · exact h'

private theorem restrictedWeight_insert {P F : K[X]} {S : Finset K[X]}
    (h : K[X]) (pm : P.Monic) (pi : Irreducible P) (hp : P ∉ S) (fm : F.Monic) :
    restrictedWeight h (insert P S) (P * F) - restrictedWeight h S (P * F) =
      restrictedWeight h (insert P S) F + (localCorrection h P - 1) * restrictedWeight h S F := by
  have he : irredSuppK (P * F) = insert P (irredSuppK F) := by
    ext R
    simp only [irredSuppK, normalizedFactors_mul pm.ne_zero fm.ne_zero,
      normalizedFactors_irreducible pi, pm.normalize_eq_self, Multiset.mem_toFinset,
      Multiset.mem_add, Multiset.mem_singleton, mem_insert]
  have hn : ¬ insert P (irredSuppK F) ⊆ S := fun ht => hp (ht (mem_insert_self ..))
  have hi : insert P (irredSuppK F) ⊆ insert P S ↔ irredSuppK F ⊆ insert P S := by
    rw [insert_subset_iff, and_iff_right (mem_insert_self ..)]
  unfold restrictedWeight supportWeight
  rw [he, ite_eq_right hn, sub_zero]
  simp only [hi]
  by_cases hPF : P ∈ irredSuppK F
  · have hf : ¬ irredSuppK F ⊆ S := fun ht => hp (ht hPF)
    rw [ite_eq_right hf, mul_zero, add_zero, insert_eq_of_mem hPF]
  · simp only [prod_insert hPF, support_subset_insert hPF]
    split <;> ring

private theorem restrictedTerm_insert {P F : K[X]} {S : Finset K[X]}
    (h : K[X]) (pm : P.Monic) (pi : Irreducible P) (hp : P ∉ S) (fm : F.Monic) :
    (qK K : ℝ)^P.natDegree *
      (restrictedTerm h (insert P S) (P * F) - restrictedTerm h S (P * F)) =
        restrictedTerm h (insert P S) F + (localCorrection h P - 1) * restrictedTerm h S F := by
  have hq0 : (0 : ℝ) < qK K := by exact_mod_cast (show 0 < qK K from Fintype.card_pos)
  unfold restrictedTerm
  rw [← sub_div, restrictedWeight_insert h pm pi hp fm, pm.natDegree_mul fm, pow_add]
  field_simp

private theorem restrictedSum_insert {P : K[X]} {S : Finset K[X]}
    (h : K[X]) (pm : P.Monic) (pi : Irreducible P) (hp : P ∉ S) (m : ℕ) :
    (qK K : ℝ)^P.natDegree *
      (restrictedSum h (insert P S) (m + P.natDegree) - restrictedSum h S (m + P.natDegree)) =
        restrictedSum h (insert P S) m + (localCorrection h P - 1) * restrictedSum h S m := by
  let f (F : K[X]) := (qK K : ℝ)^P.natDegree *
    (restrictedTerm h (insert P S) F - restrictedTerm h S F)
  let A := monicDegLeFinsetK K (m + P.natDegree)
  have hfilter : (∑ F ∈ A, f F) = ∑ F ∈ A.filter (fun F => P ∣ F), f F := by
    rw [sum_filter]
    refine sum_congr rfl fun F hF => ?_
    by_cases hd : P ∣ F
    · rw [ite_eq_left hd]
    · have fm := (mem_monicDegLeFinsetK.mp hF).1
      have hn : P ∉ irredSuppK F := fun hg => hd ((mem_irredSuppK_iff fm.ne_zero).mp hg).2.2
      rw [ite_eq_right hd]
      unfold f restrictedTerm restrictedWeight
      simp only [support_subset_insert hn, sub_self, mul_zero]
  unfold restrictedSum
  rw [← sum_sub_distrib, mul_sum, hfilter, mul_sum, ← sum_add_distrib]
  symm
  refine sum_bij (fun G _ => P * G) ?_ ?_ ?_ ?_
  · intro G hG
    obtain ⟨gm, gd⟩ := mem_monicDegLeFinsetK.mp hG
    exact mem_filter.mpr ⟨mem_monicDegLeFinsetK.mpr
      ⟨pm.mul gm, by rw [pm.natDegree_mul gm]; omega⟩, dvd_mul_right ..⟩
  · intro _ _ _ _ he
    exact mul_left_cancel₀ pm.ne_zero he
  · intro F hF
    obtain ⟨ha, G, rfl⟩ := mem_filter.mp hF
    obtain ⟨fm, fd⟩ := mem_monicDegLeFinsetK.mp ha
    have gm := Monic.of_mul_monic_left pm fm
    rw [pm.natDegree_mul gm] at fd
    exact ⟨G, mem_monicDegLeFinsetK.mpr ⟨gm, by omega⟩, rfl⟩
  · intro G hG
    exact (restrictedTerm_insert h pm pi hp (mem_monicDegLeFinsetK.mp hG).1).symm

private theorem restrictedSeries_empty {h : K[X]} (hh : h ≠ 0) (hd : h.natDegree ≤ 2)
    (hq : 4096 ≤ qK K) : restrictedSeries h ∅ = 1 := by
  have hsum (m : ℕ) : restrictedSum h ∅ m = 1 := by
    have h1 : (1 : K[X]) ∈ monicDegLeFinsetK K m :=
      mem_monicDegLeFinsetK.mpr ⟨monic_one, by simp⟩
    rw [restrictedSum, sum_eq_single_of_mem 1 h1]
    · simp [restrictedTerm, restrictedWeight, irredSuppK, supportWeight_one]
    · intro F hF hne
      have fm := (mem_monicDegLeFinsetK.mp hF).1
      have hn : ¬ irredSuppK F ⊆ (∅ : Finset K[X]) := by
        intro ht
        have he : irredSuppK F = ∅ := subset_empty.mp ht
        have hf := monic_eq_prod_irredSuppK fm
        rw [he, prod_empty] at hf
        exact hne hf
      simp [restrictedTerm, restrictedWeight, hn]
  exact tendsto_nhds_unique (restrictedSum_tendsto hh hd hq ∅)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun m => (hsum m).symm))

/-- The two cases in the local factor arise from the same insertion recurrence. -/
theorem singularFactor_identity (h : K[X]) {P : K[X]} (pi : Irreducible P) :
    ((qK K : ℝ)^P.natDegree - 1) * singularFactor h P =
      (qK K : ℝ)^P.natDegree - 1 + localCorrection h P := by
  have hq : (1 : ℝ) < qK K := by
    exact_mod_cast (show 1 < qK K from Fintype.one_lt_card)
  have hx : (1 : ℝ) < (qK K : ℝ)^P.natDegree := one_lt_pow₀ hq pi.natDegree_pos.ne'
  have hx0 : (qK K : ℝ)^P.natDegree ≠ 0 := by linarith
  have hxm : (qK K : ℝ)^P.natDegree - 1 ≠ 0 := by linarith
  unfold singularFactor localCorrection
  split
  · rw [one_sub_div hx0, inv_div]
    field_simp
    ring
  · field_simp
    ring

private theorem restrictedSeries_insert {h P : K[X]} (hh : h ≠ 0) (hd : h.natDegree ≤ 2)
    (hq : 4096 ≤ qK K) {S : Finset K[X]} (pm : P.Monic) (pi : Irreducible P)
    (hp : P ∉ S) :
    restrictedSeries h (insert P S) = singularFactor h P * restrictedSeries h S := by
  have ht := restrictedSum_tendsto hh hd hq (insert P S)
  have hs := restrictedSum_tendsto hh hd hq S
  have hl := ((ht.comp (tendsto_add_atTop_nat P.natDegree)).sub
    (hs.comp (tendsto_add_atTop_nat P.natDegree))).const_mul ((qK K : ℝ)^P.natDegree)
  have hr := ht.add (hs.const_mul (localCorrection h P - 1))
  have he := tendsto_nhds_unique
    (hl.congr' (Eventually.of_forall (restrictedSum_insert h pm pi hp))) hr
  have hq1 : (1 : ℝ) < qK K := by exact_mod_cast (show 1 < qK K by omega)
  have hx : (1 : ℝ) < (qK K : ℝ)^P.natDegree := one_lt_pow₀ hq1 pi.natDegree_pos.ne'
  apply mul_left_cancel₀ (sub_ne_zero.mpr hx.ne')
  rw [← mul_assoc, singularFactor_identity h pi]
  linarith

private theorem restrictedSeries_product {h : K[X]} (hh : h ≠ 0) (hd : h.natDegree ≤ 2)
    (hq : 4096 ≤ qK K) (S : Finset K[X]) (hs : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    restrictedSeries h S = ∏ P ∈ S, singularFactor h P := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty, restrictedSeries_empty hh hd hq]
  | @insert P S hp ih =>
    obtain ⟨pm, pi⟩ := hs P (mem_insert_self ..)
    rw [prod_insert hp, restrictedSeries_insert hh hd hq pm pi hp,
      ih (fun Q hQ => hs Q (mem_insert_of_mem hQ))]

private theorem restrictedCoeff_stable (h : K[X]) {D m : ℕ} (hm : m ≤ D) :
    restrictedCoeff h ((monicDegLeFinsetK K D).filter Irreducible) m =
      cum (shortKernel h) m := by
  rw [short_average, restrictedCoeff]
  refine sum_congr rfl fun F hF => ?_
  obtain ⟨fm, fd⟩ := mem_monic_layer.mp hF
  have hs : irredSuppK F ⊆ (monicDegLeFinsetK K D).filter Irreducible := by
    intro P hP
    obtain ⟨pm, pi, pd⟩ := (mem_irredSuppK_iff fm.ne_zero).mp hP
    exact mem_filter.mpr ⟨mem_monicDegLeFinsetK.mpr
      ⟨pm, (natDegree_le_of_dvd pd fm.ne_zero).trans (fd.le.trans hm)⟩, pi⟩
  rw [restrictedTerm, restrictedWeight, ite_eq_left hs, fd]

/-- The sharp short-divisor limit equals the singular series in degree order. -/
theorem singularPrefix_tendsto {h : K[X]} (hh : h ≠ 0) (hd : h.natDegree ≤ 2)
    (hq : 4096 ≤ qK K) :
    Tendsto (singularPrefix h) atTop (𝓝 (shortSeries h)) := by
  let S (D : ℕ) := (monicDegLeFinsetK K D).filter Irreducible
  have hs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num)).mul_left (3 / 2 : ℝ)
  have he : Tendsto (fun D => restrictedSeries h (S D)) atTop (𝓝 (shortSeries h)) := by
    apply tendsto_tsum_of_dominated_convergence (f := fun D m => restrictedCoeff h (S D) m)
      (g := cum (shortKernel h)) hs
    · intro m
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop m] with D hD
      exact (restrictedCoeff_stable h hD).symm
    · exact Eventually.of_forall fun D m => restrictedCoeff_le hh hd hq (S D) m
  refine he.congr' (Eventually.of_forall fun D => ?_)
  exact restrictedSeries_product hh hd hq (S D) (fun _ hP =>
    ⟨(mem_monicDegLeFinsetK.mp (mem_filter.mp hP).1).1, (mem_filter.mp hP).2⟩)

end

end SuperPolyChar2.Part59
