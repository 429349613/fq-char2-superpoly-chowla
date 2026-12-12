import SuperPolyChar2.Part59Arithmetic
import SuperPolyChar2.Part53AdditiveMinorArc
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Removing proper prime powers from the unit correlation

The unit mask belongs to the first bounded weight. It is identically one
on primes of degree larger than the degree of the nonzero shift. Translation
by the shift then exchanges the two monic layers in characteristic two.
-/

namespace SuperPolyChar2.Part59

open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part46h1 Part53AdditiveVaughanArithmetic
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] {h : K[X]} {n : ℕ}

/-- The first members of ordered prime pairs with prescribed shift. -/
def primePairs (h : K[X]) (n : ℕ) : Finset K[X] :=
  (monics K n).filter fun F => Irreducible F ∧ Irreducible (F + h)

private theorem translate_monic (hn : h.natDegree < n) {F : K[X]} (hF : F ∈ monics K n) :
    F + h ∈ monics K n := by
  obtain ⟨hm, hd⟩ := mem_monic_layer.mp hF
  have hh : h.natDegree < F.natDegree := hd.symm ▸ hn
  exact mem_monic_layer.mpr ⟨hm.add_of_left (degree_lt_degree hh),
    (natDegree_add_eq_left_of_natDegree_lt hh).trans hd⟩

private theorem mangoldt_abs_le (hn : 0 < n) {F : K[X]} (hF : F ∈ monics K n) :
    |(mangoldt F : ℝ)| ≤ n := by
  obtain ⟨hm, hd⟩ := mem_monic_layer.mp hF
  obtain ⟨lo, hi⟩ := Part52PrimeVaughan.primePowerWeight_bounds hn hm hd
  rw [mangoldt, hd, abs_of_nonneg (by exact_mod_cast lo)]
  exact_mod_cast hi

variable [CharP K 2]

/-- Replace one Mangoldt factor against any weight bounded by n on the monic layer. -/
private theorem replace_mangoldt (hn : 0 < n) (A : K[X] → ℝ)
    (hA : ∀ F ∈ monics K n, |A F| ≤ n) :
    |(∑ F ∈ monics K n, (mangoldt F : ℝ) * A F) -
      ∑ F ∈ monics K n, if Irreducible F then (n : ℝ) * A F else 0| ≤
      (n : ℝ)^2 * Real.sqrt (qK K : ℝ)^n := by
  let phase (F : K[X]) := if F ∈ monics K n then A F / (n : ℝ) else 0
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have hphase (F : K[X]) : |phase F| ≤ 1 := by
    unfold phase
    split_ifs with hF
    · rw [abs_div, abs_of_pos np, div_le_iff₀ np, one_mul]
      exact hA F hF
    · simp
  have scale (F : K[X]) (hF : F ∈ monics K n) : (n : ℝ) * phase F = A F := by
    rw [show phase F = A F / (n : ℝ) from ite_eq_left hF, mul_div_cancel₀ _ np.ne']
  have bound := Part53AdditiveMinorArc.additive_proper_prime_power_error phase hphase hn
  have lhs : (n : ℝ) * (∑ F ∈ monics K n, (mangoldt F : ℝ) * phase F) =
      ∑ F ∈ monics K n, (mangoldt F : ℝ) * A F := by
    rw [mul_sum]
    exact sum_congr rfl fun F hF => by rw [mul_left_comm, scale F hF]
  have rhs : (n : ℝ) * ((n : ℝ) * ∑ P ∈ monicIrredFinsetK K n, phase P) =
      ∑ F ∈ monics K n, if Irreducible F then (n : ℝ) * A F else 0 := by
    have e : (monics K n).filter Irreducible = monicIrredFinsetK K n := rfl
    rw [← e, mul_sum, mul_sum, sum_filter]
    exact sum_congr rfl fun F hF => by rw [scale F hF]
  rw [← lhs, ← rhs, ← mul_sub, abs_mul, abs_of_pos np, pow_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left bound np.le

/-- Each side costs at most n² q^(n/2), including the unit restriction. -/
theorem unitCorrelation_prime_error (h0 : h ≠ 0) (hn : h.natDegree < n) :
    |unitCorrelation h n - (n : ℝ)^2 * (primePairs h n).card| ≤
      2 * ((n : ℝ)^2 * Real.sqrt (qK K : ℝ)^n) := by
  have np : 0 < n := Nat.zero_lt_of_lt hn
  let A (F : K[X]) : ℝ := if IsCoprime F h then (mangoldt (F + h) : ℝ) else 0
  let B (F : K[X]) : ℝ := if Irreducible (F + h) then (n : ℝ) else 0
  have first := replace_mangoldt np A (by
    intro F hF
    unfold A
    split_ifs
    · exact mangoldt_abs_le np (translate_monic hn hF)
    · simp)
  have second := replace_mangoldt np B (by
    intro F _
    unfold B
    split_ifs <;> simp)
  have start : (∑ F ∈ monics K n, (mangoldt F : ℝ) * A F) = unitCorrelation h n := by
    unfold A unitCorrelation
    exact sum_congr rfl fun F _ => by rw [mul_ite, mul_zero]
  have middle : (∑ F ∈ monics K n, if Irreducible F then (n : ℝ) * A F else 0) =
      ∑ F ∈ monics K n, (mangoldt F : ℝ) * B F := by
    have inv (F : K[X]) : F + h + h = F := by
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    refine sum_bij' (fun F _ => F + h) (fun F _ => F + h)
      (fun _ hF => translate_monic hn hF) (fun _ hF => translate_monic hn hF)
      (fun F _ => inv F) (fun F _ => inv F) ?_
    intro F hF
    unfold A B
    rw [inv]
    by_cases hi : Irreducible F
    · have hc : IsCoprime F h := hi.coprime_iff_not_dvd.mpr fun dvd =>
        (not_le.mpr hn) ((mem_monic_layer.mp hF).2 ▸ natDegree_le_of_dvd dvd h0)
      rw [ite_eq_left hi, ite_eq_left hc, ite_eq_left hi, mul_comm]
    · rw [ite_eq_right hi, ite_eq_right hi, mul_zero]
  have finish : (∑ F ∈ monics K n, if Irreducible F then (n : ℝ) * B F else 0) =
      (n : ℝ)^2 * (primePairs h n).card := by
    calc
      _ = ∑ _F ∈ primePairs h n, (n : ℝ)^2 := by
        rw [primePairs, sum_filter]
        apply sum_congr rfl
        intro F _
        unfold B
        by_cases hi : Irreducible F <;> by_cases hj : Irreducible (F + h) <;>
          simp [hi, hj, pow_two]
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [start, middle] at first
  rw [finish] at second
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add first second)

/-- After normalization by the number of monics, proper prime powers have zero mass. -/
theorem unitCorrelation_prime_error_tendsto (h0 : h ≠ 0) :
    Tendsto (fun n : ℕ => (unitCorrelation h n - (n : ℝ)^2 * (primePairs h n).card) /
      (qK K : ℝ)^n) atTop (𝓝 0) := by
  have qpos : 0 < (qK K : ℝ) := qK_cast_pos (K := K)
  have ratio : Real.sqrt (qK K : ℝ) / (qK K : ℝ) < 1 := by
    rw [div_lt_iff₀ qpos, one_mul]
    exact (Real.sqrt_lt' qpos).mpr (by nlinarith [qK_cast_ge_two (K := K)])
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity) ratio).const_mul 2
  rw [mul_zero] at lim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ lim
  filter_upwards [eventually_gt_atTop h.natDegree] with n hn
  rw [abs_div, abs_of_pos (pow_pos qpos n), div_pow, ← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (unitCorrelation_prime_error h0 hn) (pow_pos qpos n).le

/-- Transfer a normalized unit-correlation limit to the ordered prime-pair count. -/
theorem primePairs_tendsto (h0 : h ≠ 0) {S : ℝ}
    (main : Tendsto (fun n : ℕ => unitCorrelation h n / (qK K : ℝ)^n) atTop (𝓝 S)) :
    Tendsto (fun n : ℕ => (n : ℝ)^2 * (primePairs h n).card / (qK K : ℝ)^n)
      atTop (𝓝 S) := by
  have lim := main.sub (unitCorrelation_prime_error_tendsto h0)
  rw [sub_zero] at lim
  apply lim.congr'
  filter_upwards with n
  rw [← sub_div, sub_sub_cancel]

/-- A positive normalized limit gives a prime pair in every sufficiently large degree. -/
theorem primePairs_eventually (h0 : h ≠ 0) {S : ℝ} (hS : 0 < S)
    (main : Tendsto (fun n : ℕ => unitCorrelation h n / (qK K : ℝ)^n) atTop (𝓝 S)) :
    ∀ᶠ n : ℕ in atTop, ∃ P : K[X], P.Monic ∧ P.natDegree = n ∧
      Irreducible P ∧ Irreducible (P + h) := by
  filter_upwards [(primePairs_tendsto h0 main).eventually (lt_mem_nhds hS)] with n hn
  have hne : (primePairs h n).Nonempty := by
    by_contra hempty
    change 0 < (n : ℝ)^2 * (primePairs h n).card / (qK K : ℝ)^n at hn
    simp [not_nonempty_iff_eq_empty.mp hempty] at hn
  obtain ⟨P, hP⟩ := hne
  obtain ⟨hmon, hirr, hshift⟩ := mem_filter.mp hP
  obtain ⟨hm, hd⟩ := mem_monic_layer.mp hmon
  exact ⟨P, hm, hd, hirr, hshift⟩

end

end SuperPolyChar2.Part59
