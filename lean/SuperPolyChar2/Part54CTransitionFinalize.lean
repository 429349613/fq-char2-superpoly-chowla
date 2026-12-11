import SuperPolyChar2.Part54CScheduledTransition
import SuperPolyChar2.Part54CTransitionWidths
import SuperPolyChar2.Part54CStripAggregation

/-! # Only the explicit strip and triprime box estimates are needed to finish
the normalized actual Chen transition at the Part49 windows. -/
namespace SuperPolyChar2.Part54CTransitionFinalize
open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46d Part47d Part49c Part54CActualTransition Part54CStripMajorant
open Part54CStripAggregation Part54CScheduledTransition Part54CTransitionWidths
open scoped Topology Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem actual_transition_from_box_bounds (h : K[X]) {b C D : ℝ} (hb : 1 < b)
    (S : ∀ᶠ n : ℕ in atTop, stripMass h n ≤
      ((n/2-topMark (qK K) h.natDegree n+1 : ℕ):ℝ) *
        (C*(qK K:ℝ)^n/(n:ℝ)^3 + (qK K:ℝ)^n/b^n))
    (T : ∀ᶠ n : ℕ in atTop, tripleMass h n ≤
      ((n/3-Part47f.roughCut n+1 : ℕ):ℝ) *
        (D*(qK K:ℝ)^n/(n:ℝ)^3 + (qK K:ℝ)^n/b^n)) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * transitionError h n / (qK K:ℝ)^n) atTop (𝓝 0) := by
  have q0 : 0<(qK K:ℝ) := by
    exact_mod_cast (Fintype.card_pos (α:=K))
  have S0 : ∀ᶠ n : ℕ in atTop, 0 ≤ stripMass h n := by
    filter_upwards [eventually_gt_atTop h.natDegree] with n hn
    apply sum_nonneg
    intro F hf
    have hz := add_ne_zero_at_degree (mem_stripPolynomials.mp hf).2.1 hn
    exact (abs_nonneg _).trans (actual_majorant h (F+h) n hz)
  have T0 : ∀ᶠ n : ℕ in atTop, 0 ≤ tripleMass h n := by
    filter_upwards [eventually_gt_atTop h.natDegree,Part47f.cutoff_geometry (C:=0) le_rfl] with n hn geo
    apply sum_nonneg
    intro F hf
    have hz := add_ne_zero_at_degree ((tripleSupport_degree hf).trans geo.2.2.2.1.symm) hn
    exact (abs_nonneg _).trans (actual_majorant h (F+h) n hz)
  exact normalized_transition_of_masses h
    (strip_normalized_tendsto q0 hb (fun n => n/2-topMark (qK K) h.natDegree n) _
      (stripWidth_small h) S0 S)
    (strip_normalized_tendsto q0 hb (fun n => n/3-Part47f.roughCut n) _
      tripleWidth_small T0 T)

end SuperPolyChar2.Part54CTransitionFinalize
#print axioms SuperPolyChar2.Part54CTransitionFinalize.actual_transition_from_box_bounds
