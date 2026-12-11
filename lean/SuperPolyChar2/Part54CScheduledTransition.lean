import SuperPolyChar2.Part54CActualTransition
import SuperPolyChar2.Part49c3FastSchedule

/-! # The actual older Part49 cutoffs satisfy the weighted transition interface -/
namespace SuperPolyChar2.Part54CScheduledTransition
open Finset Polynomial Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46d Part47d Part49c Part54CActualTransition Part54CWeightedTransition Part54CStripMajorant
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem scheduled_actual_transition (h : K[X]) :
    ∀ᶠ n : ℕ in atTop,
      let z := Part47f.roughCut n
      let y := topMark (qK K) h.natDegree n
      |(∑ F ∈ monicIrredFinsetK K n, shiftedChen h n (F+h)) -
        sieveSumReal (shiftedChen h n) h n z y| ≤
        (∑ F ∈ stripPolynomials K n y, majorant h (F+h) n) +
        2*(∑ F ∈ tripleSupport K z (n-3*z), majorant h (F+h) n) := by
  obtain ⟨_,_,G⟩ := fast_geometry (q:=qK K) Fintype.one_lt_card h.natDegree
  filter_upwards [G,Part47f.cutoff_geometry (C:=0) le_rfl,eventually_gt_atTop h.natDegree] with n hg hc hd
  exact actual_transition_le h hd hg.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1


noncomputable def stripMass (h : K[X]) (n : ℕ) : ℝ :=
  ∑ F ∈ stripPolynomials K n (topMark (qK K) h.natDegree n), majorant h (F+h) n

noncomputable def tripleMass (h : K[X]) (n : ℕ) : ℝ :=
  ∑ F ∈ tripleSupport K (Part47f.roughCut n) (n-3*Part47f.roughCut n),
    majorant h (F+h) n

noncomputable def transitionError (h : K[X]) (n : ℕ) : ℝ :=
  |(∑ F ∈ monicIrredFinsetK K n, shiftedChen h n (F+h)) -
    sieveSumReal (shiftedChen h n) h n (Part47f.roughCut n) (topMark (qK K) h.natDegree n)|

theorem normalized_transition_of_masses (h : K[X])
    (hs : Tendsto (fun n : ℕ => (n:ℝ)^2 * stripMass h n / (qK K:ℝ)^n) atTop (𝓝 0))
    (ht : Tendsto (fun n : ℕ => (n:ℝ)^2 * tripleMass h n / (qK K:ℝ)^n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * transitionError h n / (qK K:ℝ)^n) atTop (𝓝 0) := by
  have U := hs.add (ht.const_mul (2:ℝ))
  rw [mul_zero,add_zero] at U
  apply squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (by positivity)) _ U
  filter_upwards [scheduled_actual_transition h] with n hN
  have hB : transitionError h n ≤ stripMass h n + 2*tripleMass h n := hN
  calc
    _ ≤ (n:ℝ)^2 * (stripMass h n + 2*tripleMass h n) / (qK K:ℝ)^n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (sq_nonneg _)) (by positivity)
    _ = _ := by ring

end SuperPolyChar2.Part54CScheduledTransition
#print axioms SuperPolyChar2.Part54CScheduledTransition.scheduled_actual_transition
#print axioms SuperPolyChar2.Part54CScheduledTransition.normalized_transition_of_masses
