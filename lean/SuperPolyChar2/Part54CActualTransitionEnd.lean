import SuperPolyChar2.Part54CStripFinalAssembly
import SuperPolyChar2.Part54CStripConcreteMain
import SuperPolyChar2.Part54CStripErrorComplete

/-! # End-to-end transition bound for the actual binary signed Chen weight -/
namespace SuperPolyChar2.Part54CActualTransitionEnd
open Polynomial Filter Finset
open Char2Chowla.Part27a1
open Part54CStripBinaryBox Part54CScheduledTransition
open Part54CStripFinalAssembly Part54CStripConcreteMain
open scoped Topology

/-- This removes the actual Buchstab transition at scale 2^n/n^2. It does
not bound the remaining signed sieve main term. -/
theorem actual_chen_transition :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * transitionError shift n / (qK F:ℝ)^n)
      atTop (𝓝 0) := by
  obtain ⟨C,C0,M⟩ := weighted_zero_mode_upper
  obtain ⟨L,_,E⟩ := Part54CStripErrorComplete.eventual_box_error
  have q : (qK F:ℝ)=2 := by norm_num [qK]
  have same (n : ℕ) : Part54CStripError.mainMass n = signedBoxMain n := by
    unfold Part54CStripError.mainMass signedBoxMain Part54CStripAggregation.expand
    refine Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_product]) ?_
    intro r _
    rfl
  refine actual_transition_from_main_and_error (L:=L) C0 ?_ ?_
  · exact M
  · simpa only [q,same] using E

end SuperPolyChar2.Part54CActualTransitionEnd
#print axioms SuperPolyChar2.Part54CActualTransitionEnd.actual_chen_transition
