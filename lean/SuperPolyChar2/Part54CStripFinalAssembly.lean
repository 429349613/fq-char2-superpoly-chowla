import SuperPolyChar2.Part54CStripToBoxes
import SuperPolyChar2.Part54CStripZeroMode

/-! # Turn the actual signed box main and exponentially smaller error
into the normalized Chen transition statement. -/
namespace SuperPolyChar2.Part54CStripFinalAssembly
open Filter Finset Polynomial
open Char2Chowla.Part27a1
open Part54CStripBinaryBox Part54CStripZeroMode Part54CStripBoxes Part54CStripAux
open Part54CStripAggregation Part54CMajorantRows Part54CStripToBoxes Part54CScheduledTransition Part49c
open scoped Classical Topology

noncomputable def signedBoxMain (n : ℕ) : ℝ :=
  expand (auxSupport shift n) (auxSupport shift n) (majorSupport shift n)
    (auxCoeff shift n) (auxCoeff shift n) (majorCoeff shift n) (balancedMain n)

theorem exp_error_absorb {q α L : ℝ} (hq : 1<q) (hα : α<1) :
    ∃ b : ℝ, 1<b ∧ ∀ᶠ n : ℕ in atTop, L*q^(α*n) ≤ q^n/b^n := by
  let b := q^((1-α)/2)
  have hq0 : 0<q := by linarith
  have hb : 1<b := Real.one_lt_rpow hq (by linarith)
  refine ⟨b,hb,?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hb).eventually_ge_atTop L] with n hn
  calc
    _ ≤ b^n*q^(α*n) :=
      mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hq0.le _)
    _ = _ := by
      have bb : b^n = q^((1-α)/2*(n:ℝ)) := by
        unfold b
        rw [Real.rpow_mul hq0.le,Real.rpow_natCast]
      rw [bb,←Real.rpow_add hq0,←Real.rpow_natCast q n,←Real.rpow_sub hq0]
      congr 1
      ring

theorem actual_transition_from_main_and_error {C L : ℝ} (C0 : 0≤C)
    (HM : ∀ᶠ n : ℕ in atTop, signedBoxMain n ≤ C*(qK F:ℝ)^n/(n:ℝ)^3)
    (HE : ∀ᶠ n : ℕ in atTop, ∀ A : ℕ,
      A∈Icc (topMark (qK F) shift.natDegree n+1) (n/2) ∨
      A∈Icc (Part47f.roughCut n) (n/3) →
      |boxMass shift n A - signedBoxMain n| ≤ L*(qK F:ℝ)^((95/100:ℝ)*n)) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * transitionError shift n / (qK F:ℝ)^n) atTop (𝓝 0) := by
  have hq : 1<(qK F:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α:=F))
  obtain ⟨b,hb,E⟩ := exp_error_absorb (L:=L) hq (by norm_num : (95/100:ℝ)<1)
  apply actual_transition_of_pointwise_boxes hb C0
  filter_upwards [HM,HE,E] with n hM hE hAbs A hA
  have H := ((le_abs_self _).trans (hE A hA)).trans hAbs
  linarith

end SuperPolyChar2.Part54CStripFinalAssembly
#print axioms SuperPolyChar2.Part54CStripFinalAssembly.actual_transition_from_main_and_error
