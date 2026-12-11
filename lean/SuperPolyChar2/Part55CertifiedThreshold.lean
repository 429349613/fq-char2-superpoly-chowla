import SuperPolyChar2.Part55ChenRemainingIntegrals
import SuperPolyChar2.Part55SwitchSieveAssembly

/-! # Part55: fixed-shift threshold with no numerical premises

The endpoint certificate is discharged in Lean. The sieve-table main term,
ordinary aggregate discrepancy through the 0.5207 window, switched bound,
and one-sided signed Liouville bound for the very same fixed shift remain
visible arithmetic inputs. No boundary statement about a larger BV exponent
is needed: a suitably normalized result above 0.5207 suffices by restriction.
-/
namespace SuperPolyChar2.Part55CertifiedThreshold

open Filter Finset Polynomial Char2Chowla.Part27a1
open scoped BigOperators Classical Topology
open Part55ChenThreshold

variable {K : Type*} [Field K] [Fintype K]

theorem fixed_shift_twin_at_5207_certified [CharP K 2] (h : K[X]) (T : ℕ → Tables K)
    (scale : ℕ → ℝ)
    (sp : ∀ᶠ n in atTop, 0 < scale n)
    (good : ∀ᶠ n in atTop, (T n).Good (zDegree n) (yDegree n))
    (lowerBracket : ∀ᶠ n in atTop, ∀ P ∈ monicIrredFinsetK K n,
      (T n).lower (P+h) ≤ if Part55Chen.roughFactors (zDegree n) (P+h) then 1 else 0)
    (upperBracket : ∀ᶠ n in atTop, ∀ P ∈ monicIrredFinsetK K n,
      ∀ p ∈ Part55Chen.polyBand (zDegree n) (yDegree n) (P+h), 0 ≤ (T n).upper (P+h) p)
    (upperRough : ∀ᶠ n in atTop, ∀ P ∈ monicIrredFinsetK K n,
      Part55Chen.roughFactors (zDegree n) (P+h) →
      ∀ p ∈ Part55Chen.polyBand (zDegree n) (yDegree n) (P+h), 1 ≤ (T n).upper (P+h) p)
    (genuineSieveTableProfile : ∀ᶠ n in atTop,
      (normalizedf (level/z0)-middleModel normalizedF-tolerance/2)*scale n ≤
        ∑ m ∈ (T n).support, (T n).coeff m*primeModel n m)
    (ordinaryBV5207 : ∀ᶠ n in atTop,
      (∀ m ∈ (T n).support, m.Monic ∧ Squarefree m ∧ IsCoprime (-h) m ∧
        m.natDegree ≤ ordinaryLevelDegree n) ∧
      (∑ m ∈ (T n).support, Part52PrimeDiscrepancy.discrepancy n m (-h)) ≤
        (tolerance/2)*scale n)
    (switchedProfileAndError : ∀ᶠ n in atTop, switchedCount h n ≤ (switchedModel+tolerance)*scale n)
    (sameShiftSignedLiouville : ∀ᶠ n in atTop, signed h n (chenWeight n (T n).lower (T n).upper) ≤ tolerance*scale n)
    (repeats : ∀ᶠ n in atTop, repeatCount h n ≤ tolerance*scale n) :
    ∀ᶠ n in atTop, scale n/50000 ≤ ((Part55ConditionalTwin.twinLayer h n).card:ℝ) ∧
      (Part55ConditionalTwin.twinLayer h n).Nonempty := by
  exact fixed_shift_twin_at_5207 h T scale
    Part55ChenRemainingIntegrals.chen_analytic_endpoints_certified sp good
    lowerBracket upperBracket upperRough genuineSieveTableProfile ordinaryBV5207
    switchedProfileAndError sameShiftSignedLiouville repeats


section Switched

open Char2Chowla.Part27b2A Part32a Part48b Part36b1a Part46l5 Part47e Part48e
open Part55SwitchSieveAssembly

/-- Finite ordered degree slices and the numerical window of the already
proved 0.49999 aggregate discrepancy theorem. -/
structure SwitchSlice (K : Type*) [Field K] [Fintype K] (n : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  z : ℕ
  primeCut : ℕ
  radius : ℕ
  range : ℕ
  cutoff : ℕ
  radiusRoom : 2*radius ≤ range
  cutoffMin : 2 ≤ cutoff
  firstRoom : 6*cutoff ≤ a
  cubeRoom : cutoff^3 ≤ a
  logRoom : 224 * Real.log (qK K) ≤ cutoff
  totalDegree : a+b+c=n
  aRoom : primeCut ≤ a
  bRoom : primeCut ≤ b
  cRoom : primeCut ≤ c
  primeRoom : 2*cutoff ≤ primeCut
  nRoom : 100000*cutoff ≤ n
  levelRoom : 100000*range ≤ 49999*n

namespace SwitchSlice

variable [CharP K 2] {n : ℕ} (d : SwitchSlice K n)

noncomputable def main (h : K[X]) : ℝ :=
  ((Iq K d.a : ℝ) * Iq K d.b * Iq K d.c) / profile d.z d.radius h

noncomputable def unweightedError : ℝ :=
  Real.exp 3 * ((d.range:ℝ)+1)^2 *
    ((d.cutoff:ℝ)+((d.a:ℝ)+1)^4+(d.a:ℝ)+2+
      6*(d.range:ℝ)+3*(d.range:ℝ)^2+(d.range:ℝ)^3) *
    (qK K:ℝ)^(n-d.cutoff)

private theorem chooseWeight_exists (h : K[X]) :
    ∃ lam : Finset K[X] → ℝ, lam ∅ = 1 ∧
      ∀ W : ℝ, 0 ≤ W →
        (∀ k : Fin (d.range+1), ∀ m : SquarefreeModuli K k.val,
          aggregatedWeight d.z d.radius h m.1.1 lam ≤ W) →
        (siftedCount d.a d.b d.c d.z h : ℝ) ≤ d.main h + W*d.unweightedError :=
  sieve_bound_switchBV h d.radiusRoom d.cutoffMin d.firstRoom d.cubeRoom d.logRoom
    d.totalDegree d.aRoom d.bRoom d.cRoom d.primeRoom d.nRoom d.levelRoom

/-- One selected coefficient table to which the already proved switched
majorant and BV estimate apply. No bound on its aggregated coefficient
is asserted here. -/
noncomputable def chooseWeight (h : K[X]) : Finset K[X] → ℝ :=
  Classical.choose (d.chooseWeight_exists h)

theorem sifted_bound (h : K[X]) {W : ℝ} (nonneg : 0 ≤ W)
    (coefficientBound : ∀ k : Fin (d.range+1), ∀ m : SquarefreeModuli K k.val,
      aggregatedWeight d.z d.radius h m.1.1 (d.chooseWeight h) ≤ W) :
    (siftedCount d.a d.b d.c d.z h : ℝ) ≤ d.main h + W*d.unweightedError :=
  (Classical.choose_spec (d.chooseWeight_exists h)).2 W nonneg coefficientBound

end SwitchSlice

/-- The already proved switched BV bound is used on each actual sifted
triple slice. The tuple cover, finite Selberg profile-to-model estimate,
and aggregated weight/error budget are separate explicit obligations.
In particular, a Mertens/profile estimate or a weighted moment is not
inferred merely from the unweighted 0.49999 discrepancy theorem. -/
theorem switched_budget_from_BV49999 [CharP K 2] {I : Type*} {n : ℕ}
    (h : K[X]) (A : Finset I) (d : I → SwitchSlice K n) (W : I → ℝ)
    (scale : ℝ) (profileSlack errorSlack : ℝ)
    (cover : switchedCount h n ≤
      ∑ i ∈ A, (siftedCount (d i).a (d i).b (d i).c (d i).z h : ℝ))
    (genuineProfile : (∑ i ∈ A, (d i).main h) ≤ switchedModel*scale + profileSlack)
    (weightedError : (∑ i ∈ A, W i*(d i).unweightedError) ≤ errorSlack)
    (slack : profileSlack + errorSlack ≤ tolerance*scale)
    (weightNonneg : ∀ i ∈ A, 0 ≤ W i)
    (weightBudget : ∀ i ∈ A, ∀ k : Fin ((d i).range+1),
      ∀ m : SquarefreeModuli K k.val,
        aggregatedWeight (d i).z (d i).radius h m.1.1 ((d i).chooseWeight h) ≤ W i) :
    switchedCount h n ≤ (switchedModel+tolerance)*scale := by
  have H := sum_le_sum (fun i hi => (d i).sifted_bound h (weightNonneg i hi) (weightBudget i hi))
  rw [sum_add_distrib] at H
  linarith only [cover, H, genuineProfile, weightedError, slack]

end Switched

end SuperPolyChar2.Part55CertifiedThreshold

#print axioms SuperPolyChar2.Part55CertifiedThreshold.fixed_shift_twin_at_5207_certified
#print axioms SuperPolyChar2.Part55CertifiedThreshold.switched_budget_from_BV49999
