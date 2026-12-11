import SuperPolyChar2.Part55OrdinaryBudget
import SuperPolyChar2.Part55ThresholdNoRepeat

/-! # Actual-table reduction of the .5207 fixed-shift endpoint -/
namespace SuperPolyChar2.Part55OrdinaryEndpoint
open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part47e Part48e Part46l5
open Part55OrdinaryProfile Part55OrdinaryActualTables Part55OrdinaryBudget
open Part55ActualSwitched Part55SwitchSieveAssembly Part55SwitchProfile Part55ChenThreshold Part55UniversalMertens
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def actualNorm (h : K[X]) (n : ℕ) : ℝ :=
  Real.exp Real.eulerMascheroniConstant * localSieveProduct (zDegree n) h

theorem actualNorm_nonneg (h : K[X]) (n : ℕ) : 0 ≤ actualNorm h n := by
  unfold actualNorm localSieveProduct
  apply mul_nonneg (Real.exp_pos _).le
  apply prod_nonneg
  intro p hp
  rw [sievePlaces_filter] at hp
  have H : (1:ℝ)<residueUnitCount p := by exact_mod_cast (mem_filter.mp hp).2.2
  exact sub_nonneg.mpr (inv_lt_one_of_one_lt₀ H).le

/-- The exact remaining analytic ordinary-sieve obligation, with authentic
CRT table masses on the unmarked row and all marked rows. -/
def ActualMainMass (h : K[X]) : Prop :=
  ∀ᶠ n in atTop, let T := actualTables h n
    actualNorm h n*(normalizedf (level/z0)-tolerance/20) ≤ localMass T.lowerSupport T.lowerCoeff ∧
    (∀ p ∈ T.band, localMass (T.upperSupport p) (T.upperCoeff p) ≤
       actualNorm h n*(normalizedF ((level-(p.natDegree:ℝ)/n)/z0)+tolerance/20))

theorem fixed_shift_of_actual_main_mass (h : K[X]) (hn : h ≠ 0)
    (admissible : ∀ p : K[X], p.Monic → Irreducible p → residueUnitCount p≤1 → p∣h)
    (mainMass : ActualMainMass h)
    (ordinaryBV5207 : ∀ᶠ n in atTop,
      (∑ m ∈ (actualTables h n).support, Part52PrimeDiscrepancy.discrepancy n m (-h)) ≤
        (tolerance/2)*scale h n)
    (sameShiftSignedLiouville : ∀ᶠ n in atTop, signed h n
      (chenWeight n (actualTables h n).lower (actualTables h n).upper) ≤ tolerance*scale h n) :
    ∀ᶠ n in atTop, scale h n/50000 ≤ ((Part55ConditionalTwin.twinLayer h n).card:ℝ) ∧
      (Part55ConditionalTwin.twinLayer h n).Nonempty := by
  have good : ∀ᶠ n in atTop, (actualTables h n).Good (zDegree n) (yDegree n) := by
    filter_upwards [eventually_ge_atTop (100:ℕ)] with n hn
    exact actual_good h hn
  have rows : ∀ᶠ n in atTop, ∀ P ∈ monicIrredFinsetK K n,
      (actualTables h n).lower (P+h) ≤ (if Part55Chen.roughFactors (zDegree n) (P+h) then 1 else 0) ∧
      (∀ p ∈ Part55Chen.polyBand (zDegree n) (yDegree n) (P+h),
        0≤(actualTables h n).upper (P+h) p ∧
        (Part55Chen.roughFactors (zDegree n) (P+h) → 1≤(actualTables h n).upper (P+h) p)) := by
    filter_upwards [eventually_gt_atTop h.natDegree] with n hdegree P pP
    exact actual_brackets h hdegree (by unfold zDegree; omega) admissible pP
  have model := eventually_ordinary_main h (actualNorm h) (actualNorm_nonneg h) mainMass
  have model' : ∀ᶠ n in atTop,
      (normalizedf (level/z0)-middleModel normalizedF-tolerance/2)*scale h n ≤
        ∑ m ∈ (actualTables h n).support, (actualTables h n).coeff m*primeModel n m := by
    filter_upwards [model] with n H
    have E : scale h n=(Iq K n:ℝ)*actualNorm h n := by unfold scale actualNorm; ring
    rw [E]
    exact H
  have win := (tendsto_atTop.mp ordinary_tends) (h.natDegree+1)
  have bv := (eventually_ge_atTop (100:ℕ)).and (win.and ordinaryBV5207)
  exact Part55ThresholdNoRepeat.fixed_shift_twin_at_5207_no_switch_or_repeat h hn
    (actualTables h) good (rows.mono (fun _ H P pP => (H P pP).1))
    (rows.mono (fun _ H P pP Q pQ => ((H P pP).2 Q pQ).1))
    (rows.mono (fun _ H P pP r Q pQ => ((H P pP).2 Q pQ).2 r)) model'
    (bv.mono (fun n H => ⟨fun m hm => actual_reduced h H.1 hn (by omega) m hm,H.2.2⟩))
    sameShiftSignedLiouville

end
end SuperPolyChar2.Part55OrdinaryEndpoint

#print axioms SuperPolyChar2.Part55OrdinaryEndpoint.fixed_shift_of_actual_main_mass
