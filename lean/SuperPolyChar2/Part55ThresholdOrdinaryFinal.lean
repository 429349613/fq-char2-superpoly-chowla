import SuperPolyChar2.Part55OrdinaryRIProfile

/-! # The actual .5207 fixed-shift criterion, with only the arithmetic inputs -/
namespace SuperPolyChar2.Part55ThresholdOrdinaryFinal

open Polynomial Finset Filter
open Part47e Part55ActualSwitched Part55ChenThreshold
open Part55OrdinaryActualTables Part55OrdinaryEndpoint Part55OrdinaryMainAssembly
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- For the actual signed Chen weights, an admissible fixed nonzero shift
has twin primes as soon as the ordinary .5207 distribution and the same
shift's signed Liouville bound hold. The sieve profiles and the switched
and repeated contributions are proved inside the library. -/
theorem fixed_shift_twin_at_5207 (h : K[X]) (hn : h ≠ 0)
    (admissible : ∀ p : K[X], p.Monic → Irreducible p → residueUnitCount p ≤ 1 → p ∣ h)
    (ordinaryBV5207 : ∀ᶠ n in atTop,
      (∑ m ∈ (actualTables h n).support, Part52PrimeDiscrepancy.discrepancy n m (-h)) ≤
        (tolerance/2)*scale h n)
    (sameShiftSignedLiouville : ∀ᶠ n in atTop, signed h n
      (chenWeight n (actualTables h n).lower (actualTables h n).upper) ≤ tolerance*scale h n) :
    ∀ᶠ n in atTop, scale h n/50000 ≤ ((Part55ConditionalTwin.twinLayer h n).card:ℝ) ∧
      (Part55ConditionalTwin.twinLayer h n).Nonempty := by
  have profiles := Part55OrdinaryRIProfile.profile_limits h hn
  exact fixed_shift_of_actual_main_mass h hn admissible
    (actualMainMass_of_profileLimits h profiles) ordinaryBV5207 sameShiftSignedLiouville

end
end SuperPolyChar2.Part55ThresholdOrdinaryFinal

#print axioms SuperPolyChar2.Part55ThresholdOrdinaryFinal.fixed_shift_twin_at_5207
