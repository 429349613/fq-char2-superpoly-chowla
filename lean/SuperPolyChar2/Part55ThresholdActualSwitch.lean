import SuperPolyChar2.Part55CertifiedThreshold
import SuperPolyChar2.Part55ActualSwitched

/-! # Fixed-shift threshold with the genuine switched bound discharged -/
namespace SuperPolyChar2.Part55ThresholdActualSwitch

open Filter Finset Polynomial Char2Chowla.Part27a1
open scoped BigOperators Classical Topology
open Part55ChenThreshold Part55SwitchProfile Part47e Char2Chowla.Part27b2A

variable {K : Type*} [Field K] [Fintype K]

/-- For the matching cutoff schedule and arithmetic scale, the fixed-shift
switched side is now a theorem. The ordinary sieve profile, its aggregate
0.5207-scale discrepancy, and the signed Liouville hypothesis at this same
shift are retained unchanged. -/
theorem fixed_shift_twin_at_5207_actual_switch [CharP K 2] (h : K[X]) (hn : h ≠ 0) (T : ℕ → Tables K)
    (good : ∀ᶠ n in atTop, (T n).Good (zDegree n) (yDegree n))
    (lowerBracket : ∀ᶠ n in atTop, ∀ P ∈ monicIrredFinsetK K n,
      (T n).lower (P+h) ≤ if Part55Chen.roughFactors (zDegree n) (P+h) then 1 else 0)
    (upperBracket : ∀ᶠ n in atTop, ∀ P ∈ monicIrredFinsetK K n,
      ∀ p ∈ Part55Chen.polyBand (zDegree n) (yDegree n) (P+h), 0 ≤ (T n).upper (P+h) p)
    (upperRough : ∀ᶠ n in atTop, ∀ P ∈ monicIrredFinsetK K n,
      Part55Chen.roughFactors (zDegree n) (P+h) →
      ∀ p ∈ Part55Chen.polyBand (zDegree n) (yDegree n) (P+h), 1 ≤ (T n).upper (P+h) p)
    (genuineSieveTableProfile : ∀ᶠ n in atTop,
      (normalizedf (level/z0)-middleModel normalizedF-tolerance/2)*Part55ActualSwitched.scale h n ≤
        ∑ m ∈ (T n).support, (T n).coeff m*primeModel n m)
    (ordinaryBV5207 : ∀ᶠ n in atTop,
      (∀ m ∈ (T n).support, m.Monic ∧ Squarefree m ∧ IsCoprime (-h) m ∧
        m.natDegree ≤ ordinaryLevelDegree n) ∧
      (∑ m ∈ (T n).support, Part52PrimeDiscrepancy.discrepancy n m (-h)) ≤
        (tolerance/2)*Part55ActualSwitched.scale h n)
    (sameShiftSignedLiouville : ∀ᶠ n in atTop, signed h n (chenWeight n (T n).lower (T n).upper) ≤ tolerance*Part55ActualSwitched.scale h n)
    (repeats : ∀ᶠ n in atTop, repeatCount h n ≤ tolerance*Part55ActualSwitched.scale h n) :
    ∀ᶠ n in atTop, Part55ActualSwitched.scale h n/50000 ≤ ((Part55ConditionalTwin.twinLayer h n).card:ℝ) ∧
      (Part55ConditionalTwin.twinLayer h n).Nonempty := by
  have sp : ∀ᶠ n in atTop, 0 < Part55ActualSwitched.scale h n := by
    filter_upwards [eventually_ge_atTop 1] with n nn
    have lo := Iq_lower_bound (K:=K) nn
    have pos : 0 < Iq K n := by
      by_contra! hzero
      have hz : Iq K n = 0 := Nat.le_zero.mp hzero
      simp only [hz, mul_zero] at lo
      exact (pow_pos (show 0 < qK K by exact_mod_cast (qK_cast_pos (K:=K))) _).not_ge lo
    unfold Part55ActualSwitched.scale Part55SwitchProfile.localSieveProduct
    refine mul_pos (mul_pos (Real.exp_pos _) (by exact_mod_cast pos)) (prod_pos (fun p hp => ?_))
    rw [Part55SwitchProfile.sievePlaces_filter] at hp
    have O : (1:ℝ)<Part47e.residueUnitCount p := by exact_mod_cast (mem_filter.mp hp).2.2
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ O)
  exact Part55CertifiedThreshold.fixed_shift_twin_at_5207_certified h T
    (Part55ActualSwitched.scale h) sp good lowerBracket upperBracket upperRough
    genuineSieveTableProfile ordinaryBV5207 (Part55ActualSwitched.actual_switched_budget h hn)
    sameShiftSignedLiouville repeats

end SuperPolyChar2.Part55ThresholdActualSwitch

#print axioms SuperPolyChar2.Part55ThresholdActualSwitch.fixed_shift_twin_at_5207_actual_switch
