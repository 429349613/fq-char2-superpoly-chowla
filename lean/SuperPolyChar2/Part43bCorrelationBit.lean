import SuperPolyChar2.Part43bResidueRigidity
import SuperPolyChar2.Part43bNonrational
import SuperPolyChar2.Part43eModEight
import SuperPolyChar2.Part43aFinitePrefix
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # The third binary digit of the genuine Möbius correlation -/
namespace SuperPolyChar2.Part43b
open Char2Chowla.Part27a1 SuperPolyChar2.Part43a SuperPolyChar2.Part43e

/-- Integer congruence for the original unnormalized correlation. -/
theorem correlation_Iq_mod_eight {n : ℕ} (hn : 5 ≤ n) :
    (8:ℤ) ∣ correlationSum n-4*Iq (ZMod 2) ((n-1)/2) := by
  have hc := (ZMod.intCast_eq_intCast_iff' _ _ 8).mp (correlation_mod_eight (by omega : 3≤n))
  have ht := twin_mod_eight hn
  change correlationSum n % 8 = twinSquarefreeCount n % 8 at hc
  omega

theorem correlation_mod_eight_eq_four_iff {n : ℕ} (hn : 5 ≤ n) :
    correlationSum n % 8 = 4 ↔ Odd (Iq (ZMod 2) ((n-1)/2)) := by
  have h := correlation_Iq_mod_eight hn
  rw [Nat.odd_iff]
  omega

private theorem valuation_two_iff (z : ℤ) : padicValInt 2 z=2 ↔ z%8=4 := by
  have h2 := padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) 2 z
  have h3 := padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) 3 z
  norm_num at h2 h3
  by_cases hz : z = 0
  · simp [hz]
  · omega

/-- The exact valuation-two locus, valid in every degree at least five. -/
theorem correlation_valuation_two_iff {n : ℕ} (hn : 5 ≤ n) :
    padicValInt 2 (correlationSum n)=2 ↔ ∃ s : ℕ, Odd s ∧ Squarefree s ∧
      ((n-1)/2=2*s ∨ (n-1)/2=4*s) := by
  rw [valuation_two_iff,correlation_mod_eight_eq_four_iff hn,odd_Iq_iff (by omega)]

open Filter in
open scoped Topology in
theorem correlation_valuation_two_density :
    Tendsto (fun N : ℕ => (countThrough (fun n => padicValInt 2 (correlationSum n)=2) N:ℝ)/N)
      atTop (𝓝 (3/Real.pi^2)) := by
  apply density_congr_tail (P := fun n => Odd (Iq (ZMod 2) ((n-1)/2))) _ paired_parity_density
  exact ⟨5,fun n hn => (correlation_mod_eight_eq_four_iff hn).symm.trans (valuation_two_iff _).symm⟩

/-- Extract the integer bit before passing to binary coefficients. -/
noncomputable def correlationBitSeries : PowerSeries (ZMod 2) :=
  PowerSeries.mk (fun n => ((correlationSum n / 4 : ℤ) : ZMod 2))

theorem correlationBitSeries_coeff {n : ℕ} (hn : 5 ≤ n) :
    PowerSeries.coeff n correlationBitSeries = (Iq (ZMod 2) ((n-1)/2) : ZMod 2) := by
  rw [correlationBitSeries,PowerSeries.coeff_mk,←Int.cast_natCast,ZMod.intCast_eq_intCast_iff']
  have h := correlation_Iq_mod_eight hn
  change correlationSum n / 4 % 2 = (Iq (ZMod 2) ((n-1)/2) : ℤ) % 2
  omega

theorem correlationBitSeries_nonrational :
    ¬ HasBinaryRationalExpression correlationBitSeries := by
  intro h
  obtain ⟨N,P,hP,he⟩ := eventually_periodic_of_binary_rational h
  apply paired_parity_not_eventually_periodic
  refine ⟨max N 5,P,hP,fun n hn => ?_⟩
  have hp := he n (by omega)
  rw [correlationBitSeries_coeff (by omega),correlationBitSeries_coeff (by omega)] at hp
  have hh := (ZMod.natCast_eq_natCast_iff' _ _ 2).mp hp
  rw [Nat.odd_iff,Nat.odd_iff,hh]

/-- Even forgetting every bit except the third, no positive eventual
period is possible for the integer residues modulo eight. -/
theorem correlation_mod_eight_not_eventually_periodic :
    ¬ ∃ N P : ℕ, 0<P ∧ ∀ n≥N, correlationSum (n+P)%8=correlationSum n%8 := by
  rintro ⟨N,P,hP,he⟩
  apply paired_parity_not_eventually_periodic
  refine ⟨max N 5,P,hP,fun n hn => ?_⟩
  rw [←correlation_mod_eight_eq_four_iff (by omega),←correlation_mod_eight_eq_four_iff (by omega),
    he n (by omega)]

end SuperPolyChar2.Part43b
