import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.PowerSeries.Basic

/-! Polynomial Taylor jets give root multiplicity by inverse translation. -/

namespace SuperPolyChar2.Part56StepanovTaylor

open Polynomial

variable {K : Type*} [Field K]

theorem dvd_of_taylor_coeff_zero (P : K[X]) (u : K) (m : ℕ)
    (hz : ∀ j < m, (P.comp (X + C u)).coeff j = 0) :
    (X - C u)^m ∣ P := by
  have h : X^m ∣ P.comp (X + C u) := X_pow_dvd_iff.mpr hz
  simpa only [pow_comp, X_comp] using (dvd_comp_X_add_C_iff (X^m) P u).mp h

theorem dvd_of_series_taylor_coeff_zero (P : K[X]) (u : K) (m : ℕ)
    (hz : ∀ j < m, PowerSeries.coeff j (↑(P.comp (X + C u)) : PowerSeries K) = 0) :
    (X - C u)^m ∣ P := by
  apply dvd_of_taylor_coeff_zero P u m
  intro j hj
  simpa only [Polynomial.coeff_coe] using hz j hj

theorem rootMultiplicity_of_series_taylor_coeff_zero {P : K[X]} (hP : P ≠ 0)
    (u : K) (m : ℕ)
    (hz : ∀ j < m, PowerSeries.coeff j (↑(P.comp (X + C u)) : PowerSeries K) = 0) :
    m ≤ rootMultiplicity u P :=
  (le_rootMultiplicity_iff hP).mpr (dvd_of_series_taylor_coeff_zero P u m hz)

theorem rootMultiplicity_of_series_taylor_dvd {P : K[X]} (hP : P ≠ 0)
    (u : K) (m : ℕ)
    (hz : PowerSeries.X ^ m ∣ (↑(P.comp (X + C u)) : PowerSeries K)) :
    m ≤ rootMultiplicity u P :=
  rootMultiplicity_of_series_taylor_coeff_zero hP u m (PowerSeries.X_pow_dvd_iff.mp hz)

end SuperPolyChar2.Part56StepanovTaylor

#print axioms SuperPolyChar2.Part56StepanovTaylor.rootMultiplicity_of_series_taylor_coeff_zero
