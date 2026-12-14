import SuperPolyChar2.Part64EvenRowPhase
import SuperPolyChar2.Part64EvenRowScale

/-! Exact Möbius signs on a frozen even row in its actual coordinates. -/
namespace SuperPolyChar2.Part64

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a2B Char2Chowla.Part27a3A
open Char2Chowla.Part27b2A Char2Chowla.Part27b2C
open SuperPolyChar2.Part50SwanBridge
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
theorem goldbachEvenRow_dvd_scale {c : K} {P D : K[X]} (hc : c ≠ 0) :
    P ∣ C c*D ↔ P ∣ D := by
  constructor
  · intro h
    have h' := dvd_mul_of_dvd_right h (C c⁻¹)
    rwa [←mul_assoc,←map_mul,inv_mul_cancel₀ hc,map_one,one_mul] at h'
  · exact fun h => dvd_mul_of_dvd_right h _

set_option maxHeartbeats 650000 in
/-- Frozen even-row Möbius factorization in terms of the actual simple
conductor, including its non-monic leading coefficient. -/
theorem goldbachEvenRow_actual_on_class {E D S : K[X]} {m : ℕ}
    (hE : E.IsMonicOfDegree m) (hm : 0 < m) (hD : D ≠ 0) (hd : D.natDegree+1=m)
    (hSmall : S.degree < ((m-1:ℕ):WithBot ℕ))
    (hPeriod : (sqfullPartK D)^2 ∣ S) :
    muK ((E+S)^2+X*D^2) =
      (infSignK E D * chiSingleHcanK (oddModulus D) 0 (splitPairK (C D.leadingCoeff⁻¹*E))) *
      ∏ P ∈ irredSuppK (sqfreePartK D), chiMultiPK D {0} P (splitPairK (E+S)) := by
  have hh := (goldbachEvenRow_oddModulus_support hD).2
  have hP : (sqfullPartK (oddModulus D))^2 ∣ S := by rw [hh.2]; exact hPeriod
  have h := goldbachEvenRow_on_class hE hm hD hd hSmall hP
  dsimp only at h
  rw [h,hh.1]
  apply congrArg (fun z : ℤ => (infSignK E D *
    chiSingleHcanK (oddModulus D) 0 (splitPairK (C D.leadingCoeff⁻¹*E)))*z)
  apply prod_congr rfl
  intro P _
  exact goldbachEvenRow_chi_scale P D (E+S) (inv_ne_zero (leadingCoeff_ne_zero.mpr hD))

end
end SuperPolyChar2.Part64