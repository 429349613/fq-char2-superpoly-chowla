import SuperPolyChar2.Part64EndBridge
import SuperPolyChar2.Part64CollarActual
import SuperPolyChar2.Part64AxisOneBrun

/-! The actual mixed channels and outer collar are unconditional. Only
the two signed long-axis estimates and the low box enter this transfer. -/
namespace SuperPolyChar2.Part64

open Polynomial Filter Part63 Part46f Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem critical_collar_actual : CriticalCollarBound K := by
  obtain ⟨C, _, hc⟩ := unequal_collar_terms (K:=K)
  exact ⟨C,hc⟩

theorem uniform_limit_of_inner_box
    (axisOne : GoldbachAxisOneInner K) (axisTwo : GoldbachAxisTwoInner K)
    (low : ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree = n →
      ∀ d e : ℕ, 100*d ≤ 11*n → 100*e ≤ 11*n →
        |goldbachCofactorCell n H d e / (qK K:ℝ)^(n-1)| * (n:ℝ)^5 ≤ 1) :
    UniformLimit K :=
  uniform_limit_of_signed_boxes (goldbach_signed_box_of_inner axisOne axisTwo low)
    critical_collar_actual

/-- Orientation 1 and all exterior terms are supplied by actual proofs.
The reflected orientation and the small box are the two remaining inputs. -/
theorem uniform_limit_of_reflected_axis_and_low
    (axisTwo : GoldbachAxisTwoInner K)
    (low : ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree = n →
      ∀ d e : ℕ, 100*d ≤ 11*n → 100*e ≤ 11*n →
        |goldbachCofactorCell n H d e / (qK K:ℝ)^(n-1)| * (n:ℝ)^5 ≤ 1) :
    UniformLimit K :=
  uniform_limit_of_inner_box (goldbach_axisOneInner K) axisTwo low


end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.critical_collar_actual
#print axioms SuperPolyChar2.Part64.uniform_limit_of_inner_box

#print axioms SuperPolyChar2.Part64.uniform_limit_of_reflected_axis_and_low
