import SuperPolyChar2.Part64AssemblyCollar
import SuperPolyChar2.Part64BrunEndpoint
import SuperPolyChar2.Part64CollarChTwoLimit

/-! Assembly of the exact signed-box, two mixed channels, and outer collar.
The named analytic inputs below are explicit; this is not the unconditional endpoint. -/
namespace SuperPolyChar2.Part64

open Polynomial Filter Part63 Part46f Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem uniform_limit_of_brun_and_collar
    (hLeft : MixedOneLimit K) (hRight : MixedTwoLimit K) (hCollar : CriticalCollarBound K)
    (axisOne : GoldbachBrunOnePower K) (axisTwo : GoldbachBrunTwoPower K)
    (low : ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree = n →
      ∀ d e : ℕ, 100*d ≤ 11*n → 100*e ≤ 11*n →
        |goldbachCofactorCell n H d e / (qK K:ℝ)^(n-1)| * (n:ℝ)^5 ≤ 1) :
    UniformLimit K := by
  exact uniform_limit_of_actual_channels hLeft hRight
    (goldbach_signed_box_glue axisOne axisTwo low) (collar_comparison_of_bound hCollar)

/-- The two genuine asymmetric mixed channels are already unconditional. -/
theorem mixed_channel_limits : MixedOneLimit K ∧ MixedTwoLimit K := by
  constructor
  · intro x hx ε e
    filter_upwards [unequal_headline_Ch2 (K:=K) x hx ε e] with n h
    exact fun H ha => (h H ha).1
  · intro x hx ε e
    filter_upwards [unequal_headline_Ch2 (K:=K) x hx ε e] with n h
    exact fun H ha => (h H ha).2

/-- Only the genuine signed boxes and total quantitative outer collar remain as inputs. -/
theorem uniform_limit_of_signed_boxes (boxes : GoldbachSignedBoxLimit K)
    (collar : CriticalCollarBound K) : UniformLimit K :=
  uniform_limit_of_actual_channels mixed_channel_limits.1 mixed_channel_limits.2 boxes
    (collar_comparison_of_bound collar)


end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.uniform_limit_of_brun_and_collar

#print axioms SuperPolyChar2.Part64.mixed_channel_limits
#print axioms SuperPolyChar2.Part64.uniform_limit_of_signed_boxes
