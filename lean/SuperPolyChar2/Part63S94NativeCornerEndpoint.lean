import SuperPolyChar2.Part63S94SharedEndpoint
import SuperPolyChar2.Part63S94CornerActual

/-! Feed the actual S94 fixed-tag corner theorem into the shared endpoint.
The distinct compact signed-box estimate is the only remaining input to
the final pair and relative-density statement. -/

namespace SuperPolyChar2.Part63.S94Endpoint
open Polynomial Filter S94Ch3 S94Splice
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem native_corner_channels :
    Ch1ActualLimit K ∧ Ch3ActualRemainder K ∧ DivisorShellEstimate K :=
  divisor_channels_of_short_tags (s94_corner_tag_input K)

theorem native_actual_s86_collar :
    ∃ C : ℝ, 0<C ∧ ∀ x : ℝ, 20000<x → ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], MovingPrimePower.Admissible n h →
        dist (MovingPrimePower.gated n h / s86MovingScale n h)
          (s86MovingCompact x n h / s86MovingScale n h) ≤ C*smoothCollarRate x :=
  uniform_actual_collar (caseOne_of_tupleFamily native_caseOne_tuple) native_corner_channels.2.2

theorem pairs_and_density_of_signed_box (H : SignedBoxActualLimit K) :
    EvenMovingPairs K ∧ EvenMovingTwinLimit K :=
  pairs_and_density_of_short_tags (s94_corner_tag_input K) H

end
end SuperPolyChar2.Part63.S94Endpoint

#print axioms SuperPolyChar2.Part63.S94Endpoint.native_corner_channels
#print axioms SuperPolyChar2.Part63.S94Endpoint.native_actual_s86_collar
#print axioms SuperPolyChar2.Part63.S94Endpoint.pairs_and_density_of_signed_box
