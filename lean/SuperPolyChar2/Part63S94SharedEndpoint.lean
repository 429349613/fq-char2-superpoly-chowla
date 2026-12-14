import SuperPolyChar2.Part63S94EndpointScope
import SuperPolyChar2.Part63S94CornerShell

/-! Final S94 wiring, taking a single shared reciprocal-corner estimate.
No estimate is asserted by this file: the independent compact signed box
remains separate. Native Case 1/2 and Ch2 are old proof terms. -/

namespace SuperPolyChar2.Part63.S94Endpoint
open Polynomial S94Ch3 S94Splice
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Exactly the two independent analytic inputs once the local corner
engine is recorded as CornerCells. No per-weight copy of it is required. -/
structure SharedInputs (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop where
  corner : CornerCells K
  compactSigned : SignedBoxActualLimit K

theorem divisor_channels_of_common_corner (HC : CornerCells K) :
    Ch1ActualLimit K ∧ Ch3ActualRemainder K ∧ DivisorShellEstimate K :=
  ⟨ch1_of_cells HC,ch3_of_cells HC,divisor_shell_of_cells HC⟩

private theorem s86_estimates_from_divisor_channels
    (D : Ch1ActualLimit K ∧ Ch3ActualRemainder K ∧ DivisorShellEstimate K)
    (HK : SignedBoxActualLimit K) : S86MovingEstimates K :=
  moving_estimates_of_splice (actual_compact_from_channels D.1 D.2.1 HK)
    (caseOne_of_tupleFamily native_caseOne_tuple) D.2.2

/-- Preferred final call after the independently provided CornerCells and
SignedBoxActualLimit have both been discharged. -/
theorem s86_estimates_of_shared_inputs (H : SharedInputs K) : S86MovingEstimates K :=
  s86_estimates_from_divisor_channels (divisor_channels_of_common_corner H.corner) H.compactSigned

theorem pairs_and_density_of_shared_inputs (H : SharedInputs K) :
    EvenMovingPairs K ∧ EvenMovingTwinLimit K :=
  let E := s86_estimates_of_shared_inputs H
  ⟨existence_scope E,uniform_density_scope E⟩

/-- Equivalent final route if the corner worker supplies the proved
uniform per-tag saving first. Conversion uses the existing shared
fixed-tag-to-cell theorem, not a new analytic premise. -/
theorem pairs_and_density_of_short_tags
    (HT : ShortTagSaving K) (HK : SignedBoxActualLimit K) :
    EvenMovingPairs K ∧ EvenMovingTwinLimit K :=
  pairs_and_density_of_shared_inputs ⟨cells_of_short_tags HT,HK⟩

end
end SuperPolyChar2.Part63.S94Endpoint

#print axioms SuperPolyChar2.Part63.S94Endpoint.divisor_channels_of_common_corner
#print axioms SuperPolyChar2.Part63.S94Endpoint.s86_estimates_of_shared_inputs
#print axioms SuperPolyChar2.Part63.S94Endpoint.pairs_and_density_of_shared_inputs
#print axioms SuperPolyChar2.Part63.S94Endpoint.pairs_and_density_of_short_tags
