import SuperPolyChar2.Part53BinaryTwins
import SuperPolyChar2.Part53InfiniteSingular

/-! # Binary almost-all twin asymptotic with the infinite Euler product -/
namespace SuperPolyChar2.Part53BinaryTwins
open Part53TwinNormalizationTransfer Part53InfiniteSingular
noncomputable section

/-- On the actual nonzero binary admissible shifts the ratio of the
degree-n prime-pair count to S(h) I₂(n)/n tends to one in probability,
with S(h) the infinite degree-ordered singular series. -/
theorem strict_u3_almost_all_twins_infinite :
    InProbOne nonzeroAdmissible (fun n x => twins n x/infinitePrimeScale n x) := by
  obtain ⟨w,hw,H⟩ := strict_u3_moving_twins
  exact actual_twins_infinite_prime_of_moving w w hw (fun n _ => w n) H

end
end SuperPolyChar2.Part53BinaryTwins
#print axioms SuperPolyChar2.Part53BinaryTwins.strict_u3_almost_all_twins_infinite
