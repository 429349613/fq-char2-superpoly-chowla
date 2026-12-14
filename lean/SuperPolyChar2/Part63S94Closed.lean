import SuperPolyChar2.Part63S94NativeCornerEndpoint
import SuperPolyChar2.Part63CompactAxisActual

/-! Unconditional S94 moving-shift twin-prime existence and asymptotic
over every fixed finite field of characteristic two. -/

namespace SuperPolyChar2.Part63.S94Endpoint

theorem even_moving_pairs_and_density (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    EvenMovingPairs K ∧ EvenMovingTwinLimit K :=
  pairs_and_density_of_signed_box (S94Splice.signedBox_actual K)

end SuperPolyChar2.Part63.S94Endpoint

