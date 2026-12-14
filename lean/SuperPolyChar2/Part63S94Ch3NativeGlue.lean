import SuperPolyChar2.Part63S94Ch3CornerGlue
import SuperPolyChar2.Part63S86CaseOneEndpoint

/-! Reuse the two independently checked S86 endpoints with their shared
actual splice. All remaining inputs concern concrete CRT/corner or
compact signed cells, not the collar parity estimate. -/

namespace SuperPolyChar2.Part63.S94Ch3
open Polynomial Finset Filter S94Splice
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem native_caseOne_tuple : TupleFamilyEstimate K :=
  S86.CaseOne.s86_caseOne_uniform

theorem native_collar_of_three_corners
    (Hu : CornerEstimate K uWeight)
    (Hr : CornerEstimate K (fun x n => reverseWeight n (uWeight x n)))
    (HH : CornerEstimate K hWeight) :
    ∃ C : ℝ, 0<C ∧ ∀ x : ℝ, 20000<x → ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], MovingPrimePower.Admissible n h →
        dist (MovingPrimePower.gated n h / s86MovingScale n h)
          (s86MovingCompact x n h / s86MovingScale n h) ≤ C*smoothCollarRate x :=
  uniform_actual_collar (caseOne_of_tupleFamily native_caseOne_tuple)
    (divisor_shell_of_signed_corners Hu Hr HH)

/-- Exact remaining analytic inputs, with native Ch2, native S86 Case 1/2,
and all actual pure-CRT Ch3/splice cells supplied. -/
theorem eventual_pairs_from_remaining_corners
    (H1 : Ch1ActualLimit K) (HK : SignedBoxActualLimit K)
    (H3 : CornerEstimate K s86SmoothDegreeWeight)
    (Hu : CornerEstimate K uWeight)
    (Hr : CornerEstimate K (fun x n => reverseWeight n (uWeight x n)))
    (HH : CornerEstimate K hWeight) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ h : K[X], MovingPrimePower.Admissible n h →
      ∃ P Q : K[X], P.Monic ∧ P.natDegree=n ∧ Irreducible P ∧
        Q.Monic ∧ Q.natDegree=n ∧ Irreducible Q ∧ P≠Q ∧ Q=P+h ∧ P+Q=h :=
  eventual_moving_twins_of_actual_channels H1 (ch3_of_signed_corner H3) HK
    native_caseOne_tuple (divisor_shell_of_signed_corners Hu Hr HH)

end
end SuperPolyChar2.Part63.S94Ch3

#print axioms SuperPolyChar2.Part63.S94Ch3.native_caseOne_tuple
#print axioms SuperPolyChar2.Part63.S94Ch3.native_collar_of_three_corners
#print axioms SuperPolyChar2.Part63.S94Ch3.eventual_pairs_from_remaining_corners
