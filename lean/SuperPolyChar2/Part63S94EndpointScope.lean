import SuperPolyChar2.Part63S94Ch3NativeGlue

/-! Scope-only checks for the S94 endpoint. No analytic premise is
discharged here. The statement includes all sufficiently large degrees,
but only the admissible targets of strictly lower degree. -/

namespace SuperPolyChar2.Part63.S94Endpoint
open Polynomial Filter Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section

/-- Both witnesses are monic irreducibles of the same degree, not factors
of one monic polynomial of that degree. -/
def TwinWitness {K : Type*} [Field K] (n : ℕ) (h : K[X]) : Prop :=
  ∃ P Q : K[X], P.Monic ∧ P.natDegree=n ∧ Irreducible P ∧
    Q.Monic ∧ Q.natDegree=n ∧ Irreducible Q ∧ P≠Q ∧ Q=P+h ∧ P+Q=h

/-- The field and its finite structure are fixed before the threshold.
The threshold is independent of every admissible moving h. -/
def EvenMovingPairs (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ h : K[X], MovingPrimePower.Admissible n h → TwinWitness n h

def EvenMovingTwinLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
    dist ((n:ℝ)^2 * (MovingPrimePower.twins n h).card / s86MovingScale n h) 1 < ε

section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
theorem admissible_when_card_two (hq : qK K=2) {n : ℕ} {h : K[X]} :
    MovingPrimePower.Admissible n h ↔ h≠0 ∧ h.degree<n ∧ (X*(X+1):K[X])∣h := by
  unfold MovingPrimePower.Admissible
  constructor
  · exact fun a => ⟨a.1,a.2.1,a.2.2 hq⟩
  · exact fun a => ⟨a.1,a.2.1,fun _ => a.2.2⟩

omit [CharP K 2] in
theorem admissible_when_card_ne_two (hq : qK K≠2) {n : ℕ} {h : K[X]} :
    MovingPrimePower.Admissible n h ↔ h≠0 ∧ h.degree<n := by
  unfold MovingPrimePower.Admissible
  constructor
  · exact fun a => ⟨a.1,a.2.1⟩
  · exact fun a => ⟨a.1,a.2,fun b => (hq b).elim⟩

/-- The exact six-input existing theorem has the desired quantifier order
and every witness field, with no alteration to the admissible set. -/
theorem current_endpoint_scope
    (H1 : S94Splice.Ch1ActualLimit K) (HK : S94Splice.SignedBoxActualLimit K)
    (H3 : S94Ch3.CornerEstimate K s86SmoothDegreeWeight)
    (Hu : S94Ch3.CornerEstimate K S94Splice.uWeight)
    (Hr : S94Ch3.CornerEstimate K (fun x n => S94Splice.reverseWeight n (S94Splice.uWeight x n)))
    (HH : S94Ch3.CornerEstimate K S94Splice.hWeight) : EvenMovingPairs K :=
  S94Ch3.eventual_pairs_from_remaining_corners H1 HK H3 Hu Hr HH

theorem uniform_density_scope (H : S86MovingEstimates K) : EvenMovingTwinLimit K := by
  exact MovingPrimePower.uniform_twins_of_gated (c:=(1:ℝ)/9) (by norm_num)
    (Eventually.of_forall fun _ _ hh => movingSingular_ge_ninth hh.2.2)
    H.gated_limit

theorem existence_scope (H : S86MovingEstimates K) : EvenMovingPairs K :=
  moving_eventually_pairs_of_s86 H

/-- Verify the q=2 spelling explicitly without moving N inside the h binder. -/
theorem q_two_endpoint_scope (hq : qK K=2) (E : EvenMovingPairs K) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ h : K[X], h≠0 → h.degree<n → (X*(X+1):K[X])∣h → TwinWitness n h := by
  obtain ⟨N,H⟩ := E
  exact ⟨N,fun n hn h h0 hd ha=> H n hn h ((admissible_when_card_two hq).mpr ⟨h0,hd,ha⟩)⟩

/-- On a larger field there is no additional linear obstruction, but the
degree and nonzero conditions are exactly as before. -/
theorem larger_field_endpoint_scope (hq : qK K≠2) (E : EvenMovingPairs K) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ h : K[X], h≠0 → h.degree<n → TwinWitness n h := by
  obtain ⟨N,H⟩ := E
  exact ⟨N,fun n hn h h0 hd=> H n hn h ((admissible_when_card_ne_two hq).mpr ⟨h0,hd⟩)⟩

end
end
end SuperPolyChar2.Part63.S94Endpoint

#print axioms SuperPolyChar2.Part63.S94Endpoint.current_endpoint_scope
#print axioms SuperPolyChar2.Part63.S94Endpoint.uniform_density_scope
#print axioms SuperPolyChar2.Part63.S94Endpoint.q_two_endpoint_scope
#print axioms SuperPolyChar2.Part63.S94Endpoint.larger_field_endpoint_scope
