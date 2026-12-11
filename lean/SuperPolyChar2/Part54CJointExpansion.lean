import SuperPolyChar2.Part54CBernoulliRows
import SuperPolyChar2.Part54CStripAggregation

/-! # Preserve all signed coefficients when opening a three-channel model -/
namespace SuperPolyChar2.Part54CJointExpansion
open Finset Part54CBernoulliRows Part54CStripAggregation
open scoped Classical BigOperators

variable {P U V W : Type*} [Fintype P]

/-- Joint required-hit mass for any table of configurations. No independence
of the three channels is assumed. -/
noncomputable def requiredMoment (D : (P→Bool)×(P→Bool)×(P→Bool) → ℝ)
    (A B C : Finset P) : ℝ :=
  ∑ x : (P→Bool)×(P→Bool)×(P→Bool),
    D x * subsetHit A x.1 * subsetHit B x.2.1 * subsetHit C x.2.2

theorem joint_expand (I : Finset U) (J : Finset V) (L : Finset W)
    (a : U→ℝ) (b : V→ℝ) (c : W→ℝ)
    (A : U→Finset P) (B : V→Finset P) (C : W→Finset P)
    (D : (P→Bool)×(P→Bool)×(P→Bool) → ℝ) :
    (∑ x : (P→Bool)×(P→Bool)×(P→Bool),
      (subsetWeight I A a x.1 * subsetWeight J B b x.2.1 * subsetWeight L C c x.2.2) *
        D x) =
      expand I J L a b c (fun r => requiredMoment D (A r.1) (B r.2.1) (C r.2.2)) := by
  calc
    _ = ∑ x : (P→Bool)×(P→Bool)×(P→Bool),
        (∑ i∈I, a i * (D x * subsetHit (A i) x.1)) *
        (∑ j∈J, b j * subsetHit (B j) x.2.1) *
        (∑ k∈L, c k * subsetHit (C k) x.2.2) := by
      apply sum_congr rfl
      intro x _
      have eq : (∑ i∈I, a i * (D x * subsetHit (A i) x.1)) =
          D x * ∑ i∈I, a i * subsetHit (A i) x.1 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      rw [eq]
      unfold subsetWeight
      ring
    _ = _ := by
      unfold requiredMoment
      rw [expansion_identity]


theorem requiredMoment_nested (D : (P→Bool)×(P→Bool)×(P→Bool)→ℝ)
    (A B C : Finset P) :
    requiredMoment D A B C =
      ∑ a : P→Bool, ∑ b : P→Bool, ∑ c : P→Bool,
        subsetHit A a*subsetHit B b*subsetHit C c * D (a,b,c) := by
  unfold requiredMoment
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  ring

theorem joint_expand_nested (I : Finset U) (J : Finset V) (L : Finset W)
    (a : U→ℝ) (b : V→ℝ) (c : W→ℝ)
    (A : U→Finset P) (B : V→Finset P) (C : W→Finset P)
    (D : (P→Bool)×(P→Bool)×(P→Bool) → ℝ) :
    (∑ x : P→Bool, ∑ y : P→Bool, ∑ z : P→Bool,
      (subsetWeight I A a x * subsetWeight J B b y * subsetWeight L C c z) *
        D (x,y,z)) =
      expand I J L a b c (fun r => requiredMoment D (A r.1) (B r.2.1) (C r.2.2)) := by
  rw [←joint_expand]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type]

end SuperPolyChar2.Part54CJointExpansion
#print axioms SuperPolyChar2.Part54CJointExpansion.joint_expand
#print axioms SuperPolyChar2.Part54CJointExpansion.joint_expand_nested
