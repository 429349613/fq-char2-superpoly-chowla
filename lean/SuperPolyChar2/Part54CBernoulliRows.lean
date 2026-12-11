import SuperPolyChar2.Part54CStripThreeChannel

/-! # Exact Bernoulli subset moments for finite divisor-row weights -/
namespace SuperPolyChar2.Part54CBernoulliRows

open Finset Part54CStripMajorant Part54CStripThreeChannel
open scoped Classical BigOperators
variable {I A : Type*} [Fintype I]

/-- A row is active exactly when every one of its required places is hit. -/
noncomputable def subsetHit (S : Finset I) (x : I → Bool) : ℝ :=
  if ∀ i ∈ S, x i = true then 1 else 0

/-- The signed coefficient weight evaluated on a hit pattern. -/
noncomputable def subsetWeight (R : Finset A) (rows : A → Finset I)
    (coeff : A → ℝ) (x : I → Bool) : ℝ :=
  ∑ a∈R, coeff a * subsetHit (rows a) x

private noncomputable def restrictedMass (u : I → ℝ) (S : Finset I)
    (i : I) (b : Bool) : ℝ :=
  if i ∈ S ∧ b ≠ true then 0 else bernMass (u i) b

private theorem restrict_eq (u : I → ℝ) (S : Finset I) (x : I → Bool) :
    subsetHit S x * (∏ i : I, bernMass (u i) (x i)) =
      ∏ i : I, restrictedMass u S i (x i) := by
  classical
  by_cases H : ∀ i ∈ S, x i = true
  · rw [subsetHit, ite_eq_left H, one_mul]
    apply prod_congr rfl
    intro i _
    rw [restrictedMass, ite_eq_right]
    rintro ⟨hi,ne⟩
    exact ne (H i hi)
  · rw [subsetHit, ite_eq_right H, zero_mul]
    push Not at H
    obtain ⟨i,hi,hn⟩ := H
    symm
    apply Finset.prod_eq_zero (i := i) (Finset.mem_univ _)
    simp [restrictedMass, hi, hn]

/-- Exact probability of a subset of independent hits for the strip model.
No sign restriction on u is needed for this polynomial/rational identity. -/
theorem mean_subsetHit (u : I → ℝ) (S : Finset I) :
    meanChannel u (subsetHit S) = ∏ i∈S, u i/(1-u i) := by
  classical
  unfold meanChannel
  simp only [restrict_eq]
  rw [← Fintype.prod_sum]
  rw [← Finset.prod_ite_mem_eq S (fun i => u i/(1-u i))]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · rw [Fintype.sum_bool]
    simp [restrictedMass,hi,bernMass]
  · rw [Fintype.sum_bool]
    simp [restrictedMass,hi,bernMass]

/-- Signed coefficients are preserved in expectation. The only geometric
input needed here is the row's exact subset-of-hits encoding. -/
theorem mean_subsetWeight (u : I → ℝ) (R : Finset A) (rows : A → Finset I)
    (coeff : A → ℝ) :
    meanChannel u (subsetWeight R rows coeff) =
      ∑ a∈R, coeff a * ∏ i∈rows a, u i/(1-u i) := by
  classical
  simp only [meanChannel,subsetWeight,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp_rw [mul_assoc]
  rw [←mul_sum]
  exact congrArg (coeff a * ·) (mean_subsetHit u (rows a))

end SuperPolyChar2.Part54CBernoulliRows

#print axioms SuperPolyChar2.Part54CBernoulliRows.mean_subsetHit
#print axioms SuperPolyChar2.Part54CBernoulliRows.mean_subsetWeight
