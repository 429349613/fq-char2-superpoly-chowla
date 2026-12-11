import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

/-! # Finite acyclic terminal-walk tail from a weighted positive contraction -/
namespace SuperPolyChar2.Part55OrdinaryRILabelledTail

open Finset
open scoped Classical

/-- One move here can be a whole upper-to-lower-to-upper pair. -/
structure Walk (ι β : Type*) where
  next : ι → Finset β
  child : ι → β → ι
  rank : ι → ℕ
  coeff : ι → β → ℝ
  source : ι → ℝ
  radius : ι → ℝ
  contract : ℝ

variable {ι β : Type*}
namespace Walk

noncomputable def run (T : Walk ι β) (f : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ T.next i, T.coeff i j * f (T.child i j)

noncomputable def approximant (T : Walk ι β) : ℕ → ι → ℝ
  | 0, _ => 0
  | n+1, i => T.source i + T.run (T.approximant n) i

variable (T : Walk ι β)

theorem exact_tail {v : ι→ℝ} {B : ℝ}
    (rank : ∀ i j, j ∈ T.next i → T.rank (T.child i j) < T.rank i)
    (pos : ∀ i j, j ∈ T.next i → 0≤T.coeff i j)
    (_r0 : ∀ i, 0≤T.radius i) (B0 : 0≤B)
    (κ0 : 0≤T.contract) (κ1 : T.contract<1)
    (A : ∀ i, 0≤T.source i ∧ T.source i≤B*T.radius i)
    (step : ∀ i, T.run T.radius i ≤ T.contract*T.radius i)
    (V : ∀ i, v i=T.source i+T.run v i) :
    ∀ n i, 0 ≤ v i - T.approximant n i ∧
      v i - T.approximant n i ≤ T.contract^n*(B/(1-T.contract))*T.radius i := by
  let C := B/(1-T.contract)
  have Cp : 0≤C := div_nonneg B0 (by linarith)
  have Cbal : B+T.contract*C=C := by
    dsimp [C]
    field_simp [(sub_pos.mpr κ1).ne']
    ring
  have vlen (n : ℕ) : ∀ i : ι, T.rank i = n → 0≤v i ∧ v i≤C*T.radius i := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i eq
      have H j (hj : j ∈ T.next i) := ih (T.rank (T.child i j)) (eq ▸ rank i j hj) (T.child i j) rfl
      rw [V i]
      constructor
      · exact add_nonneg (A i).1 (sum_nonneg fun j hj=>mul_nonneg (pos i j hj) (H j hj).1)
      · have W : T.run v i ≤ C*T.run T.radius i := by
          unfold run
          rw [mul_sum]
          apply sum_le_sum
          intro j hj
          calc _ ≤ _ := mul_le_mul_of_nonneg_left (H j hj).2 (pos i j hj)
               _ = _ := by ring
        calc _ ≤ B*T.radius i + C*T.run T.radius i := add_le_add (A i).2 W
             _ ≤ B*T.radius i + C*(T.contract*T.radius i) := by
               gcongr
               exact step i
             _ = _ := by rw [show B*T.radius i + C*(T.contract*T.radius i) =
                            (B+T.contract*C)*T.radius i by ring,Cbal]
  have vlimit i := vlen (T.rank i) i rfl
  intro n
  induction n with
  | zero =>
    intro i
    simpa only [approximant,sub_zero,pow_zero,one_mul] using vlimit i
  | succ n ih =>
    intro i
    have U : v i - T.approximant (n+1) i =
        ∑ j∈T.next i, T.coeff i j*(v (T.child i j)-T.approximant n (T.child i j)) := by
      rw [V i,approximant,add_sub_add_left_eq_sub]
      unfold run
      rw [←sum_sub_distrib]
      exact sum_congr rfl fun j _=>by ring
    rw [U]
    constructor
    · exact sum_nonneg fun j hj=>mul_nonneg (pos i j hj) (ih (T.child i j)).1
    · calc _ ≤ (T.contract^n*C)*T.run T.radius i := by
             unfold run
             rw [mul_sum]
             apply sum_le_sum
             intro j hj
             calc _ ≤ _ := mul_le_mul_of_nonneg_left (ih (T.child i j)).2 (pos i j hj)
                  _ = _ := by ring
         _ ≤ (T.contract^n*C)*(T.contract*T.radius i) :=
           mul_le_mul_of_nonneg_left (step i) (by positivity)
         _ = _ := by rw [pow_succ]; ring

end Walk
end SuperPolyChar2.Part55OrdinaryRILabelledTail

#print axioms SuperPolyChar2.Part55OrdinaryRILabelledTail.Walk.exact_tail
