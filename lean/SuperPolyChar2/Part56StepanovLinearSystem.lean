import SuperPolyChar2.Part56StepanovBudget
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi

/-! # Finite linear auxiliary-coefficient system for the Stepanov route

Input rows are the explicitly cleared, reduced polynomial pairs for
each allowed Hasse derivative. This module turns their degree budgets
into genuine simultaneous vanishing by finite-dimensional linear algebra.
The proof that the Artin–Schreier jets give such rows is separate.
-/
namespace SuperPolyChar2.Part56StepanovLinearSystem

open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K]

abbrev UnknownIndex (A B : ℕ) := Fin (A+1) × Fin (B+1) × Fin 2 × Fin 2
abbrev RowIndex (A B D : ℕ) := (j : Fin D) ×
    (Fin 2 × Fin (A+B+4*j.val+4))

theorem card_unknowns (A B : ℕ) :
    Fintype.card (UnknownIndex A B)=4*(A+1)*(B+1) := by
  simp only [UnknownIndex,Fintype.card_prod,Fintype.card_fin]
  ring

theorem card_conditions (A B D : ℕ) :
    Fintype.card (RowIndex A B D)=2*D*(A+B+4)+4*D*(D-1) := by
  simp only [RowIndex,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => 2*(A+B+4*j+4))]
  calc
    _ = ∑ j ∈ range D, (2*(A+B+4)+8*j) := sum_congr rfl (fun _ _ => by ring)
    _ = D*(2*(A+B+4))+8*(∑ j∈range D,j) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,mul_sum]
      rfl
    _ = _ := by
      have H := sum_range_id_mul_two D
      nlinarith only [H]

/-- Actual linear map listing every coefficient of the cleared
polynomial pair in each window. -/
noncomputable def conditionMap (A B D : ℕ)
    (rows : Fin D → UnknownIndex A B → Fin 2 → K[X]) :
    (UnknownIndex A B → K) →ₗ[K] (RowIndex A B D → K) where
  toFun w r := ∑ i : UnknownIndex A B, w i * (rows r.1 i r.2.1).coeff r.2.2.val
  map_add' w v := by
    funext r
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' t w := by
    funext r
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

/-- An honest nonzero solution of the simultaneous coefficient
constraints, with **polynomial** vanishing (not only sampled values).
Only the row degree bound and linear dimension comparison are used. -/
theorem exists_auxiliary_coefficients (A B D : ℕ)
    (rows : Fin D → UnknownIndex A B → Fin 2 → K[X])
    (hrows : ∀ j i k, (rows j i k).natDegree < A+B+4*j.val+4)
    (dim : Fintype.card (RowIndex A B D) < Fintype.card (UnknownIndex A B)) :
    ∃ w : UnknownIndex A B → K, w ≠ 0 ∧
      ∀ j k, (∑ i : UnknownIndex A B, C (w i) * rows j i k) = 0 := by
  let M := conditionMap A B D rows
  have E : ∃ w : UnknownIndex A B → K, w ≠ 0 ∧ M w=0 := by
    by_contra! H
    have inj : Function.Injective M := by
      intro x y eq
      have z : M (x-y)=0 := by rw [map_sub,eq,sub_self]
      by_contra ne
      exact H _ (sub_ne_zero.mpr ne) z
    have L := LinearMap.finrank_le_finrank_of_injective (f:=M) inj
    rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card] at L
    exact (not_le_of_gt dim) L
  obtain ⟨w,wn,w0⟩ := E
  refine ⟨w,wn,fun j k => ?_⟩
  ext n
  simp only [finsetSum_coeff,coeff_C_mul,coeff_zero]
  by_cases hn : n < A+B+4*j.val+4
  · exact congrFun w0 ⟨j,k,⟨n,hn⟩⟩
  · exact sum_eq_zero (fun i _ => by
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hrows _ _ _) (Nat.le_of_not_gt hn)),
        mul_zero])

/-- Instantiate the exact strict dimension comparison at the safe
parameters used in the paper proof. -/
theorem exists_auxiliary_coefficients_at_parameters (q A B D : ℕ)
    (hA : 2*(A+1)=q) (hB : 2*B=D+10) (hD : 2≤D) (hQ : D^2≤q)
    (rows : Fin D → UnknownIndex A B → Fin 2 → K[X])
    (hrows : ∀ j i k, (rows j i k).natDegree < A+B+4*j.val+4) :
    ∃ w : UnknownIndex A B → K, w ≠ 0 ∧
      ∀ j k, (∑ i : UnknownIndex A B, C (w i) * rows j i k) = 0 := by
  apply exists_auxiliary_coefficients A B D rows hrows
  rw [card_conditions,card_unknowns]
  have H := Part56StepanovBudget.strict_unknown_budget (q:=q) (A:=A) (B:=B) (D:=D)
    (by exact_mod_cast hA) (by exact_mod_cast hB) (by exact_mod_cast hD) (by exact_mod_cast hQ)
  exact_mod_cast (show ((2*D*(A+B+4)+4*D*(D-1) : ℕ):ℤ) < ((4*(A+1)*(B+1) : ℕ):ℤ) by
    push_cast [Nat.cast_sub (show 1≤D by omega)]
    exact H)

end SuperPolyChar2.Part56StepanovLinearSystem
#print axioms SuperPolyChar2.Part56StepanovLinearSystem.exists_auxiliary_coefficients_at_parameters