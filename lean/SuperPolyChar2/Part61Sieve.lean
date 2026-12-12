import SuperPolyChar2.Part36b1bRarePairsAndDivisors
import SuperPolyChar2.Part51Mobius

/-!
# Square divisors in a fixed derivative fiber

A square divisor survives differentiation in characteristic two. For a
fixed divisor, the obstruction on low degree differences separates the
solutions by their high coefficients.
-/

namespace SuperPolyChar2.Part61

open Polynomial Finset Part36b1b Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open scoped Classical

noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

attribute [local instance] fintypeDegreeLTK

/-- No nonzero polynomial of degree less than `k` can give the indicated
square divisibility after multiplication by `M`. -/
def Obstructs (k : ℕ) (M R : K[X]) : Prop :=
  ∀ Y : K[X], Y.degree < (k : WithBot ℕ) → R^2 ∣ M * Y^2 → Y = 0

/-- A monic square divisor whose low degree differences are obstructed. -/
def LargeSquare (k : ℕ) (M W : K[X]) : Prop :=
  ∃ R : K[X], R.Monic ∧ R^2 ∣ W ∧ Obstructs k M R

omit [Fintype K] in
/-- Every square divisor of `W` also divides the derivative of `M * W`. -/
theorem square_dvd_derivative {M R W : K[X]} (hw : R^2 ∣ W) :
    R^2 ∣ derivative (M * W) := by
  obtain ⟨S, rfl⟩ := hw
  have hz : derivative (R^2) = 0 := by
    rw [sq, derivative_mul, mul_comm R, CharTwo.add_self_eq_zero]
  rw [mul_left_comm M (R^2), derivative_mul, hz, zero_mul, zero_add]
  exact dvd_mul_right _ _

/-- Division by the monic polynomial `X^k` retains the high coefficients. -/
private def highBlock {m k : ℕ} (hkm : k ≤ m) (a : degreeLT K m) :
    degreeLT K (m-k) :=
  (Part51Mobius.boxDivEquiv (monic_X_pow k) (m-k)
    ⟨a.val, by rw [natDegree_X_pow, Nat.add_sub_of_le hkm]; exact a.property⟩).2

/-- For a fixed obstructing divisor, the quotient by `X^k` is injective
on the solution set, including the endpoints `k = 0` and `k = m`. -/
theorem square_divisor_card {m k : ℕ} (hkm : k ≤ m) (M P R : K[X])
    (hR : Obstructs k M R) :
    ((univ : Finset (degreeLT K m)).filter
      (fun a => R^2 ∣ P + M * a.val^2)).card ≤ qK K^(m-k) := by
  rw [← card_degreeLTK, ← card_univ]
  refine card_le_card_of_injOn (highBlock hkm)
    (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
  intro a ha b hb hab
  have he := congrArg Subtype.val hab
  change a.val /ₘ (X^k) = b.val /ₘ (X^k) at he
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply hR
  · have hl : (a.val - b.val).degree < (X^k : K[X]).degree := by
      apply (divByMonic_eq_zero_iff (monic_X_pow k)).mp
      rw [CharTwo.sub_eq_add, add_divByMonic, he, CharTwo.add_self_eq_zero]
    rwa [degree_X_pow] at hl
  · have hd := dvd_add (mem_filter.mp ha).2 (mem_filter.mp hb).2
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, zero_add] at hd
    rw [CharTwo.sub_eq_add, CharTwo.add_sq, mul_add]
    exact hd

/-- Count a square fiber by monic divisors of its common nonzero derivative.
The derivative need not be monic. -/
theorem square_fiber_card {m k : ℕ} (hkm : k ≤ m) (M P J : K[X]) (hJ : J ≠ 0)
    (hd : ∀ a : degreeLT K m, derivative (M * (P + M * a.val^2)) = J) :
    ((univ : Finset (degreeLT K m)).filter
      (fun a => LargeSquare k M (P + M * a.val^2))).card ≤
      (monicDivisorsK J).card * qK K^(m-k) := by
  let S (R : K[X]) := if Obstructs k M R then
    (univ : Finset (degreeLT K m)).filter (fun a => R^2 ∣ P + M * a.val^2) else ∅
  have hcover : ((univ : Finset (degreeLT K m)).filter
      (fun a => LargeSquare k M (P + M * a.val^2))) ⊆ (monicDivisorsK J).biUnion S := by
    intro a ha
    obtain ⟨R, hmon, hw, ho⟩ := (mem_filter.mp ha).2
    have hdiv : R^2 ∣ J := by rw [← hd a]; exact square_dvd_derivative hw
    refine mem_biUnion.mpr ⟨R, (mem_monicDivisorsK hJ).mpr
      ⟨hmon, (dvd_pow_self R (by decide : 2 ≠ 0)).trans hdiv⟩, ?_⟩
    simp only [S, ite_eq_left ho, mem_filter, mem_univ, true_and]
    exact hw
  apply ((card_le_card hcover).trans card_biUnion_le).trans
  calc
    _ ≤ ∑ _R ∈ monicDivisorsK J, qK K^(m-k) := by
      apply sum_le_sum
      intro R _
      unfold S
      split
      · exact square_divisor_card hkm M P R (by assumption)
      · simp
    _ = _ := by rw [sum_const, smul_eq_mul]

end
end SuperPolyChar2.Part61
