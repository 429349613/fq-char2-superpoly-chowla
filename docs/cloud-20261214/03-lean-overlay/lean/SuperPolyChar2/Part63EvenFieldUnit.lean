import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Exact local unit gate; a unit modulo the two-root shift is not in general
the class of 1. The lemma is stated for arbitrary distinct roots. -/
namespace SuperPolyChar2.Part63
open Polynomial
variable {K : Type*} [Field K]

theorem exists_linear_eval_pair {a b : K} (hab : a ≠ b) (u v : K) :
    ∃ p : K[X], p.eval a = u ∧ p.eval b = v := by
  let d := (v-u)/(b-a)
  refine ⟨C u + C d * (X-C a), ?_, ?_⟩
  · simp
  · have h : d*(b-a) = v-u := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm)
    simp only [eval_add, eval_C, eval_mul, eval_sub, eval_X]
    rw [h]; ring

theorem two_root_unit_iff {a b : K} (hab : a ≠ b) (f : K[X]) :
    IsCoprime ((X-C a)*(X-C b)) f ↔ f.eval a ≠ 0 ∧ f.eval b ≠ 0 := by
  constructor
  · rintro ⟨g,u,hu⟩
    have ha := congrArg (Polynomial.eval a) hu
    have hb := congrArg (Polynomial.eval b) hu
    simp at ha hb
    exact ⟨fun h => by simp [h] at ha, fun h => by simp [h] at hb⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨u,hua,hub⟩ := exists_linear_eval_pair hab (f.eval a)⁻¹ (f.eval b)⁻¹
    have hcp : IsCoprime (X-C a : K[X]) (X-C b) :=
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
    have h₁ : X-C a ∣ u*f-1 := dvd_iff_isRoot.mpr (by simp [IsRoot, hua, ha])
    have h₂ : X-C b ∣ u*f-1 := dvd_iff_isRoot.mpr (by simp [IsRoot, hub, hb])
    obtain ⟨g,hg⟩ := hcp.mul_dvd h₁ h₂
    refine ⟨-g,u,?_⟩
    linear_combination hg

/-- Exact representative used on the reciprocal-energy corner. If eInv
inverts E modulo H and dInv inverts D modulo E, the E-channel term does
not require an additional inverse of H. -/
theorem two_channel_crt {A : Type*} [CommRing A]
    (H E D a eInv dInv : A)
    (hE : H ∣ E*eInv-1) (hD : E ∣ D*dInv-1) :
    H ∣ (E*eInv*a+H*dInv)-a ∧ E ∣ D*(E*eInv*a+H*dInv)-H := by
  obtain ⟨y,hy⟩ := hE
  obtain ⟨z,hz⟩ := hD
  constructor
  · use y*a+dInv
    linear_combination a*hy
  · use D*eInv*a+H*z
    linear_combination H*hz

/-- Inverting the outer divisor changes the RHS to H times its inverse
without adding any congruence restrictions. -/
theorem dvd_mul_sub_iff_dvd_sub_inv {A : Type*} [CommRing A]
    {E D v H x : A} (hD : E ∣ D*v-1) :
    E ∣ x*D-H ↔ E ∣ x-H*v := by
  obtain ⟨z,hz⟩ := hD
  constructor
  · rintro ⟨y,hy⟩
    use y*v-x*z
    linear_combination v*hy-x*hz
  · rintro ⟨y,hy⟩
    use y*D+H*z
    linear_combination D*hy+H*hz

/-- The evaluation pair gives every residue of degree at most one exactly
once. This is independent of characteristic. -/
noncomputable def linearClassesEquiv :
    {p : K[X] // p.natDegree ≤ 1} ≃ K × K where
  toFun p := (p.val.eval 0,p.val.eval 1)
  invFun t := ⟨C (t.2-t.1)*X+C t.1, by
    apply natDegree_add_le_of_degree_le
    · simpa [natDegree_X] using (natDegree_mul_le : (C (t.2-t.1)*(X : K[X])).natDegree ≤ (C (t.2-t.1)).natDegree + (X : K[X]).natDegree)
    · simp⟩
  left_inv := by
    intro p
    obtain ⟨a,b,hp⟩ := exists_eq_X_add_C_of_natDegree_le_one p.property
    apply Subtype.ext
    change C (p.val.eval 1 - p.val.eval 0)*X + C (p.val.eval 0) = p.val
    rw [hp]
    simp
  right_inv := by
    rintro ⟨u,v⟩
    ext <;> simp

theorem unit_class_pair_count [Fintype K] [DecidableEq K] :
    Fintype.card (Kˣ × Kˣ) = (Fintype.card K - 1)^2 := by
  rw [Fintype.card_prod, Fintype.card_units, pow_two]

section CharTwo
variable [CharP K 2]

theorem fixed_shift_unit_iff (f : K[X]) :
    IsCoprime (X^2+X) f ↔ f.eval 0 ≠ 0 ∧ f.eval 1 ≠ 0 := by
  have h : (X-C (0 : K))*(X-C (1 : K)) = (X : K[X])^2+X := by
    rw [C_0, sub_zero, C_1, CharTwo.sub_eq_add]
    ring
  rw [← h, two_root_unit_iff zero_ne_one]

theorem fixed_shift_unit_invariant (f : K[X]) :
    IsCoprime (X^2+X) (f+(X^2+X)) ↔ IsCoprime (X^2+X) f := by
  rw [fixed_shift_unit_iff, fixed_shift_unit_iff]
  have hz : (1 : K)+1 = 0 := CharTwo.add_self_eq_zero _
  simp [hz]

end CharTwo
end SuperPolyChar2.Part63
