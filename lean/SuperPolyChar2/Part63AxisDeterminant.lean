import SuperPolyChar2.Part32aAxisFrobeniusAndXC
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Tactic.Ring

namespace SuperPolyChar2.Part63
open Polynomial Char2Chowla.Part27a1 SuperPolyChar2.Part32a

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem axis_eq_of_axisD_eq {p t t' : K[X]} {r : ℕ}
    (hp : IsMonicOfDegree p r) (hi : Irreducible p)
    (ht : IsMonicOfDegree t r) (ht' : IsMonicOfDegree t' r)
    (h : axisD p t = axisD p t') : t = t' := by
  have hz : axisD p (t - t') = 0 := by
    rw [CharTwo.sub_eq_add, axisD_add, h, CharTwo.add_self_eq_zero]
  have hs : p * (t - t') = (axisE p (t - t')) ^ 2 := by
    have he := frobenius_split_exists_K (p*(t-t'))
    change p*(t-t') = (axisE p (t-t'))^2 + X*(axisD p (t-t'))^2 at he
    simpa [hz] using he
  have hpd : p ∣ axisE p (t-t') :=
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hi).dvd_of_dvd_pow ⟨_,hs.symm⟩
  obtain ⟨y, hy⟩ := hpd
  have he : t - t' = p * y^2 := by
    apply mul_left_cancel₀ hp.monic.ne_zero
    rw [hs,hy]
    ring
  apply sub_eq_zero.mp
  apply eq_zero_of_dvd_of_degree_lt ⟨y^2, he⟩
  have hr0 : r ≠ 0 := by
    intro r0
    subst r
    exact hi.ne_one (isMonicOfDegree_zero_iff.mp hp)
  rw [degree_eq_natDegree hp.monic.ne_zero,hp.natDegree_eq]
  by_cases he0 : t-t'=0
  · simp [he0]
  · rw [degree_eq_natDegree he0]
    exact_mod_cast ht.natDegree_sub_lt hr0 ht'

end SuperPolyChar2.Part63
