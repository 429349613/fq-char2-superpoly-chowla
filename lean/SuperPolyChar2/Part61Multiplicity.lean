import SuperPolyChar2.Part61Sieve
import SuperPolyChar2.Part59Exceptions

/-!
# Repeated factors outside the square sieve

A prime occurring exactly once in the multiplier cannot increase the
largest square exponent contributed by a low degree difference.
-/

namespace SuperPolyChar2.Part61

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open scoped Classical

variable {K : Type*} [Field K]

/-- The simple prime factors of the multiplier can be discarded when
testing a monic square divisor of the product with a square. -/
theorem square_dvd_sqfull_mul {M R Y : K[X]} (hm : M.Monic) (hr : R.Monic)
    (hy : Y ≠ 0) (hd : R^2 ∣ M * Y^2) :
    R^2 ∣ sqfullPartK M * Y^2 := by
  have hs := (sqfullPartK_monic M).ne_zero
  have hy2 := pow_ne_zero 2 hy
  apply Part34.dvd_of_forall_multK_le (hr.pow 2) (mul_ne_zero hs hy2)
  intro P hp hprime
  have hdiv : P ^ multK (R^2) P ∣ R^2 :=
    (pow_dvd_iff_multK_le hp hprime (hr.pow 2).ne_zero _).mpr le_rfl
  have hle := (pow_dvd_iff_multK_le hp hprime (mul_ne_zero hm.ne_zero hy2) _).mp
    (hdiv.trans hd)
  rw [Part34.multK_pow hr.ne_zero, Part34.multK_mul hm.ne_zero hy2,
    Part34.multK_pow hy] at hle
  rw [Part34.multK_pow hr.ne_zero, Part34.multK_mul hs hy2, Part34.multK_pow hy]
  by_cases htwo : 2 ≤ multK M P
  · have hmem : P ∈ irredSuppK M := (mem_irredSuppK_iff hm.ne_zero).mpr
      ⟨hp, hprime.irreducible, (dvd_iff_multK_pos hp hprime hm.ne_zero).mpr (by omega)⟩
    have hpart : P ^ multK M P ∣ sqfullPartK M :=
      dvd_prod_of_mem (fun Q => Q ^ multK M Q) (mem_filter.mpr ⟨hmem, htwo⟩)
    have := (pow_dvd_iff_multK_le hp hprime hs _).mp hpart
    omega
  · omega

/-- Zero contains a monic square of sufficiently high degree to obstruct
all low degree differences. -/
theorem largeSquare_zero {M : K[X]} (hm : M.Monic) (k : ℕ) :
    LargeSquare k M 0 := by
  let n := M.natDegree + 2*k + 1
  refine ⟨X^n, monic_X_pow n, dvd_zero _, ?_⟩
  intro Y hdeg hd
  by_contra hy
  have hlt := (natDegree_lt_iff_degree_lt hy).mpr hdeg
  have hle := natDegree_le_of_dvd hd (mul_ne_zero hm.ne_zero (pow_ne_zero 2 hy))
  rw [natDegree_pow, natDegree_X_pow, natDegree_mul hm.ne_zero (pow_ne_zero 2 hy),
    natDegree_pow] at hle
  unfold n at hle
  omega

/-- A polynomial surviving the square sieve is nonzero and has bounded
total degree in repeated prime factors. It need not be monic. -/
theorem good_rho {M W : K[X]} {k : ℕ} (hm : M.Monic) (hk : 0 < k)
    (hg : ¬LargeSquare k M W) :
    W ≠ 0 ∧ 2 * Part59.rho (normalize W) ≤ 6 * (k-1) + 3 * Part59.rho M := by
  have hw : W ≠ 0 := by
    intro h
    exact hg (h.symm ▸ largeSquare_zero hm k)
  refine ⟨hw, ?_⟩
  obtain ⟨R, S, hr, _, heq, hρ⟩ := Part59.rho_square_witness (monic_normalize hw)
  have hd : R^2 ∣ W := dvd_normalize_iff.mp ⟨S, heq⟩
  have hno : ¬Obstructs k M R := fun h => hg ⟨R, hr, hd, h⟩
  unfold Obstructs at hno
  push Not at hno
  obtain ⟨Y, hdeg, hdiv, hy⟩ := hno
  have hyk := (natDegree_lt_iff_degree_lt hy).mpr hdeg
  have hs := (sqfullPartK_monic M).ne_zero
  have hle := natDegree_le_of_dvd (square_dvd_sqfull_mul hm hr hy hdiv)
    (mul_ne_zero hs (pow_ne_zero 2 hy))
  rw [natDegree_pow, natDegree_mul hs (pow_ne_zero 2 hy), natDegree_pow] at hle
  change 2 * R.natDegree ≤ Part59.rho M + 2 * Y.natDegree at hle
  have hpred := Nat.sub_add_cancel hk
  omega

end SuperPolyChar2.Part61
