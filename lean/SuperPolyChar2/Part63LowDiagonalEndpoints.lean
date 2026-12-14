import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.CharP.Two

/-! The zero-remainder endpoints in S68 P4. No positivity or nonvanishing
condition is imposed on the cofactor of the zero polynomial. -/

namespace SuperPolyChar2.Part63

open Polynomial

variable {K : Type*} [Field K]

theorem lowDiagonal_residue_at_one (h : K[X]) : h %ₘ (1 : K[X]) = 0 := by
  simp

theorem lowDiagonal_left_one_exact {M h : K[X]} (hm : M.Monic)
    (hd : h.degree < M.degree) :
    h %ₘ M = h ∧ (h - (h %ₘ M)) /ₘ M = 0 := by
  rw [(modByMonic_eq_self_iff hm).mpr hd]
  simp

theorem lowDiagonal_left_one_exact_charTwo [CharP K 2] {M h : K[X]} (hm : M.Monic)
    (hd : h.degree < M.degree) :
    (1 : K[X]) * (h %ₘ M) + h = 0 ∧
      (((1 : K[X]) * (h %ₘ M) + h) /ₘ M) = 0 := by
  rw [(modByMonic_eq_self_iff hm).mpr hd, one_mul]
  have hh : h + h = 0 := CharTwo.add_self_eq_zero _
  simp [hh]

end SuperPolyChar2.Part63