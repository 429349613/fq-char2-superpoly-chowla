import SuperPolyChar2.Part39oBilinearTransfer
import Mathlib.Analysis.Complex.Basic

/-! # Complex coefficients for a real bilinear kernel -/

namespace SuperPolyChar2.Part39s

open Finset SuperPolyChar2.Part39a

noncomputable def complexAvg {X : Type*} [Fintype X] (f : X → ℂ) : ℂ :=
  (∑ x, f x) / ((Fintype.card X : ℝ) : ℂ)

private theorem re_avg {X : Type*} [Fintype X] (f : X → ℂ) :
    (complexAvg f).re = wAvg (fun x => (f x).re) := by
  simp only [complexAvg, wAvg, Complex.div_ofReal_re, Complex.re_sum]

private theorem im_avg {X : Type*} [Fintype X] (f : X → ℂ) :
    (complexAvg f).im = wAvg (fun x => (f x).im) := by
  simp only [complexAvg, wAvg, Complex.div_ofReal_im, Complex.im_sum]

/-- A uniform real-coefficient estimate for a real kernel controls its
complex-coefficient bilinear average with at most four times the same bound. -/
theorem complex_bilinear_le_four {X Y : Type*} [Fintype X] [Fintype Y]
    (K : X → Y → ℝ) {E : ℝ}
    (bound : ∀ f : X → ℝ, (∀ x, |f x| ≤ 1) → ∀ g : Y → ℝ, (∀ y, |g y| ≤ 1) →
      |wAvg (fun x => f x * wAvg (fun y => g y * K x y))| ≤ E)
    (α : X → ℂ) (β : Y → ℂ) (hα : ∀ x, ‖α x‖ ≤ 1) (hβ : ∀ y, ‖β y‖ ≤ 1) :
    ‖complexAvg (fun x => α x * complexAvg (fun y => β y * (K x y : ℂ)))‖ ≤ 4 * E := by
  let S := complexAvg (fun x => α x * complexAvg (fun y => β y * (K x y : ℂ)))
  let R (f : X → ℝ) (g : Y → ℝ) := wAvg (fun x => f x * wAvg (fun y => g y * K x y))
  let ar := fun x => (α x).re
  let ai := fun x => (α x).im
  let br := fun y => (β y).re
  let bi := fun y => (β y).im
  have hre : S.re = R ar br - R ai bi := by
    simp only [S, R, ar, ai, br, bi, re_avg, Complex.mul_re, im_avg, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add, wAvg,
      Finset.sum_sub_distrib, sub_div]
  have him : S.im = R ar bi + R ai br := by
    simp only [S, R, ar, ai, br, bi, im_avg, Complex.mul_im, re_avg, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add, wAvg,
      Finset.sum_add_distrib, add_div]
  have har (x : X) : |ar x| ≤ 1 := (Complex.abs_re_le_norm _).trans (hα x)
  have hai (x : X) : |ai x| ≤ 1 := (Complex.abs_im_le_norm _).trans (hα x)
  have hbr (y : Y) : |br y| ≤ 1 := (Complex.abs_re_le_norm _).trans (hβ y)
  have hbi (y : Y) : |bi y| ≤ 1 := (Complex.abs_im_le_norm _).trans (hβ y)
  change ‖S‖ ≤ 4 * E
  calc ‖S‖ ≤ |S.re| + |S.im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (|R ar br| + |R ai bi|) + (|R ar bi| + |R ai br|) := by
      rw [hre, him]
      exact add_le_add (abs_sub ..) (abs_add_le ..)
    _ ≤ 4 * E := by
      linarith only [(bound ar har br hbr : |R ar br| ≤ E), (bound ai hai bi hbi : |R ai bi| ≤ E),
        (bound ar har bi hbi : |R ar bi| ≤ E), (bound ai hai br hbr : |R ai br| ≤ E)]

/-- The nested average is the double sum divided by the number of pairs. -/
theorem complex_bilinear_eq_sum {X Y : Type*} [Fintype X] [Fintype Y]
    (K : X → Y → ℝ) (α : X → ℂ) (β : Y → ℂ) :
    complexAvg (fun x => α x * complexAvg (fun y => β y * (K x y : ℂ))) =
      (∑ x, ∑ y, α x * β y * (K x y : ℂ)) /
        ((Fintype.card X : ℂ) * (Fintype.card Y : ℂ)) := by
  simp only [complexAvg, Complex.ofReal_natCast, ← mul_div_assoc, Finset.mul_sum,
    ← Finset.sum_div, ← mul_assoc, div_div, mul_comm (Fintype.card Y : ℂ)]

end SuperPolyChar2.Part39s
