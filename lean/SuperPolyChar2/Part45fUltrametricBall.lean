import SuperPolyChar2.Part44iCenteredWitnesses
import SuperPolyChar2.Part32d1aAxisSubgroupsAndCrossColl

/-! # The prime-frequency matrix on monic polynomials -/

namespace SuperPolyChar2.Part45f

open Finset Polynomial Char2Chowla.Part27a1
open Part32d Part39a Part44b Part44i
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (d : ℕ) : Fintype (degreeLT K d) := fintypeDegreeLTK K d
noncomputable local instance (d : ℕ) : Fintype (MonicDegK K d) := fintypeMonicDegK K d

private theorem real_monic_frequency_bound {d t : ℕ} (hd : 0 < d) (hdt : d ≤ 2 * t)
    (a : ↥(fractions (F := K) t) → ℝ) :
    ∑ U : MonicDegK K d, (∑ z, a z * primeSign z.1.1 z.1.2 U.1)^2 ≤
      (qK K : ℝ)^(2*t) * ∑ z, (a z)^2 := by
  let b (z : ↥(fractions (F := K) t)) := a z * primeSign z.1.1 z.1.2 (X^d)
  have H := prime_large_sieve (fractions (F := K) t) hd
    (fun _ hz => (mem_fractions hz).1) (fun _ hz => (mem_fractions hz).2.1)
    (fun _ hz => (mem_fractions hz).2.2.1) (fun _ hz => (mem_fractions hz).2.2.2.1)
    (fun _ hz => (mem_fractions hz).2.2.2.2) b
  have hb (z : ↥(fractions (F := K) t)) : (b z)^2 = (a z)^2 := by
    simp only [b, mul_pow, primeSign_sq, mul_one]
  simp_rw [hb] at H
  unfold wAvg at H
  rw [card_degreeLTK, Nat.cast_pow] at H
  have hq : (0:ℝ) < qK K := by exact_mod_cast Fintype.card_pos
  have hu := (div_le_iff₀ (pow_pos hq d)).mp H
  have htranslate : (∑ x : degreeLT K d, (∑ z, b z * primeSign z.1.1 z.1.2 x.1)^2) =
      ∑ U : MonicDegK K d, (∑ z, a z * primeSign z.1.1 z.1.2 U.1)^2 := by
    refine Fintype.sum_equiv (monicOfDegLT d) _ _ (fun x => ?_)
    change _ = (∑ z, a z * primeSign z.1.1 z.1.2 (X^d + x.1))^2
    simp only [primeSign_add, b, mul_assoc]
  rw [htranslate] at hu
  convert hu using 1
  rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hdt]

/-- The squared operator bound for the raw character matrix on the monic
degree layer. Each column is a nonzero reduced frequency at a degree-t
prime, and the coefficients can be complex. -/
theorem monic_frequency_l2 {d t : ℕ} (hd : 0 < d) (hdt : d ≤ 2 * t)
    (a : ↥(fractions (F := K) t) → ℂ) :
    ∑ U : MonicDegK K d, ‖∑ z, a z * (primeSign z.1.1 z.1.2 U.1 : ℂ)‖^2 ≤
      (qK K : ℝ)^(2*t) * ∑ z, ‖a z‖^2 := by
  have hr := real_monic_frequency_bound hd hdt (fun z => (a z).re)
  have hi := real_monic_frequency_bound hd hdt (fun z => (a z).im)
  have decomp (x : ℂ) : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  simp only [decomp, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add,
    Finset.sum_add_distrib, mul_add]
  exact add_le_add hr hi

end SuperPolyChar2.Part45f
