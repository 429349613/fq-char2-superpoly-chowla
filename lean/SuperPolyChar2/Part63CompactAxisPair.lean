import SuperPolyChar2.Part63AxisFibers
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# Covariance for arbitrary choices of the two compact rows

One first changes variables using truly matched projections. The stored
rows need not use the same representatives or the same matching: their
energies agree by translation on the full degree box. No random
independence assumption is made on the arithmetic summands.
-/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Part32a
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

variable {K : Type*} [Field K] [Fintype K] {r a m k : ℕ}
  {p t Δ : K[X]}

private theorem axis_pair_energy_full {I : Type*} [Fintype I]
    (R : I × degreeLT K m ≃ MonicDegK K k)
    (hR : ∀ i z, (R (i,z)).val = (R (i,0)).val + Δ*z.val) (f : K[X] → ℂ) :
    (∑ U : MonicDegK K k, ‖∑ z : degreeLT K m, f (U.val+Δ*z.val)‖^2) =
      (qK K:ℝ)^m * ∑ i : I, ‖∑ z : degreeLT K m, f (R (i,z)).val‖^2 := by
  have ht (i : I) (y : degreeLT K m) :
      (∑ z : degreeLT K m, f ((R (i,y)).val + Δ*z.val)) =
        ∑ z : degreeLT K m, f (R (i,z)).val := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft y) (fun z => f (R (i,z)).val))
    refine sum_congr rfl fun z _ => ?_
    change f ((R (i,y)).val + Δ*z.val) = f (R (i,y+z)).val
    rw [hR i y, hR i (y+z)]
    change f _ = f ((R (i,0)).val + Δ*(y.val+z.val))
    rw [mul_add, add_assoc]
  rw [← R.sum_comp (fun U => ‖∑ z : degreeLT K m, f (U.val+Δ*z.val)‖^2),
    Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro i _
  simp_rw [ht i]
  rw [sum_const, card_univ, card_degreeLTK, nsmul_eq_mul, Nat.cast_pow]

/-- Energies are independent of the chosen representatives and of the
parametrization of the labels. This is not true for a given single label. -/
theorem compact_axis_row_energy_eq {I J : Type*} [Fintype I] [Fintype J]
    (R : I × degreeLT K m ≃ MonicDegK K k)
    (S : J × degreeLT K m ≃ MonicDegK K k)
    (hR : ∀ i z, (R (i,z)).val = (R (i,0)).val + Δ*z.val)
    (hS : ∀ i z, (S (i,z)).val = (S (i,0)).val + Δ*z.val)
    (f : K[X] → ℂ) :
    (∑ i : I, ‖∑ z : degreeLT K m, f (R (i,z)).val‖^2) =
      ∑ i : J, ‖∑ z : degreeLT K m, f (S (i,z)).val‖^2 := by
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos (α := K))
  exact mul_left_cancel₀ (pow_pos hq m).ne'
    ((axis_pair_energy_full R hR f).symm.trans (axis_pair_energy_full S hS f))

private theorem axis_pair_energy_normalize {I : Type*} [Fintype I]
    (R : I × degreeLT K m ≃ MonicDegK K k) (f : K[X] → ℂ) :
    (∑ i : I, ‖∑ z : degreeLT K m, f (R (i,z)).val‖^2) =
      (qK K:ℝ)^(2*m) * ∑ i : I,
        ‖(∑ z : degreeLT K m, f (R (i,z)).val) / (qK K:ℂ)^m‖^2 := by
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos (α := K))
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [norm_div, norm_pow, Complex.norm_natCast, div_pow, mul_comm 2 m, pow_mul,
    mul_div_cancel₀ _ (pow_pos (pow_pos hq m) _).ne']

private theorem axis_pair_scalar {U V : Type*} [Fintype U] [Fintype V] (a : U → ℂ) (b : V → ℂ) :
    2 * (∑ u, ∑ v, (a u * star (b v)).re) ≤ ‖∑ u, a u‖^2 + ‖∑ v, b v‖^2 := by
  have h (z w : ℂ) : 2*(z*star w).re ≤ ‖z‖^2+‖w‖^2 := by
    have hr := Complex.re_le_norm (z*star w)
    rw [norm_mul,norm_star] at hr
    nlinarith only [hr,sq_nonneg (‖z‖-‖w‖)]
  have he : (∑ u, ∑ v, (a u*star (b v)).re) =
      ((∑ u, a u)*star (∑ v, b v)).re := by
    rw [star_sum, sum_mul_sum, Complex.re_sum]
    simp_rw [Complex.re_sum]
  rw [he]
  exact h _ _

variable [CharP K 2]

/-- The two projections are first matched on the same original sample.
Only the *sums* of row energies are then replaced by those of R and S. -/
theorem compact_axis_pair_covariance
    (hp : IsMonicOfDegree p r) (ht : IsMonicOfDegree t r)
    (hsp : Squarefree p) (hst : Squarefree t) (hΔ : axisDet p t ≠ 0)
    (hr : 0 < r) (hm : r+2*m = a+1) (hk : r+a = 2*k+1)
    (f g : K[X] → ℂ)
    (R S : degreeLT K (r-1) × degreeLT K m ≃ MonicDegK K k)
    (hR : ∀ i z, (R (i,z)).val = (R (i,0)).val + axisDet p t*z.val)
    (hS : ∀ i z, (S (i,z)).val = (S (i,0)).val + axisDet p t*z.val) :
    2 * (∑ X : MonicDegK K a, (f (axisD p X.val) * star (g (axisD t X.val))).re) ≤
      (qK K:ℝ)^(2*m) *
        ((∑ i, ‖(∑ z, f (R (i,z)).val) / (qK K:ℂ)^m‖^2) +
         (∑ i, ‖(∑ z, g (S (i,z)).val) / (qK K:ℂ)^m‖^2)) := by
  obtain ⟨base,e,row,col,he⟩ := axisD_matched_projections hp ht hsp hst hΔ hr hm hk
  have hrw : ∀ i z, (row (i,z)).val = (row (i,0)).val + axisDet p t*z.val := by
    intro i z
    rw [(he i z 0).2.2.2.1, (he i 0 0).2.2.2.1]
    simp
  have hcl : ∀ i z, (col (i,z)).val = (col (i,0)).val + axisDet p t*z.val := by
    intro i z
    rw [(he i 0 z).2.2.2.2, (he i 0 0).2.2.2.2]
    simp
  rw [mul_add, ← axis_pair_energy_normalize R f, ← axis_pair_energy_normalize S g,
    compact_axis_row_energy_eq R row hR hrw f, compact_axis_row_energy_eq S col hS hcl g,
    ← e.sum_comp (fun X => (f (axisD p X.val) * star (g (axisD t X.val))).re),
    Fintype.sum_prod_type, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Fintype.sum_prod_type]
  simp_rw [fun u v => (he i u v).2.1, fun u v => (he i u v).2.2.1]
  exact axis_pair_scalar (fun z => f (row (i,z)).val) (fun z => g (col (i,z)).val)

end
end SuperPolyChar2.Part63
