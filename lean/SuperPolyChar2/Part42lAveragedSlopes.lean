import SuperPolyChar2.Part40cSharpComplexCS

/-! # Bilinear transfer from averaged correlations on pairs of slopes -/
namespace SuperPolyChar2.Part42l

open Finset SuperPolyChar2.Part39a SuperPolyChar2.Part39s
open scoped Classical

/-- The two slope indices in the Gram bound are averaged. This permits
exceptional pairs that need not be the product of two exceptional sets. -/
theorem bilinear_le_mean_gram {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (K : X → Y → ℝ) (α : X → ℂ) (β : Y → ℂ)
    (hα : ∀ x, ‖α x‖ ≤ 1) (hβ : ∀ i, ‖β i‖ ≤ 1) :
    ‖complexAvg (fun x => α x * complexAvg (fun i => β i*(K x i : ℂ)))‖^2 ≤
      wAvg (fun i => wAvg (fun j => |wAvg (fun x => K x i*K x j)|)) := by
  classical
  let G := fun x => ∑ i, β i*(K x i:ℂ)
  let D := fun i j => (β i * (starRingEnd ℂ) (β j)).re
  have hU : (0:ℝ)<Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hV : (0:ℝ)<Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hd i j : |D i j| ≤ 1 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_mul (hβ i) (hβ j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hex (x) : ‖G x‖^2 = ∑ i,∑ j,D i j*(K x i*K x j) := by
    rw [show ‖G x‖^2 = (G x*(starRingEnd ℂ) (G x)).re by
      rw [Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]]
    simp only [G,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp [D,Complex.mul_re,Complex.mul_im]
    ring
  have hr : ∑ x, ‖G x‖^2 ≤ ∑ i,∑ j,|∑ x,K x i*K x j| := by
    simp_rw [hex]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    rw [←Finset.mul_sum]
    exact (le_abs_self _).trans ((abs_mul ..).le.trans
      ((mul_le_mul_of_nonneg_right (hd i j) (abs_nonneg _)).trans_eq (one_mul _)))
  have htri : ‖∑ x,α x*G x‖ ≤ ∑ x,‖G x‖ := (norm_sum_le ..).trans
    (Finset.sum_le_sum fun x _ => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hα x))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset X) (fun _ => (1:ℝ)) (fun x => ‖G x‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hcs
  have hb := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_left hr hU.le))
  have hnorm : ‖complexAvg (fun x => α x * complexAvg (fun i => β i*(K x i:ℂ)))‖ =
      ‖∑ x,α x*G x‖ / ((Fintype.card X:ℝ)*Fintype.card Y) := by
    rw [complex_bilinear_eq_sum,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
    simp only [G,Finset.mul_sum,mul_assoc]
  rw [hnorm,div_pow,div_le_iff₀ (sq_pos_of_pos (mul_pos hU hV))]
  apply hb.trans_eq
  simp only [wAvg,abs_div,abs_of_pos hU,←Finset.sum_div]
  field_simp

private theorem mean_square_dom {Z : Type*} [Fintype Z] [Nonempty Z] (f : Z → ℝ) :
      (wAvg f)^2 ≤ wAvg (fun z => f z^2) := by
    have hz : (0:ℝ)<Fintype.card Z := by exact_mod_cast Fintype.card_pos
    rw [wAvg,div_pow,wAvg,div_le_div_iff₀ (sq_pos_of_pos hz) hz]
    have hs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset Z) (fun _ => (1:ℝ)) f
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hs
    exact (mul_le_mul_of_nonneg_right hs hz.le).trans_eq (by ring)

set_option maxHeartbeats 800000 in
/-- Weighted local means and the mean-square discrepancy of a witness
give an off-diagonal bound averaged over slope pairs. -/
theorem averaged_witness {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (K W : X → Y → ℝ) (hK : ∀ x y, |K x y| ≤ 1) {u : ℝ} (hu : 0<u) :
    wAvg (fun y => |wAvg (fun x => K x y)|) ≤
      (wAvg (fun y => |wAvg (fun x => W x y*K x y)|) +
       Real.sqrt (wAvg (fun y => wAvg (fun x => (W x y-u)^2)))) / u := by
  classical
  have hx : (0:ℝ)<Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hy : (0:ℝ)<Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have he (y) : u*|wAvg (fun x => K x y)| ≤
      |wAvg (fun x => W x y*K x y)| + wAvg (fun x => |W x y-u|) := by
    have hi : u*wAvg (fun x => K x y) =
        wAvg (fun x => W x y*K x y) - wAvg (fun x => (W x y-u)*K x y) := by
      simp only [wAvg,←sub_div,←Finset.sum_sub_distrib,←mul_div_assoc,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [show u*|wAvg (fun x => K x y)| = |u*wAvg (fun x => K x y)| by rw [abs_mul,abs_of_pos hu],hi]
    apply (abs_sub ..).trans
    apply add_le_add_right
    simp only [wAvg,abs_div,abs_of_pos hx]
    apply div_le_div_of_nonneg_right _ hx.le
    apply (Finset.abs_sum_le_sum_abs ..).trans
    exact Finset.sum_le_sum (fun x _ => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hK x y))
  have hL : wAvg (fun y => wAvg (fun x => |W x y-u|)) ≤
      Real.sqrt (wAvg (fun y => wAvg (fun x => (W x y-u)^2))) := by
    apply Real.le_sqrt_of_sq_le
    refine (mean_square_dom (fun y : Y => wAvg (fun x : X => |W x y-u|))).trans ?_
    unfold wAvg
    apply div_le_div_of_nonneg_right _ hy.le
    exact Finset.sum_le_sum (fun y _ => by simpa [wAvg] using mean_square_dom (fun x => |W x y-u|))
  rw [le_div_iff₀ hu,mul_comm]
  refine le_trans ?_ (add_le_add_right hL _)
  unfold wAvg
  rw [←mul_div_assoc,Finset.mul_sum,←add_div]
  exact div_le_div_of_nonneg_right ((Finset.sum_le_sum (fun y _ => he y)).trans_eq
    (Finset.sum_add_distrib ..)) hy.le

end SuperPolyChar2.Part42l
