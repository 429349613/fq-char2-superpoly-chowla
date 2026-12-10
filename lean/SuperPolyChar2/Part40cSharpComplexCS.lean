import SuperPolyChar2.Part39sComplexWeights
import SuperPolyChar2.Part37kGcdRankinTail

/-! # Complex bilinear Cauchy–Schwarz with the exact normalized diagonal -/

namespace SuperPolyChar2.Part40c

open Finset SuperPolyChar2.Part39a SuperPolyChar2.Part39s
open scoped Classical

private theorem complex_gram_row {Y : Type*} [Fintype Y] (β : Y → ℂ) (v : Y → ℝ) :
    ‖∑ i, β i*(v i:ℂ)‖^2 =
      ∑ i, ∑ j, (β i * (starRingEnd ℂ) (β j)).re * (v i*v j) := by
  let z := ∑ i, β i*(v i:ℂ)
  have h : ‖z‖^2 = (z*(starRingEnd ℂ) z).re := by
    rw [Complex.mul_conj, Complex.ofReal_re,Complex.sq_norm]
  rw [h]
  simp only [z,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- The contribution of the diagonal to the squared complex average is
exactly 1/card Y in the universal estimate. -/
theorem complex_bilinear_sq_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (K : X → Y → ℝ) (hK : ∀ x i, |K x i| ≤ 1) (α : X → ℂ) (β : Y → ℂ)
    (hα : ∀ x, ‖α x‖ ≤ 1) (hβ : ∀ i, ‖β i‖ ≤ 1)
    (bad : Y → Prop) {E : ℝ} (hE : 0 ≤ E)
    (hoff : ∀ i j, i ≠ j → ¬ bad i → ¬ bad j → |wAvg (fun x => K x i*K x j)| ≤ E) :
    ‖complexAvg (fun x => α x * complexAvg (fun i => β i * (K x i : ℂ)))‖^2 ≤
      E + 1/(Fintype.card Y : ℝ) + 2*((univ.filter bad).card:ℝ)/(Fintype.card Y:ℝ) := by
  classical
  let U : ℝ := Fintype.card X
  let V : ℝ := Fintype.card Y
  let B : ℝ := (univ.filter bad).card
  let I (i : Y) : ℝ := if bad i then 1 else 0
  let D (i j : Y) := (β i * (starRingEnd ℂ) (β j)).re
  let G (x : X) := ∑ i, β i*(K x i:ℂ)
  have hU : 0 < U := by dsimp [U]; exact_mod_cast Fintype.card_pos
  have hV : 0 < V := by dsimp [V]; exact_mod_cast Fintype.card_pos
  have hd (i j : Y) : |D i j| ≤ 1 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_mul (hβ i) (hβ j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hbd (i j : Y) : |wAvg (fun x => K x i*K x j)| ≤ 1 := by
    rw [wAvg,abs_div,abs_of_pos hU,div_le_iff₀ hU,one_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc _ ≤ ∑ _x : X, (1:ℝ) := Finset.sum_le_sum fun x _ => by
          rw [abs_mul]
          simpa only [one_mul] using mul_le_mul (hK x i) (hK x j) (abs_nonneg _) zero_le_one
         _ = _ := by simp [U]
  have hc (i j : Y) : D i j*(∑ x, K x i*K x j) ≤
      U*(E+(if i=j then (1:ℝ) else 0)+I i+I j) := by
    have hs : |wAvg (fun x => K x i*K x j)| ≤ E+(if i=j then (1:ℝ) else 0)+I i+I j := by
      by_cases heq : i=j
      · subst j; by_cases hi : bad i <;> simp [I,hi] <;> linarith only [hbd i i,hE]
      · by_cases hi : bad i <;> by_cases hj : bad j <;> simp [heq,I,hi,hj] <;>
          first | exact hoff i j heq hi hj | linarith only [hbd i j,hE]
    rw [wAvg,abs_div,abs_of_pos hU,div_le_iff₀ hU] at hs
    calc _ ≤ |D i j * (∑ x, K x i*K x j)| := le_abs_self _
         _ ≤ |∑ x, K x i*K x j| := by
           rw [abs_mul]; simpa only [one_mul] using mul_le_mul_of_nonneg_right (hd i j) (abs_nonneg _)
         _ ≤ _ := hs.trans_eq (mul_comm ..)
  have hex : ∑ x, ‖G x‖^2 = ∑ i, ∑ j, D i j*(∑ x, K x i*K x j) := by
    calc _ = ∑ x, ∑ i, ∑ j, D i j*(K x i*K x j) := Finset.sum_congr rfl (fun x _ => complex_gram_row β (K x))
         _ = _ := by
           rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
           rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  have hcount : ∑ i, I i = B := by simp [I,B]
  have hg : ∑ x, ‖G x‖^2 ≤ U*(V^2*E+V+2*V*B) := by
    rw [hex]
    apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hc i j))).trans_eq
    simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,hcount]
    simp [V,B]
    ring_nf
    simp
  have hs : ‖∑ x, α x*G x‖ ≤ ∑ x, ‖G x‖ := (norm_sum_le ..).trans
    (Finset.sum_le_sum (fun x _ => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hα x)))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset X) (fun _ => (1:ℝ)) (fun x => ‖G x‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hcs
  have hnum := (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_left hg hU.le))
  have hnorm : ‖complexAvg (fun x => α x * complexAvg (fun i => β i * (K x i:ℂ)))‖ =
      ‖∑ x, α x*G x‖/(U*V) := by
    rw [complex_bilinear_eq_sum,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
    dsimp only [G,U,V]
    simp only [Finset.mul_sum,mul_assoc]
  rw [hnorm,div_pow,div_le_iff₀ (sq_pos_of_pos (mul_pos hU hV))]
  apply hnum.trans_eq
  change U*(U*(V^2*E+V+2*V*B)) = (E+1/V+2*B/V)*(U*V)^2
  field_simp

end SuperPolyChar2.Part40c
