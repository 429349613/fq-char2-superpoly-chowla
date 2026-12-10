import SuperPolyChar2.Part39aWitnessVariance
import SuperPolyChar2.Part37bSquareTails

/-! # Passing a correlation estimate for distinct retained slopes to arbitrary bounded weights -/

namespace SuperPolyChar2.Part39o

open Finset SuperPolyChar2.Part39a
open scoped Classical

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

/-- Both short variables range over all slopes. The three exceptional terms are
the diagonal and the two occurrences of a discarded slope, respectively. -/
theorem bilinear_sq_le_gram (K : X → Y → ℝ) (α : X → ℝ) (β : Y → ℝ)
    (hbd : ∀ i j, |wAvg (fun x => K x i * K x j)| ≤ 1) (hα : ∀ x, |α x| ≤ 1) (hβ : ∀ y, |β y| ≤ 1)
    (bad : Y → Prop) {E : ℝ} (hE : 0 ≤ E)
    (hoff : ∀ i j, i ≠ j → ¬ bad i → ¬ bad j →
      |wAvg (fun x => K x i * K x j)| ≤ E) :
    |wAvg (fun x => α x * wAvg (fun i => β i * K x i))|^2 ≤
      E + 1 / (Fintype.card Y : ℝ) +
      2 * ((univ.filter bad).card : ℝ) / Fintype.card Y := by
  classical
  let I (i : Y) : ℝ := if bad i then 1 else 0
  let U : ℝ := Fintype.card X
  let V : ℝ := Fintype.card Y
  have hU : 0 < U := by dsimp [U]; exact_mod_cast Fintype.card_pos
  have hV : 0 < V := by dsimp [V]; exact_mod_cast Fintype.card_pos
  have hc (i j : Y) : (β i * β j) * (∑ x, K x i * K x j) ≤
      U * (E + (if i=j then (1:ℝ) else 0) + I i + I j) := by
    have hβb : |β i * β j| ≤ 1 := by
      rw [abs_mul]; simpa only [one_mul] using mul_le_mul (hβ i) (hβ j) (abs_nonneg _) zero_le_one
    have hs : |wAvg (fun x => K x i * K x j)| ≤
        E + (if i=j then (1:ℝ) else 0) + I i + I j := by
      by_cases heq : i=j
      · subst j
        by_cases hi : bad i <;> simp [I,hi] <;> linarith only [hbd i i,hE]
      · by_cases hi : bad i <;> by_cases hj : bad j <;>
          simp [heq,I,hi,hj] <;> first | exact hoff i j heq hi hj | linarith only [hbd i j,hE]
    rw [wAvg, abs_div, abs_of_pos hU, div_le_iff₀ hU] at hs
    calc _ ≤ |(β i * β j) * ∑ x, K x i * K x j| := le_abs_self _
         _ ≤ |∑ x, K x i * K x j| := by
           rw [abs_mul]; simpa only [one_mul] using mul_le_mul_of_nonneg_right hβb (abs_nonneg _)
         _ ≤ _ := hs.trans_eq (mul_comm ..)
  let G (x : X) := ∑ i, β i * K x i
  have hex : ∑ x, (G x)^2 = ∑ i, ∑ j, (β i * β j) * ∑ x, K x i * K x j := by
    calc _ = ∑ x, ∑ i, ∑ j, (β i * β j) * (K x i * K x j) := by
           apply Finset.sum_congr rfl
           intro x _
           simp only [G,sq,Finset.sum_mul,Finset.mul_sum]
           exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
         _ = _ := by
           rw [Finset.sum_comm]
           apply Finset.sum_congr rfl
           intro i _
           rw [Finset.sum_comm]
           simp only [Finset.mul_sum]
  let B : ℝ := (univ.filter bad).card
  have hcount : (∑ i, I i) = B := by simp [I,B]
  have hgram : ∑ x, (G x)^2 ≤ U*(V^2*E + V + 2*V*B) := by
    rw [hex]
    apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hc i j))).trans_eq
    simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,hcount]
    simp [V,B]
    ring_nf
    simp
  have ha2 : ∑ x, (α x)^2 ≤ U := by
    calc _ ≤ ∑ _x : X, (1:ℝ) := Finset.sum_le_sum fun x _ => by
           rw [← sq_abs]; nlinarith [abs_nonneg (α x),hα x]
         _ = _ := by simp [U]
  have hcs := (Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset X) α G).trans
    ((mul_le_mul_of_nonneg_right ha2 (Finset.sum_nonneg (fun x _ => sq_nonneg (G x)))).trans
      (mul_le_mul_of_nonneg_left hgram hU.le))
  have havg : wAvg (fun x => α x * wAvg (fun i => β i * K x i)) =
      (∑ x, α x * G x)/(U*V) := by
    simp only [wAvg,← mul_div_assoc,← Finset.sum_div,G,U,V]
    ring
  rw [havg,sq_abs,div_pow,div_le_iff₀ (sq_pos_of_pos (mul_pos hU hV))]
  refine hcs.trans_eq ?_
  change U * (U * (V^2*E + V + 2*V*B)) = (E + 1/V + 2*B/V) * (U*V)^2
  field_simp

/-- Pointwise bounded kernels satisfy the Gram bound by the triangle inequality. -/
theorem bilinear_sq_le (K : X → Y → ℝ) (α : X → ℝ) (β : Y → ℝ)
    (hK : ∀ x y, |K x y| ≤ 1) (hα : ∀ x, |α x| ≤ 1) (hβ : ∀ y, |β y| ≤ 1)
    (bad : Y → Prop) {E : ℝ} (hE : 0 ≤ E)
    (hoff : ∀ i j, i ≠ j → ¬ bad i → ¬ bad j →
      |wAvg (fun x => K x i * K x j)| ≤ E) :
    |wAvg (fun x => α x * wAvg (fun i => β i * K x i))|^2 ≤
      E + 1 / (Fintype.card Y : ℝ) +
      2 * ((univ.filter bad).card : ℝ) / Fintype.card Y := by
  classical
  let U : ℝ := Fintype.card X
  have hU : 0 < U := by dsimp only [U]; exact_mod_cast Fintype.card_pos
  have hbd (i j : Y) : |wAvg (fun x => K x i * K x j)| ≤ 1 := by
    rw [wAvg, abs_div, abs_of_pos hU, div_le_iff₀ hU, one_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc _ ≤ ∑ _x : X, (1:ℝ) := Finset.sum_le_sum fun x _ => by
          rw [abs_mul]
          simpa only [one_mul] using mul_le_mul (hK x i) (hK x j) (abs_nonneg _) zero_le_one
         _ = _ := by simp [U]
  exact bilinear_sq_le_gram K α β hbd hα hβ bad hE hoff

end SuperPolyChar2.Part39o
