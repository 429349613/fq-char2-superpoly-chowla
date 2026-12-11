import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Pointwise dyadic-product envelopes -/
namespace SuperPolyChar2.Part52ProductEnvelope

open Finset
open scoped Classical

noncomputable def upper {ι : Type*} (s : Finset ι) (U : ι → ℝ) : ℝ :=
  ∏ j ∈ s, U j

noncomputable def gap {ι : Type*} (s : Finset ι) (L U : ι → ℝ) : ℝ :=
  ∑ j ∈ s, (U j-L j)*∏ i ∈ s.erase j, U i

/-- Combining binwise envelopes is valid even when the lower functions
are negative. Only the true indicators and the upper functions must
be nonnegative. -/
theorem bracket {ι : Type*} (s : Finset ι) (L I U : ι → ℝ)
    (I0 : ∀ j ∈ s, 0≤I j) (Ile : ∀ j ∈ s, I j≤U j)
    (Lle : ∀ j ∈ s, L j≤I j) :
    upper s U-gap s L U ≤ (∏ j ∈ s,I j) ∧ (∏ j ∈ s,I j) ≤ upper s U := by
  classical
  have top : (∏ j ∈ s,I j) ≤ upper s U := prod_le_prod₀ I0 Ile
  refine ⟨?_,top⟩
  clear top
  induction s using Finset.induction_on with
  | empty => simp [upper,gap]
  | @insert j s jn ih =>
    have I0' (i) (hi : i∈s) := I0 i (mem_insert_of_mem hi)
    have Ile' (i) (hi : i∈s) := Ile i (mem_insert_of_mem hi)
    have Lle' (i) (hi : i∈s) := Lle i (mem_insert_of_mem hi)
    have hl := ih I0' Ile' Lle'
    have ti : (∏ i ∈ s,I i)≤upper s U := prod_le_prod₀ I0' Ile'
    have pi : 0≤∏ i ∈ s,I i := prod_nonneg I0'
    have uj : 0≤U j := (I0 _ (mem_insert_self _ _)).trans (Ile _ (mem_insert_self _ _))
    have di : 0≤U j-I j := sub_nonneg.mpr (Ile _ (mem_insert_self _ _))
    have dl : U j-I j≤U j-L j := sub_le_sub_left (Lle _ (mem_insert_self _ _)) _
    have tail : (∑ i ∈ s, (U i-L i)*(∏ l ∈ (insert j s).erase i,U l)) =
        U j*gap s L U := by
      unfold gap
      rw [mul_sum]
      apply sum_congr rfl
      intro i him
      have hij : i≠j := fun eq => jn (eq ▸ him)
      rw [erase_insert_of_ne hij.symm,prod_insert (by intro hh; exact jn (mem_of_mem_erase hh))]
      ring
    have G : gap (insert j s) L U = (U j-L j)*upper s U+U j*gap s L U := by
      unfold gap at ⊢
      rw [sum_insert jn,erase_insert jn,tail]
      rfl
    rw [G,upper,prod_insert jn,prod_insert jn]
    change U j*upper s U-((U j-L j)*upper s U+U j*gap s L U) ≤ I j*(∏ i ∈ s,I i)
    have a : U j*(upper s U-(∏ i ∈ s,I i)) ≤ U j*gap s L U :=
      mul_le_mul_of_nonneg_left (sub_le_comm.mp hl) uj
    have b : (U j-I j)*(∏ i ∈ s,I i)≤(U j-L j)*upper s U :=
      (mul_le_mul_of_nonneg_left ti di).trans (mul_le_mul_of_nonneg_right dl (pi.trans ti))
    nlinarith only [a,b]

/-- Comparing a finite density product to its first two moments is
enough for a lower bound on the model rough-layer mass. -/
theorem log_product_bracket {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hhalf : ∀ i∈s, p i≤1/2) :
    Real.exp (-(∑ i ∈ s,p i)-2*(∑ i ∈ s,(p i)^2)) ≤
      (∏ i ∈ s, (1-p i)) ∧
    (∏ i ∈ s,(1-p i)) ≤ Real.exp (-(∑ i ∈ s,p i)) := by
  have pos (i) (hi : i∈s) : 0<1-p i := by linarith [hhalf i hi]
  have low (i) (hi : i∈s) :
      -p i - 2*(p i)^2 ≤ Real.log (1-p i) := by
    have H := Real.log_le_sub_one_of_pos (inv_pos.mpr (pos i hi))
    rw [Real.log_inv] at H
    have E : (1-p i)⁻¹-1=p i/(1-p i) := by
      field_simp [(pos i hi).ne']; ring
    rw [E] at H
    have M : p i/(1-p i)≤p i+2*(p i)^2 := by
      apply (div_le_iff₀ (pos i hi)).mpr
      nlinarith only [mul_nonneg (sq_nonneg (p i)) (sub_nonneg.mpr (hhalf i hi))]
    linarith only [M,H]
  have high (i) (hi : i∈s) : Real.log (1-p i)≤-p i := by
    linarith only [Real.log_le_sub_one_of_pos (pos i hi)]
  have P : Real.exp (∑ i ∈ s,Real.log (1-p i)) = ∏ i ∈ s,(1-p i) := by
    rw [Real.exp_sum]
    exact prod_congr rfl (fun i hi => Real.exp_log (pos i hi))
  rw [←P]
  constructor
  · apply Real.exp_le_exp.mpr
    simpa only [sum_sub_distrib,sum_neg_distrib,←mul_sum] using sum_le_sum low
  · apply Real.exp_le_exp.mpr
    simpa only [sum_neg_distrib] using sum_le_sum high

/-- A logarithmic first moment and bounded second moment give a
two-sided dimension-one scale for the finite local density. -/
theorem model_density_scale {ι : Type*} (s : Finset ι) (p : ι → ℝ) {z B C : ℝ}
    (zp : 0<z) (hh : ∀ i∈s, p i≤1/2)
    (lo : Real.log z-B ≤ ∑ i ∈ s,p i) (hi : (∑ i ∈ s,p i) ≤ Real.log z+B)
    (sq : (∑ i ∈ s,(p i)^2)≤C) :
    Real.exp (-(B+2*C))/z ≤ (∏ i ∈ s, (1-p i)) ∧
      (∏ i ∈ s,(1-p i)) ≤ Real.exp B/z := by
  obtain ⟨lower,upper⟩ := log_product_bracket s p hh
  constructor
  · apply le_trans _ lower
    rw [div_eq_mul_inv,←Real.exp_log zp,←Real.exp_neg,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hi,sq]
  · apply upper.trans
    rw [div_eq_mul_inv,←Real.exp_log zp,←Real.exp_neg,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [lo]

private theorem partial_binomial (v l : ℕ) :
    ∑ j ∈ range (l+1), (-1:ℝ)^j * (v+1).choose j = (-1:ℝ)^l * v.choose l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

private theorem even_sign (k : ℕ) : (-1:ℝ)^(2*k+2) = 1 := by
  rw [pow_add,pow_mul]
  norm_num

private theorem odd_sign (k : ℕ) : (-1:ℝ)^(2*k+1) = -1 := by
  rw [pow_add,pow_mul]
  norm_num

/-- The alternating truncations at an odd and the next even order
bracket the indicator of zero divisibility events. -/
theorem bonferroni_bin (v k : ℕ) :
    let lower := ∑ j ∈ range (2*k+2), (-1:ℝ)^j*(v.choose j:ℝ)
    let upper := ∑ j ∈ range (2*k+3), (-1:ℝ)^j*(v.choose j:ℝ)
    lower ≤ (if v=0 then (1:ℝ) else 0) ∧
      (if v=0 then (1:ℝ) else 0) ≤ upper ∧
      upper-lower = (v.choose (2*k+2):ℝ) := by
  have gap : (∑ j ∈ range (2*k+3), (-1:ℝ)^j*(v.choose j:ℝ)) -
      (∑ j ∈ range (2*k+2), (-1:ℝ)^j*(v.choose j:ℝ)) = (v.choose (2*k+2):ℝ) := by
    rw [show 2*k+3=(2*k+2)+1 by omega, sum_range_succ,even_sign,one_mul]
    ring
  refine ⟨?_,?_,gap⟩
  · cases v with
    | zero => rw [show 2*k+2=(2*k+1)+1 by omega, sum_range_succ']; simp
    | succ v =>
      rw [show 2*k+2=(2*k+1)+1 by omega, partial_binomial,odd_sign]
      simp only [Nat.succ_ne_zero,ite_false,neg_one_mul,neg_nonpos]
      positivity
  · cases v with
    | zero => rw [show 2*k+3=(2*k+2)+1 by omega, sum_range_succ']; simp
    | succ v =>
      rw [show 2*k+3=(2*k+2)+1 by omega, partial_binomial,even_sign,one_mul]
      simp only [Nat.succ_ne_zero, ite_false]
      positivity

/-- The prime progression density x/(1-x) differs from the monic
polynomial density x by a summable quadratic correction. This converts
the elementary degree-prime moments into a rough local product bound. -/
theorem reduced_local_density_scale {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {z B C : ℝ} (zp : 0<z) (x0 : ∀ i∈s, 0≤x i) (xmax : ∀ i∈s, x i≤1/4)
    (lo : Real.log z-B≤∑ i ∈ s,x i) (hi : (∑ i ∈ s,x i)≤Real.log z+B)
    (sq : (∑ i ∈ s,(x i)^2)≤C) :
    Real.exp (-(B+6*C))/z ≤ (∏ i ∈ s, (1-x i/(1-x i))) ∧
      (∏ i ∈ s, (1-x i/(1-x i))) ≤ Real.exp (B+2*C)/z := by
  let y (i : ι) := x i/(1-x i)
  have denom (i) (hi : i∈s) : 0<1-x i := by linarith [xmax i hi]
  have expr (i) (hi : i∈s) : y i - x i = (x i)^2/(1-x i) := by
    dsimp [y]
    field_simp [(denom i hi).ne']; ring
  have lower (i) (hi : i∈s) : x i≤y i := by
    have H := div_nonneg (sq_nonneg (x i)) (denom i hi).le
    linarith only [H,expr i hi]
  have upper' (i) (hi : i∈s) : y i≤(4/3:ℝ)*x i := by
    dsimp [y]
    apply (div_le_iff₀ (denom i hi)).mpr
    nlinarith [mul_nonneg (x0 i hi) (sub_nonneg.mpr (xmax i hi))]
  have diff (i) (hi : i∈s) : y i≤x i+2*(x i)^2 := by
    have H : (x i)^2/(1-x i)≤2*(x i)^2 := by
      apply (div_le_iff₀ (denom i hi)).mpr
      nlinarith [mul_nonneg (sq_nonneg (x i)) (sub_nonneg.mpr (xmax i hi))]
    linarith only [expr i hi,H]
  have half (i) (hi : i∈s) : y i≤1/2 := by linarith [upper' i hi,xmax i hi]
  have sy (i) (hi : i∈s) : (y i)^2≤2*(x i)^2 := by
    have yy := pow_le_pow_left₀ ((x0 i hi).trans (lower i hi)) (upper' i hi) 2
    nlinarith only [yy,sq_nonneg (x i)]
  have L : Real.log z-(B+2*C)≤ ∑ i ∈ s,y i := by
    have c0 := (sum_nonneg (fun i _ => sq_nonneg (x i))).trans sq
    linarith only [c0,lo,sum_le_sum lower]
  have H : (∑ i ∈ s,y i)≤Real.log z+(B+2*C) := by
    have hd := sum_le_sum diff
    rw [sum_add_distrib,←mul_sum] at hd
    linarith only [hd,hi,sq]
  have M : (∑ i ∈ s,(y i)^2)≤2*C := by
    have hm := sum_le_sum sy
    rw [←mul_sum] at hm
    linarith only [hm,sq]
  have model := model_density_scale s y zp half L H M
  have eq : -(B+2*C+2*(2*C)) = -(B+6*C) := by ring
  rw [eq] at model
  exact model

/-- Relative bin errors add on the dimension-one scale. This is the
model gap estimate after independent bin expectations have been evaluated. -/
theorem relative_gap {ι : Type*} (s : Finset ι) (L V U ε : ι → ℝ)
    (V0 : ∀ j∈s, 0≤V j) (Lle : ∀ j∈s, L j≤V j)
    (Uge : ∀ j∈s, V j≤U j) (ε0 : ∀ j∈s, 0≤ε j)
    (δ : ∀ j∈s, U j-L j≤ε j*V j) :
    upper s U ≤ (∏ j∈s,V j)*Real.exp (∑ j∈s,ε j) ∧
      gap s L U ≤ (∏ j∈s,V j)*Real.exp (∑ j∈s,ε j)*(∑ j∈s,ε j) := by
  classical
  have ub (j) (hj : j∈s) : U j≤V j*Real.exp (ε j) := by
    have eq : V j * (ε j + 1) = ε j*V j+V j := by ring
    calc
      _ ≤ ε j*V j+V j := by linarith only [δ j hj,Lle j hj]
      _ = V j*(ε j+1) := eq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (V0 j hj)
  have AU : upper s U ≤ (∏ j∈s,V j)*Real.exp (∑ j∈s,ε j) := by
    rw [Real.exp_sum,←prod_mul_distrib]
    exact prod_le_prod₀ (fun j hj => (V0 j hj).trans (Uge j hj)) ub
  refine ⟨AU,?_⟩
  have g : gap s L U≤upper s U*(∑ j∈s,ε j) := by
    unfold gap
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have e : U j-L j≤ε j*U j :=
      (δ j hj).trans (mul_le_mul_of_nonneg_left (Uge j hj) (ε0 j hj))
    have non : 0≤∏ i∈s.erase j,U i := prod_nonneg (fun i hi =>
      (V0 i (mem_of_mem_erase hi)).trans (Uge i (mem_of_mem_erase hi)))
    calc
      _ ≤ (ε j*U j)*(∏ i∈s.erase j,U i) := mul_le_mul_of_nonneg_right e non
      _ = upper s U*ε j := by
        rw [show (ε j*U j)*(∏ i∈s.erase j,U i) =
          ((∏ i∈s.erase j,U i)*U j)*ε j by ring,prod_erase_mul s U hj]
        rfl
  exact g.trans (mul_le_mul_of_nonneg_right AU (sum_nonneg ε0))

/-- The lower envelope is a linear combination of the full upper
product and products with one local truncation lowered. -/
theorem lower_as_replacements {ι : Type*} (s : Finset ι) (L U : ι→ℝ) :
    upper s U - gap s L U =
      upper s U - ∑ j∈s,(upper s U-upper s (fun i => if i=j then L i else U i)) := by
  classical
  unfold gap
  congr 1
  apply sum_congr rfl
  intro j hj
  let R (i : ι) := if i=j then L i else U i
  have same : (∏ i∈s.erase j,R i) = ∏ i∈s.erase j,U i := by
    apply prod_congr rfl
    intro i hi
    exact ite_eq_right (ne_of_mem_erase hi)
  change _ = upper s U-upper s R
  unfold upper
  rw [←prod_erase_mul s U hj,←prod_erase_mul s R hj,same]
  simp only [R,ite_true]
  ring

end SuperPolyChar2.Part52ProductEnvelope

#print axioms SuperPolyChar2.Part52ProductEnvelope.bracket
#print axioms SuperPolyChar2.Part52ProductEnvelope.log_product_bracket
#print axioms SuperPolyChar2.Part52ProductEnvelope.model_density_scale
#print axioms SuperPolyChar2.Part52ProductEnvelope.bonferroni_bin
#print axioms SuperPolyChar2.Part52ProductEnvelope.reduced_local_density_scale
#print axioms SuperPolyChar2.Part52ProductEnvelope.relative_gap
#print axioms SuperPolyChar2.Part52ProductEnvelope.lower_as_replacements
