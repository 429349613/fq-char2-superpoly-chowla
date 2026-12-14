import SuperPolyChar2.Part64AxisTwoSourceReindex
import SuperPolyChar2.Part64AxisTwoFixedMMask
import SuperPolyChar2.Part64AxisOneSource
import SuperPolyChar2.Part63CompactAxisFrobenius

/-!
# Actual W insertion, before the joint residue/trace Cauchy split

All moments are first computed on the fixed-M legal B rows. They are
sent back to the original A rows to retain the true divisor mass.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part34 Part36b1b Part46f Part32a
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section
attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {N d e : ℕ} {H : K[X]}

omit [CharP K 2] in
def axisTwoTrueRows {V : Type*} [AddCommMonoid V] (N d : ℕ) (H : K[X])
    (R : Finset (MonicDegK K e)) (w : K[X] → K[X] → K[X] → K[X] → V) : V :=
  ∑ M∈R, ∑ D : MonicDegK K d,
    if IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H then
      ∑ B∈axisTwoBRows M.val D.val H (N+1-e),
        w M.val D.val ((M.val*B.val+H)/ₘ D.val) B.val
    else 0

omit [CharP K 2] in
def axisTwoTrueModuli (R : Finset (MonicDegK K e)) (H D A : K[X]) : Finset (MonicDegK K e) :=
  R.filter fun M => (IsCoprime M.val D ∧ IsCoprime (M.val*D) H) ∧ M.val ∣ D*A+H

omit [CharP K 2] in
def axisTwoTrueCoeff (H : K[X]) (α β : K[X] → ℂ)
    (tag : K[X]→K[X]→ℂ) (M D A B : K[X]) : ℂ :=
  if IsCoprime B H then α B*(β M*(muK A:ℂ)*tag D A) else 0

set_option maxHeartbeats 700000 in
omit [CharP K 2] in
theorem axisTwoTrueRows_eq_source (N e d : ℕ) (H : K[X]) (α β : K[X] → ℂ)
    (tag : K[X]→K[X]→ℂ) :
    axisTwoTrueRows N d H (univ : Finset (MonicDegK K e)) (axisTwoTrueCoeff H α β tag) =
      axisTwoSourceSum (N+1) H d e α β tag := by
  unfold axisTwoTrueRows axisTwoSourceSum
  refine sum_congr rfl fun M _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun D _ => ?_
  rw [mul_sum]
  by_cases hC : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
  · have hc' : IsCoprime (D.val*M.val) H := by simpa only [mul_comm] using hC.2
    rw [ite_eq_left hC,axisTwoBRows,sum_filter]
    refine sum_congr rfl fun B _ => ?_
    by_cases hB : IsCoprime B.val H <;> by_cases hdv : D.val ∣ M.val*B.val+H <;>
      by_cases ht : (M.val*B.val).nextCoeff=H.nextCoeff+1 <;>
      simp [axisTwoTrueCoeff,hC.1,hc',hB,hdv,ht]
    ring
  · rw [ite_eq_right hC]
    symm
    refine sum_eq_zero fun B _ => ?_
    rw [ite_eq_right ?_,mul_zero]
    intro h
    exact hC ⟨h.1,by simpa only [mul_comm M.val D.val] using h.2.1⟩

set_option maxHeartbeats 950000 in
/-- Reindex before taking absolute values or regrouping the signed term. -/
theorem axisTwo_trueRows_swap {V : Type*} [AddCommMonoid V]
    (hm : H.Monic) (hH : H.natDegree=N+1) (hde : d+e≤N)
    (R : Finset (MonicDegK K e)) (w : K[X] → K[X] → K[X] → K[X] → V) :
    axisTwoTrueRows N d H R w =
      ∑ D : MonicDegK K d, ∑ A : MonicDegK K (N-d),
        ∑ M ∈ axisTwoTrueModuli R H D.val A.val,
          w M.val D.val A.val ((D.val*A.val+H)/ₘ M.val) := by
  have re (M : MonicDegK K e) (D : MonicDegK K d) :
      (if IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H then
        ∑ B∈axisTwoBRows M.val D.val H (N+1-e),w M.val D.val ((M.val*B.val+H)/ₘ D.val) B.val
       else 0) =
      ∑ A : MonicDegK K (N-d),
        if (IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H) ∧ M.val∣D.val*A.val+H then
          w M.val D.val A.val ((D.val*A.val+H)/ₘ M.val) else 0 := by
    by_cases h : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
    · rw [ite_eq_left h, axisTwo_A_B_reindex hm hH D M hde]
      simp only [axisTwoARows,sum_filter,h,true_and]
    · simp [h]
  unfold axisTwoTrueRows
  simp_rw [re]
  rw [sum_comm (s:=R) (t:=(univ : Finset (MonicDegK K d)))]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_comm]
  simp only [axisTwoTrueModuli,sum_filter]

set_option maxHeartbeats 2500000 in
theorem axisTwo_trueRows_moment (hm : H.Monic) (hH : H.natDegree=N+1) (hde : d+e≤N)
    (R : Finset (MonicDegK K e)) (c : ℕ) (w : K[X]→K[X]→K[X]→K[X]→ℝ)
    (hw : ∀ (D : MonicDegK K d) (A : MonicDegK K (N-d))
      (M : MonicDegK K e), M∈axisTwoTrueModuli R H D.val A.val →
      w M.val D.val A.val ((D.val*A.val+H)/ₘ M.val) ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+H))^c) :
    axisTwoTrueRows N d H R w ≤ ((N:ℝ)+2)^(2^((c+2)*2)-1)*(qK K:ℝ)^(N+1) := by
  rw [axisTwo_trueRows_swap hm hH hde]
  let τ := compactDivisorMass (K:=K)
  let T (D : MonicDegK K d) (A : MonicDegK K (N-d)) :=
    τ (D.val*A.val)*τ (D.val*A.val+H)
  have he : d+(N-d)=N := by omega
  have hm' : IsMonicOfDegree H (d+(N-d)+1) := by rw [he]; exact ⟨hH,hm⟩
  refine le_trans (b := ∑ D : MonicDegK K d, ∑ A : MonicDegK K (N-d), T D A^(c+1)) ?_ ?_
  · refine sum_le_sum fun D _ => sum_le_sum fun A _ => ?_
    let U := axisTwoTrueModuli R H D.val A.val
    have hX := D.property.1.mul A.property.1
    have hY := axisOne_shift_degree (h:=H)
      ((show IsMonicOfDegree D.val d from ⟨D.property.2,D.property.1⟩).mul
        (show IsMonicOfDegree A.val (N-d) from ⟨A.property.2,A.property.1⟩)) hm'
    have hcard : (U.card:ℝ) ≤ τ (D.val*A.val+H) := by
      have hsub : U.image Subtype.val ⊆ monicDivisorsK (D.val*A.val+H) := by
        intro P hP
        obtain ⟨M,hM,heq⟩ := mem_image.mp hP
        rw [← heq]
        dsimp only [U] at hM
        rw [axisTwoTrueModuli,mem_filter] at hM
        exact (mem_monicDivisorsK hY.ne_zero).mpr ⟨M.property.1,hM.2.2⟩
      have hc := card_le_card hsub
      rw [card_image_of_injective _ Subtype.val_injective] at hc
      dsimp only [τ,compactDivisorMass]
      exact_mod_cast hc
    refine (sum_le_sum (s:=U) (fun M hM => hw D A M hM)).trans ?_
    rw [sum_const,nsmul_eq_mul,pow_succ']
    have ht := le_mul_of_one_le_left (compactDivisorMass_nonneg (D.val*A.val+H))
      (compactDivisorMass_one_le hX.ne_zero)
    have ht' : 0 ≤ T D A := mul_nonneg (compactDivisorMass_nonneg _) (compactDivisorMass_nonneg _)
    exact mul_le_mul_of_nonneg_right (hcard.trans ht) (pow_nonneg ht' _)
  · have hp := axisOne_shifted_product_moment d (N-d) (c+1) hm'
    rw [he] at hp
    exact hp

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.axisTwoTrueRows_eq_source
#print axioms SuperPolyChar2.Part64.axisTwo_trueRows_swap
#print axioms SuperPolyChar2.Part64.axisTwo_trueRows_moment
