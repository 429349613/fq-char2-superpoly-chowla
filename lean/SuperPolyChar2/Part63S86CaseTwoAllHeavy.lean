import SuperPolyChar2.Part63S86CaseTwoEndpoint
import SuperPolyChar2.Part63S86CaseTwoExceptional

/-! Full S86 Case 2: put the actual square-thick exception back.
The estimate is uniform in every admissible moving target of degree < n. -/

namespace SuperPolyChar2.Part63.S86CaseTwo

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part36b1b
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

def supBound (f : SchwartzMap ℝ ℂ) : ℝ := (SchwartzMap.seminorm ℝ 0 0) f

theorem supBound_nonneg (f : SchwartzMap ℝ ℂ) : 0≤supBound f := apply_nonneg _ _

theorem schwartzMu_divisor_bound (f : SchwartzMap ℝ ℂ) (x a : ℝ) (F : K[X]) :
    ‖schwartzMu f x a F‖ ≤ supBound f*(monicDivisorsK F).card := by
  unfold schwartzMu
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _D∈monicDivisorsK F,supBound f := by
      apply sum_le_sum
      intro D _
      rw [norm_mul]
      have m : ‖(muK D:ℂ)‖≤1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast abs_muK_le_one D
      exact (mul_le_mul m (f.norm_le_seminorm ℝ _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

variable [CharP K 2]
attribute [local instance] fintypeMonicDegK

/-- The actual Case 2 contribution (without any restriction on squared
factors) is on the n^{-2} scale with an exponentially small δ term and
an explicitly decaying n term. This is not the still-separate Case 1. -/
theorem s86_actual_caseTwo_all {δ : ℝ} (hd : 0<δ) (hd1 : δ≤1) :
    ∃ C : ℝ, 0≤C ∧ ∀ (n : ℕ) (h : K[X]), 0<n → h.degree<n → h≠0 →
      (qK K = 2 → X*(X+1)∣h) →
      (n:ℝ)^2 *
        ((∑ F : MonicDegK K n, if IsCoprime h F.val ∧
            (2:ℝ)/5*n < ((smoothPart (δ*n) F.val).natDegree:ℝ) then
          |movingSmoothCollar n (s86SmoothDegreeWeight (1/δ) n) F.val/(n:ℝ)| *
            |fixedGamma n (F.val+h)| else 0) / (qK K:ℝ)^n) ≤
        freqDecayConst K * movingSingular h * Real.exp (-(3:ℝ)/(100*δ)) *
          FourierMoment collarSchwartz (FExp+1) * FourierMoment spliceSchwartz (YExp+1) +
            C*(n:ℝ)^2*(qK K:ℝ)^(-δ*n/4:ℝ) := by
  obtain ⟨CE,hCE,EX⟩ := actual_exceptional_divisor_pair (K:=K) hd
  let A := supBound collarSchwartz
  let B := supBound spliceSchwartz
  have A0 := supBound_nonneg collarSchwartz
  have B0 := supBound_nonneg spliceSchwartz
  refine ⟨A*B*CE,by dsimp [A,B]; positivity,?_⟩
  intro n h hn hh h0 hadm
  let q : ℝ := qK K
  let E := sqfullExceptional (K:=K) δ n
  let normH (F : K[X]) := |movingSmoothCollar n (s86SmoothDegreeWeight (1/δ) n) F/(n:ℝ)|
  let normG (F : K[X]) := |fixedGamma n F|
  let c (F : MonicDegK K n) := normH F.val * normG (F.val+h)
  let w (F : MonicDegK K n) := if IsCoprime h F.val ∧ heavySmoothRegion δ n F.val then c F else 0
  let v (F : MonicDegK K n) := if IsCoprime h F.val ∧
      (2:ℝ)/5*n < ((smoothPart (δ*n) F.val).natDegree:ℝ) then c F else 0
  let tau (F : MonicDegK K n) : ℝ :=
    (monicDivisorsK F.val).card*(monicDivisorsK (F.val+h)).card
  have S (F : MonicDegK K n) : c F≤A*B*tau F := by
    have hF := normalized_collar_abs hn F.prop.1 F.prop.2 hd
    have hY := fixedGamma_abs n (F.val+h)
    have H := schwartzMu_divisor_bound collarSchwartz (δ*n) (n/2) F.val
    have G := schwartzMu_divisor_bound spliceSchwartz (n:ℝ) 0 (F.val+h)
    have hδ : δ*‖schwartzMu collarSchwartz (δ*n) (n/2) F.val‖ ≤
        ‖schwartzMu collarSchwartz (δ*n) (n/2) F.val‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hd1
    unfold c normH normG
    rw [hF,hY]
    apply (mul_le_mul (hδ.trans H) G (norm_nonneg _) (mul_nonneg A0 (by positivity))).trans_eq
    unfold A B tau
    ring
  have P (F : MonicDegK K n) : v F≤w F+if F∈E then A*B*tau F else 0 := by
    by_cases eh : F∈E
    · have ew : 0≤w F := by unfold w c normH normG; split_ifs <;> positivity
      by_cases ev : IsCoprime h F.val ∧ (2:ℝ)/5*n < ((smoothPart (δ*n) F.val).natDegree:ℝ)
      · rw [show v F = c F from ite_eq_left ev,ite_eq_left eh]
        exact (S F).trans (le_add_of_nonneg_left ew)
      · rw [show v F = 0 from ite_eq_right ev,ite_eq_left eh]
        exact add_nonneg ew (by unfold tau; positivity)
    · rw [ite_eq_right eh,add_zero]
      have ub : ((sqfullPartK F.val).natDegree:ℝ)≤δ*n := by
        apply le_of_not_gt
        intro H
        exact eh (mem_filter.mpr ⟨mem_univ _,H⟩)
      unfold v w heavySmoothRegion
      simp [ub]
  have c0 : 0≤(n:ℝ)^2/q^n := by dsimp [q]; positivity
  have W := s86_actual_caseTwo hn hd hd1 hh h0 hadm
  have X := EX n h hh
  change (n:ℝ)^2*((∑ F,v F)/q^n) ≤ _
  have L := mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun F _=>P F)) c0
  have LE : (∑ F : MonicDegK K n, if F∈E then A*B*tau F else 0) =
      A*B*∑ F∈E,tau F := by
    rw [←sum_filter]
    have s : (univ.filter fun F : MonicDegK K n => F∈E) = E := by ext F; simp
    rw [s,←mul_sum]
  calc
    _ = ((n:ℝ)^2/q^n)*(∑ F,v F) := by ring
    _ ≤ ((n:ℝ)^2/q^n)*((∑ F,w F)+A*B*∑ F∈E,tau F) := by
      simpa only [sum_add_distrib,LE] using L
    _ = (n:ℝ)^2*((∑ F,w F)/q^n) + A*B*(n:ℝ)^2*((∑ F∈E,tau F)/q^n) := by ring
    _ ≤ _ := by
      apply add_le_add W
      convert mul_le_mul_of_nonneg_left X (show 0≤A*B*(n:ℝ)^2 by positivity) using 1; ring

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.s86_actual_caseTwo_all



