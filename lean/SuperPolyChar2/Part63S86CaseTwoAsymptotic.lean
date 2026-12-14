import SuperPolyChar2.Part63S86CaseTwoAllHeavy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform S86 Case 2 asymptotic limit on the actual moving target.
This is only the heavy-smooth half of the full collar estimate. -/

namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

def caseTwoContribution (δ : ℝ) (n : ℕ) (h : K[X]) : ℝ :=
  (n:ℝ)^2 *
    ((∑ F : MonicDegK K n, if IsCoprime h F.val ∧
        (2:ℝ)/5*n < ((smoothPart (δ*n) F.val).natDegree:ℝ) then
      |movingSmoothCollar n (s86SmoothDegreeWeight (1/δ) n) F.val/(n:ℝ)| *
        |fixedGamma n (F.val+h)| else 0) / (qK K:ℝ)^n)

theorem exceptional_decay (C : ℝ) {δ : ℝ} (hd : 0<δ) :
    Tendsto (fun n : ℕ => C*(n:ℝ)^2*(qK K:ℝ)^(-δ*n/4:ℝ)) atTop (𝓝 0) := by
  let q : ℝ := qK K
  have H : 1<q := by dsimp [q]; exact_mod_cast
    (lt_of_lt_of_le (by decide : 1<2) (two_le_qK (K:=K)))
  let b := δ*Real.log q/4
  have b0 : 0<b := by dsimp [b]; exact div_pos (mul_pos hd (Real.log_pos H)) (by norm_num)
  have N := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 b b0).comp tendsto_natCast_atTop_atTop
  have L := N.const_mul C
  rw [mul_zero] at L
  convert L using 1
  funext n
  have qp : 0<q := lt_trans (by norm_num) H
  change C*(n:ℝ)^2*q^(-δ*n/4:ℝ) = C*((n:ℝ)^(2:ℝ)*Real.exp (-b*n))
  rw [Real.rpow_def_of_pos qp,show ((n:ℝ)^(2:ℝ)) = (n:ℝ)^2 by norm_num]
  unfold b
  rw [show Real.log q*(-δ*(n:ℝ)/4) = -(δ*Real.log q/4)*(n:ℝ) by ring]
  ring

set_option maxRecDepth 8000 in
/-- The Case 2 error tends to zero uniformly for every moving h in the
actual admissible region, after limsup in n and then δ↓0. -/
theorem s86_caseTwo_uniform :
    ∃ C : ℝ, 0<C ∧ ∀ (δ : ℝ), 0<δ → δ≤1 →
      ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
        caseTwoContribution δ n h / movingSingular h ≤ C*Real.exp (-(3:ℝ)/(100*δ)) := by
  let M := freqDecayConst K*FourierMoment collarSchwartz (FExp+1)*
    FourierMoment spliceSchwartz (YExp+1)
  have M0 : 0≤M := by
    have f0 : 0≤FourierMoment collarSchwartz (FExp+1) :=
      MeasureTheory.integral_nonneg (fun _ => by positivity)
    have g0 : 0≤FourierMoment spliceSchwartz (YExp+1) :=
      MeasureTheory.integral_nonneg (fun _ => by positivity)
    unfold M freqDecayConst freqConst Part52JointBinBound.rate
    positivity
  have MP : 0<(M+1:ℝ) := add_pos_of_nonneg_of_pos M0 zero_lt_one
  refine ⟨M+1,MP,?_⟩
  intro δ δ0 δ1
  obtain ⟨D,_,hD⟩ := s86_actual_caseTwo_all (K:=K) δ0 δ1
  let J := Real.exp (-(3:ℝ)/(100*δ))
  have J0 : 0<J := by dsimp [J]; positivity
  have hE := exceptional_decay (K:=K) D δ0
  have small := (tendsto_order.1 hE).2 (J/9) (by positivity)
  filter_upwards [small,eventually_ge_atTop (1:ℕ)] with n ns hn
  intro h hh
  have S := movingSingular_ge_ninth (K:=K) hh.2.2
  have S0 : 0<movingSingular h := (by norm_num : (0:ℝ)<1/9).trans_le S
  apply (div_le_iff₀ S0).mpr
  have H := hD n h hn hh.2.1 hh.1 hh.2.2
  change caseTwoContribution δ n h ≤ _ at H
  have E : D*(n:ℝ)^2*(qK K:ℝ)^(-δ*n/4:ℝ) ≤ J*movingSingular h := le_trans ns.le (calc
    J/9 = J*(1/9) := by ring
    _ ≤ J*movingSingular h := mul_le_mul_of_nonneg_left S J0.le)
  apply H.trans
  apply (add_le_add (le_refl _) E).trans_eq
  unfold M J
  ring

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.exceptional_decay
#print axioms SuperPolyChar2.Part63.S86CaseTwo.s86_caseTwo_uniform



