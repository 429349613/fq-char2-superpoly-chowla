import SuperPolyChar2.Part63S86CaseTwoFrequencyAggregate
import SuperPolyChar2.Part63S86CaseTwoPhaseBudget

/-! Actual S86 heavy-smooth contribution, before integration in its two
Fourier variables. Uniform in the moving shift, with a closed arithmetic
degree and local-density budget and the exact Rankin loss. -/

namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part52LocalDensity Part52JointBinBound
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

@[irreducible] def FExp : ℕ := 2*4^202
@[irreducible] def YExp : ℕ := 2*2^202

def freqConst (K : Type*) [Field K] [Fintype K] : ℝ :=
  ((4:ℝ)^(qK K+99)*(2:ℝ)^(qK K+99))*(18*(1+rate 4 1)) *
    (2*Real.exp 4)^2 * Real.exp (FExp:ℝ) * Real.exp (YExp:ℝ)

def freqRHS (K : Type*) [Field K] [Fintype K] [CharP K 2] (n zF zY : ℕ) (h : K[X]) : ℝ :=
  freqConst K * movingSingular h / (((zF:ℝ)+1)*((zY:ℝ)+1)) *
       (((n:ℝ)+1)/((zF:ℝ)+1))^FExp * (((n:ℝ)+1)/((zY:ℝ)+1))^YExp

def heavySmoothRegion (δ : ℝ) (n : ℕ) (F : K[X]) : Prop :=
  ((sqfullPartK F).natDegree:ℝ)≤δ*n ∧
    (2:ℝ)/5*n < ((smoothPart (δ*n) F).natDegree:ℝ)

omit [Fintype K] [CharP K 2] in
private theorem rankin_phase_support (F : K[X]) (x t : ℝ) :
    (∏ P ∈ irredSuppK F, rankinFreq x t P.natDegree) =
      (∏ P ∈ smoothSupport x F, Real.exp ((P.natDegree:ℝ)/(10*x))) *
        ∏ P ∈ irredSuppK F, freqWeight x t P.natDegree := by
  unfold rankinFreq smoothSupport
  rw [prod_mul_distrib,prod_filter]

set_option maxRecDepth 4096 in
theorem actual_twisted_frequency {n : ℕ} {h : K[X]} {δ : ℝ}
    (hn : 0<n) (hd : 0<δ) (hd1 : δ≤1)
    (hh : h.degree<n) (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1)∣h) (ξ t : ℝ) :
    let zF := freqCut (δ*n) ξ
    let zY := freqCut n t
    (∑ F : MonicDegK K n, if IsCoprime h F.val then
      (∏ P∈irredSuppK F.val,rankinFreq (δ*n) ξ P.natDegree) *
        (∏ P∈irredSuppK (F.val+h),freqWeight n t P.natDegree) else 0) /
      (qK K:ℝ)^n ≤ freqRHS K n zF zY h := by
  intro zF zY
  let x := δ*(n:ℝ)
  let N := (n:ℝ)
  have hx : 0<x := by dsimp [x]; exact mul_pos hd (by exact_mod_cast hn)
  have hN : 0<N := by dsimp [N]; exact_mod_cast hn
  let f := fun P : K[X] => rankinFreq x ξ P.natDegree
  let y := fun P : K[X] => freqWeight N t P.natDegree
  have prop {P : K[X]} {z : ℕ} (hp : P∈primeBand K 2 z) : P.natDegree≤z := by
    obtain ⟨d,hd,hP⟩ := mem_biUnion.mp hp
    exact (mem_monicIrredFinsetK_iff.mp hP).2.2 ▸ (mem_Icc.mp hd).2
  have lf (P : K[X]) (hp : P∈primeBand K 2 zF) : f P ≤ 1 :=
    (rankinFreq_small hx (prop hp)).trans (by norm_num)
  have ly (P : K[X]) (hp : P∈primeBand K 2 zY) : y P ≤ 1 :=
    (freqWeight_small hN (prop hp)).trans (by norm_num)
  have cut : 1000*max zF zY≤n := freqCut_degrees hd.le hd1 n ξ t
  have budget := (actual_relaxation_budget h hx hN ξ t).trans (by norm_num : (24:ℝ)/1000≤1/4)
  have H := actual_frequency_bound hh h0 hadm cut f y (B:=4) (C:=2) (by norm_num) (by norm_num)
    (fun P => rankinFreq_nonneg x ξ P.natDegree)
    (fun P => rankinFreq_le_four hx ξ P.natDegree)
    (fun P => freqWeight_nonneg N t P.natDegree)
    (fun P => freqWeight_le_two N t P.natDegree) lf ly budget
  have AF : (FExp:ℝ) = 2*4^202 := by simp only [FExp,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have AY : (YExp:ℝ) = 2*2^202 := by simp only [YExp,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  change _ ≤ freqRHS K n zF zY h
  unfold freqRHS freqConst
  rw [←Real.rpow_natCast (((n:ℝ)+1)/((zF:ℝ)+1)) FExp,
    ←Real.rpow_natCast (((n:ℝ)+1)/((zY:ℝ)+1)) YExp,AF,AY]
  exact H

/-- The actual square-thin heavy sector has the same bound with the
extra exp(-0.04/δ+0.1) factor. Heavy is tested on the factorization with
correct valuations; arbitrary multiplicities are not approximated. -/
theorem actual_heavy_frequency {n : ℕ} {h : K[X]} {δ : ℝ}
    (hn : 0<n) (hd : 0<δ) (hd1 : δ≤1)
    (hh : h.degree<n) (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1)∣h) (ξ t : ℝ) :
    let zF := freqCut (δ*n) ξ
    let zY := freqCut n t
    (∑ F : MonicDegK K n, if IsCoprime h F.val ∧ heavySmoothRegion δ n F.val then
      (∏ P∈irredSuppK F.val,freqWeight (δ*n) ξ P.natDegree) *
        (∏ P∈irredSuppK (F.val+h),freqWeight n t P.natDegree) else 0) /
      (qK K:ℝ)^n ≤
      (Real.exp (-(1:ℝ)/(25*δ))*Real.exp (1/10))*freqRHS K n zF zY h := by
  intro zF zY
  let q : ℝ := qK K
  let g := Real.exp (-(1:ℝ)/(25*δ))*Real.exp (1/10)
  let f (F : MonicDegK K n) := ∏ P∈irredSuppK F.val,freqWeight (δ*n) ξ P.natDegree
  let r (F : MonicDegK K n) := ∏ P∈irredSuppK (F.val+h),freqWeight n t P.natDegree
  let L (F : MonicDegK K n) :=
    if IsCoprime h F.val ∧ heavySmoothRegion δ n F.val then f F*r F else 0
  let R (F : MonicDegK K n) := if IsCoprime h F.val then
      (∏ P∈irredSuppK F.val,rankinFreq (δ*n) ξ P.natDegree)*r F else 0
  have w (F : MonicDegK K n) : L F ≤ g*R F := by
    by_cases hg : IsCoprime h F.val
    · by_cases hb : heavySmoothRegion δ n F.val
      · simp only [L,R,hg,hb,and_self,ite_true,rankin_phase_support]
        have H := heavy_rankin F.val hn hd hb.1 hb.2
        have f0 : 0≤f F := prod_nonneg (fun P _ => freqWeight_nonneg _ _ _)
        have r0 : 0≤r F := prod_nonneg (fun P _ => freqWeight_nonneg _ _ _)
        have he := mul_le_mul_of_nonneg_right H (mul_nonneg f0 r0)
        rw [one_mul] at he
        apply he.trans_eq
        dsimp only [g,f]
        rw [show (10:ℝ)*δ*n=10*(δ*n) by ring]
        ring
      · simp only [L,R,hg,hb,and_false,ite_true,ite_false]
        have A : 0≤∏ P∈irredSuppK F.val,rankinFreq (δ*n) ξ P.natDegree :=
          prod_nonneg (fun P _ => rankinFreq_nonneg _ _ _)
        have r0 : 0≤r F := prod_nonneg (fun P _ => freqWeight_nonneg _ _ _)
        exact mul_nonneg (by dsimp [g]; positivity) (mul_nonneg A r0)
    · simp [L,R,hg]
  have S := sum_le_sum (s:=Finset.univ) (fun F _ => w F)
  rw [←mul_sum] at S
  change (∑ F,L F)/q^n ≤ g*freqRHS K n zF zY h
  apply (div_le_div_of_nonneg_right S (by dsimp [q]; positivity)).trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (actual_twisted_frequency hn hd hd1 hh h0 hadm ξ t)
    (by dsimp [g]; positivity)

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.actual_twisted_frequency
#print axioms SuperPolyChar2.Part63.S86CaseTwo.actual_heavy_frequency
