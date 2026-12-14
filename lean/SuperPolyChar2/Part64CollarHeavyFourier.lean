import SuperPolyChar2.Part64CollarHeavyArithmetic
import SuperPolyChar2.Part63S86CaseTwoIntegrated

/-!
# Genuine two-scale Rankin and Fourier integration for the heavy collar

The variables m and k differ from the ambient n by at most one. Both
actual Fourier cutoffs retain their own scales; the final factor
delta*m*k, rather than delta*n^2, cancels the two sieve denominators.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter MeasureTheory
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1 SuperPolyChar2.Part52LocalDensity
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S86CaseTwo
open scoped Classical Topology FourierTransform
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

omit [Fintype K] [CharP K 2] in
private theorem rankin_phase_support (F : K[X]) (x t : ℝ) :
    (∏ P ∈ irredSuppK F, rankinFreq x t P.natDegree) =
      (∏ P ∈ smoothSupport x F, Real.exp ((P.natDegree:ℝ)/(10*x))) *
        ∏ P ∈ irredSuppK F, freqWeight x t P.natDegree := by
  unfold rankinFreq smoothSupport
  rw [prod_mul_distrib,prod_filter]

set_option maxRecDepth 4096 in
theorem unequal_twisted_frequency {n m k : ℕ} {h : K[X]} {δ : ℝ}
    (hm : 0< m) (hk : 0< k) (hmN : m≤n) (Nm : n≤2*m) (hkN : k≤n)
    (hd : 0<δ) (hd1 : δ≤1) (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1)∣h) (ξ t : ℝ) :
    let zF := freqCut (δ*m) ξ
    let zY := freqCut k t
    (∑ F : MonicDegK K m, if GoodPair n h F.val then
      (∏ P∈irredSuppK F.val,rankinFreq (δ*m) ξ P.natDegree) *
        (∏ P∈irredSuppK (F.val+h),freqWeight k t P.natDegree) else 0) /
      (qK K:ℝ)^m ≤ freqRHS K n zF zY h := by
  intro zF zY
  let x := δ*(m:ℝ)
  let N := (k:ℝ)
  have hx : 0<x := by dsimp [x]; exact mul_pos hd (by exact_mod_cast hm)
  have hN : 0<N := by dsimp [N]; exact_mod_cast hk
  let f := fun P : K[X] => rankinFreq x ξ P.natDegree
  let y := fun P : K[X] => freqWeight N t P.natDegree
  have prop {P : K[X]} {z : ℕ} (hp : P∈primeBand K 2 z) : P.natDegree≤z := by
    obtain ⟨d,hd,hP⟩ := mem_biUnion.mp hp
    exact (mem_monicIrredFinsetK_iff.mp hP).2.2 ▸ (mem_Icc.mp hd).2
  have lf (P : K[X]) (hp : P∈primeBand K 2 zF) : f P ≤ 1 :=
    (rankinFreq_small hx (prop hp)).trans (by norm_num)
  have ly (P : K[X]) (hp : P∈primeBand K 2 zY) : y P ≤ 1 :=
    (freqWeight_small hN (prop hp)).trans (by norm_num)
  have cutF := (freqCut_degrees hd.le hd1 m ξ t)
  have cutY := (freqCut_degrees (δ:=δ) hd.le hd1 k ξ t)
  have fL := le_max_left (freqCut (δ*m) ξ) (freqCut m t)
  have fR := le_max_right (freqCut (δ*k) ξ) (freqCut k t)
  have cut : 1000*max zF zY≤n := by
    unfold zF zY
    omega
  have budget := (actual_relaxation_budget h hx hN ξ t).trans (by norm_num : (24:ℝ)/1000≤1/4)
  have H := unequal_frequency_bound hmN Nm h0 hadm cut f y (B:=4) (C:=2) (by norm_num) (by norm_num)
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


theorem unequal_heavy_frequency {n m k : ℕ} {h : K[X]} {δ : ℝ}
    (hm : 0< m) (hk : 0< k) (hmN : m≤n) (Nm : n≤2*m) (hkN : k≤n)
    (hd : 0<δ) (hd1 : δ≤1) (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1)∣h) (ξ t : ℝ) :
    let zF := freqCut (δ*m) ξ
    let zY := freqCut k t
    (∑ F : MonicDegK K m, if GoodPair n h F.val ∧ heavySmoothRegion δ m F.val then
      (∏ P∈irredSuppK F.val,freqWeight (δ*m) ξ P.natDegree) *
        (∏ P∈irredSuppK (F.val+h),freqWeight k t P.natDegree) else 0) /
      (qK K:ℝ)^m ≤
      (Real.exp (-(1:ℝ)/(25*δ))*Real.exp (1/10))*freqRHS K n zF zY h := by
  intro zF zY
  let q : ℝ := qK K
  let g := Real.exp (-(1:ℝ)/(25*δ))*Real.exp (1/10)
  let f (F : MonicDegK K m) := ∏ P∈irredSuppK F.val,freqWeight (δ*m) ξ P.natDegree
  let r (F : MonicDegK K m) := ∏ P∈irredSuppK (F.val+h),freqWeight k t P.natDegree
  let L (F : MonicDegK K m) :=
    if GoodPair n h F.val ∧ heavySmoothRegion δ m F.val then f F*r F else 0
  let R (F : MonicDegK K m) := if GoodPair n h F.val then
      (∏ P∈irredSuppK F.val,rankinFreq (δ*m) ξ P.natDegree)*r F else 0
  have w (F : MonicDegK K m) : L F ≤ g*R F := by
    by_cases hg : GoodPair n h F.val
    · by_cases hb : heavySmoothRegion δ m F.val
      · simp only [L,R,hg,hb,and_self,ite_true,rankin_phase_support]
        have H := heavy_rankin F.val hm hd hb.1 hb.2
        have f0 : 0≤f F := prod_nonneg (fun P _ => freqWeight_nonneg _ _ _)
        have r0 : 0≤r F := prod_nonneg (fun P _ => freqWeight_nonneg _ _ _)
        have he := mul_le_mul_of_nonneg_right H (mul_nonneg f0 r0)
        rw [one_mul] at he
        apply he.trans_eq
        dsimp only [g,f]
        rw [show (10:ℝ)*δ*m=10*(δ*m) by ring]
        ring
      · simp only [L,R,hg,hb,and_false,ite_true,ite_false]
        have A : 0≤∏ P∈irredSuppK F.val,rankinFreq (δ*m) ξ P.natDegree :=
          prod_nonneg (fun P _ => rankinFreq_nonneg _ _ _)
        have r0 : 0≤r F := prod_nonneg (fun P _ => freqWeight_nonneg _ _ _)
        exact mul_nonneg (by dsimp [g]; positivity) (mul_nonneg A r0)
    · simp [L,R,hg]
  have S := sum_le_sum (s:=Finset.univ) (fun F _ => w F)
  rw [←mul_sum] at S
  change (∑ F,L F)/q^m ≤ g*freqRHS K n zF zY h
  apply (div_le_div_of_nonneg_right S (by dsimp [q]; positivity)).trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (unequal_twisted_frequency hm hk hmN Nm hkN hd hd1 h0 hadm ξ t)
    (by dsimp [g]; positivity)

private theorem cut_ratio (x t : ℝ) :
    x/((freqCut x t:ℝ)+1) ≤ 1000*(1+|t|) := by
  apply (div_le_iff₀ (by positivity)).mpr
  have H := (div_lt_iff₀ (by positivity : (0:ℝ)<1000*(1+|t|))).mp (freqCut_next x t)
  linarith only [H]

theorem unequal_heavy_decay {n m k : ℕ} {h : K[X]} {δ : ℝ}
    (hn : 3≤n) (hmN : n-1≤ m ∧ m≤n) (hkN : n-1≤ k ∧ k≤n)
    (hd : 0<δ) (hd1 : δ≤1) (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1)∣h) (ξ t : ℝ) :
    (δ*(m:ℝ)*(k:ℝ)) *
      ((∑ F : MonicDegK K m, if GoodPair n h F.val ∧ heavySmoothRegion δ m F.val then
        (∏ P∈irredSuppK F.val,freqWeight (δ*m) ξ P.natDegree) *
          (∏ P∈irredSuppK (F.val+h),freqWeight k t P.natDegree) else 0) /
        (qK K:ℝ)^m) ≤
      freqDecayConst K * movingSingular h * Real.exp (-(3:ℝ)/(100*δ)) *
        (1+|ξ|)^(FExp+1)*(1+|t|)^(YExp+1) := by
  let u := ((freqCut (δ*m) ξ : ℕ):ℝ)+1
  let v := ((freqCut k t : ℕ):ℝ)+1
  let P := 1+|ξ|
  let Q := 1+|t|
  let σ := movingSingular h
  let C := freqConst K
  let R := Real.exp (-(1:ℝ)/(25*δ))
  let S := Real.exp (1/10:ℝ)
  have hm : 0< m := by omega
  have hk : 0< k := by omega
  have nh : 0 < (n:ℝ) := by exact_mod_cast (show 0< n by omega)
  have pu : 0<u := by dsimp [u]; positivity
  have pv : 0<v := by dsimp [v]; positivity
  have pP : 0<P := by dsimp [P]; positivity
  have pQ : 0<Q := by dsimp [Q]; positivity
  have σ0 : 0≤σ := (by norm_num : (0:ℝ)≤1/9).trans (movingSingular_ge_ninth hadm)
  have C0 : 0≤C := by unfold C freqConst Part52JointBinBound.rate; positivity
  have R0 : 0≤R := by dsimp [R]; positivity
  have S0 : 0≤S := by dsimp [S]; positivity
  have hF : δ*m/u≤1000*P := cut_ratio (δ*m) ξ
  have hY : (k:ℝ)/v≤1000*Q := cut_ratio k t
  have capm : (n:ℝ)+1≤2*m := by exact_mod_cast (show n+1≤2*m by omega)
  have capk : (n:ℝ)+1≤2*k := by exact_mod_cast (show n+1≤2*k by omega)
  have cutF : ((n:ℝ)+1)/u≤(2000/δ)*P := by
    have D := mul_le_mul_of_nonneg_left hF (show 0≤2/δ by positivity)
    have e1 : (2/δ)*(δ*m/u) = 2*m/u := by field_simp
    have e2 : (2/δ)*(1000*P) = (2000/δ)*P := by ring
    rw [e1,e2] at D
    exact (div_le_div_of_nonneg_right capm pu.le).trans D
  have cutY : ((n:ℝ)+1)/v≤2000*Q := by
    have H := mul_le_mul_of_nonneg_left hY (show (0:ℝ)≤2 by norm_num)
    have e : 2*((k:ℝ)/v)=2*k/v := by ring
    rw [e] at H
    exact (div_le_div_of_nonneg_right capk pv.le).trans
      (H.trans_eq (by ring))
  have h := unequal_heavy_frequency hm hk hmN.2 (by omega) hkN.2 hd hd1 h0 hadm ξ t
  have h' := mul_le_mul_of_nonneg_left h (show 0≤δ*(m:ℝ)*(k:ℝ) by positivity)
  apply h'.trans
  change δ*(m:ℝ)*(k:ℝ)*((R*S)*(C*σ/(u*v)*(((n:ℝ)+1)/u)^FExp*(((n:ℝ)+1)/v)^YExp)) ≤ _
  have scalar :
      (δ*m/u)*((k:ℝ)/v)*((((n:ℝ)+1)/u)^FExp)*(((n:ℝ)+1)/v)^YExp ≤
        (1000*P)*(1000*Q)*(((2000/δ)*P)^FExp)*((2000*Q)^YExp) :=
    mul_le_mul (mul_le_mul (mul_le_mul hF hY (by positivity) (by positivity))
      (pow_le_pow_left₀ (by positivity) cutF _) (by positivity) (by positivity))
      (pow_le_pow_left₀ (by positivity) cutY _) (by positivity) (by positivity)
  have Abs := heavy_rankin_absorb FExp (x:=δ⁻¹) (by positivity)
  have ER : Real.exp (-δ⁻¹/25) = R := by unfold R; congr 1; ring
  have ES : Real.exp (-3*δ⁻¹/100) = Real.exp (-(3:ℝ)/(100*δ)) := by congr 1; ring
  rw [ER,ES] at Abs
  calc
    _ = (C*σ*R*S)*((δ*m/u)*((k:ℝ)/v)*((((n:ℝ)+1)/u)^FExp)*(((n:ℝ)+1)/v)^YExp) := by
      field_simp
    _ ≤ (C*σ*R*S)*((1000*P)*(1000*Q)*(((2000/δ)*P)^FExp)*((2000*Q)^YExp)) :=
      mul_le_mul_of_nonneg_left scalar (by positivity)
    _ = (C*σ*S*(1000:ℝ)^2*(2000:ℝ)^(FExp+YExp)*P^(FExp+1)*Q^(YExp+1))*(δ⁻¹^FExp*R) := by
      rw [mul_pow,mul_pow,div_eq_mul_inv,mul_pow,pow_add (2000:ℝ),pow_succ P,pow_succ Q]
      ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left Abs (by positivity)).trans_eq
      unfold freqDecayConst C S σ P Q
      ring

theorem unequal_heavy_schwartz {n m k : ℕ} {h : K[X]} {δ : ℝ}
    (hn : 3≤n) (hmN : n-1≤ m ∧ m≤n) (hkN : n-1≤ k ∧ k≤n)
    (hd : 0<δ) (hd1 : δ≤1) (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1)∣h)
    (f g : SchwartzMap ℝ ℂ) (a b : ℝ) :
    (δ*(m:ℝ)*(k:ℝ)) *
      ((∑ F : MonicDegK K m, if GoodPair n h F.val ∧ heavySmoothRegion δ m F.val then
        ‖schwartzMu f (δ*m) a F.val‖*‖schwartzMu g k b (F.val+h)‖ else 0) /
        (qK K:ℝ)^m) ≤
      freqDecayConst K * movingSingular h * Real.exp (-(3:ℝ)/(100*δ)) *
        FourierMoment f (FExp+1) * FourierMoment g (YExp+1) := by
  let q : ℝ := qK K
  let c : ℝ := δ*(m:ℝ)*(k:ℝ)/q^m
  let E (F : MonicDegK K m) := GoodPair n h F.val ∧ heavySmoothRegion δ m F.val
  let A (F : MonicDegK K m) ξ := S86CaseTwo.spectrum f (δ*m) F.val ξ
  let B (F : MonicDegK K m) t := S86CaseTwo.spectrum g k (F.val+h) t
  let W (F : MonicDegK K m) ξ t := if E F then A F ξ*B F t else 0
  let H (ξ t : ℝ) := c*∑ F : MonicDegK K m, W F ξ t
  let ff (ξ : ℝ) := (1+|ξ|)^(FExp+1)*‖(𝓕 f : SchwartzMap ℝ ℂ) ξ‖
  let gg (t : ℝ) := (1+|t|)^(YExp+1)*‖(𝓕 g : SchwartzMap ℝ ℂ) t‖
  let M := freqDecayConst K*movingSingular h*Real.exp (-(3:ℝ)/(100*δ))
  have q0 : 0<q := by dsimp [q]; exact_mod_cast (qK_pos (K:=K))
  have c0 : 0≤c := by dsimp [c]; positivity
  have ffI : Integrable ff := schwartz_weighted_L1 (𝓕 f) _
  have ggI : Integrable gg := schwartz_weighted_L1 (𝓕 g) _
  have A0 (F : MonicDegK K m) (ξ : ℝ) : 0≤A F ξ := spectrum_nonneg _ _ _ _
  have B0 (F : MonicDegK K m) (t : ℝ) : 0≤B F t := spectrum_nonneg _ _ _ _
  have W0 (F : MonicDegK K m) (ξ t : ℝ) : 0≤W F ξ t := by
    unfold W
    split
    · exact mul_nonneg (A0 F ξ) (B0 F t)
    · exact le_rfl
  have H0 (ξ t : ℝ) : 0≤H ξ t := mul_nonneg c0 (sum_nonneg (fun F _ => W0 F ξ t))
  have P (F : MonicDegK K m) :
      (if E F then ‖schwartzMu f (δ*m) a F.val‖*‖schwartzMu g k b (F.val+h)‖ else 0)
        ≤ ∫ ξ : ℝ, ∫ t : ℝ, W F ξ t := by
    by_cases hE : E F
    · simp only [W,hE,ite_true,integral_const_mul,integral_mul_const]
      have f1 := schwartz_mobius_majorant F.prop.1 f (δ*m) a
      have g1 := schwartz_mobius_majorant hE.1.2.1 g k b
      exact mul_le_mul f1 g1 (norm_nonneg _) (integral_nonneg (A0 F))
    · simp [W,hE]
  have Wi (F : MonicDegK K m) (ξ : ℝ) : Integrable (W F ξ) := by
    by_cases hg : E F
    · simp only [W,hg,ite_true]
      exact (spectrum_integrable g k (F.val+h)).const_mul _
    · simp [W,hg]
  have Wj (F : MonicDegK K m) : Integrable (fun ξ : ℝ => ∫ t : ℝ,W F ξ t) := by
    by_cases hg : E F
    · simp only [W,hg,ite_true,integral_const_mul]
      exact (spectrum_integrable f (δ*m) F.val).mul_const _
    · simp [W,hg]
  have Csum : (∑ F : MonicDegK K m, ∫ ξ : ℝ, ∫ t : ℝ,W F ξ t) =
      ∫ ξ : ℝ, ∫ t : ℝ, ∑ F : MonicDegK K m,W F ξ t := by
    rw [←integral_finsetSum _ (fun F _ => Wj F)]
    simp_rw [integral_finsetSum _ (fun F _ => Wi F _)]
  have Hpoint (ξ t : ℝ) : H ξ t ≤ M * ff ξ * gg t := by
    have J := unequal_heavy_decay hn hmN hkN hd hd1 h0 hadm ξ t
    unfold H
    have HT :
        (∑ F : MonicDegK K m, W F ξ t) =
          (‖(𝓕 f : SchwartzMap ℝ ℂ) ξ‖*‖(𝓕 g : SchwartzMap ℝ ℂ) t‖) *
            ∑ F : MonicDegK K m, if E F then
              (∏ P∈irredSuppK F.val,freqWeight (δ*m) ξ P.natDegree) *
              (∏ P∈irredSuppK (F.val+h),freqWeight k t P.natDegree) else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro F _
      by_cases hg : E F <;> simp [W,hg,A,B,S86CaseTwo.spectrum]
      ring
    rw [HT]
    have Hn := mul_le_mul_of_nonneg_left J (mul_nonneg
      (norm_nonneg ((𝓕 f : SchwartzMap ℝ ℂ) ξ)) (norm_nonneg ((𝓕 g : SchwartzMap ℝ ℂ) t)))
    apply le_trans _ (Hn.trans_eq _)
    · dsimp only [c,q,E]
      simp only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm,le_refl]
    · unfold M ff gg
      ring
  have pointInner (ξ : ℝ) : (∫ t : ℝ,H ξ t) ≤ ∫ t : ℝ,M*ff ξ*gg t :=
    integral_mono_of_nonneg (ae_of_all _ (H0 ξ)) (ggI.const_mul _) (ae_of_all _ (Hpoint ξ))
  have ii : Integrable (fun ξ : ℝ => ∫ t : ℝ,M*ff ξ*gg t) := by
    simp_rw [integral_const_mul,mul_assoc]
    exact (ffI.mul_const _).const_mul _
  have pointOuter : (∫ ξ : ℝ, ∫ t : ℝ,H ξ t) ≤ ∫ ξ : ℝ, ∫ t : ℝ,M*ff ξ*gg t :=
    integral_mono_of_nonneg (ae_of_all _ (fun ξ => integral_nonneg (H0 ξ))) ii
      (ae_of_all _ pointInner)
  calc
    _ = c * ∑ F : MonicDegK K m,
      if E F then ‖schwartzMu f (δ*m) a F.val‖*‖schwartzMu g k b (F.val+h)‖ else 0 := by
      unfold c E; ring
    _ ≤ c*∑ F : MonicDegK K m, ∫ ξ : ℝ, ∫ t : ℝ,W F ξ t :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun F _ => P F)) c0
    _ = ∫ ξ : ℝ, ∫ t : ℝ,H ξ t := by
      rw [Csum]
      unfold H
      simp_rw [integral_const_mul]
    _ ≤ _ := pointOuter
    _ = ∫ ξ : ℝ, (M*ff ξ)*(∫ t : ℝ,gg t) := by simp_rw [integral_const_mul]
    _ = (M*(∫ t : ℝ,gg t))*(∫ ξ : ℝ,ff ξ) := by
      rw [←integral_const_mul]
      exact integral_congr_ae (ae_of_all _ (fun _ => by ring))
    _ = _ := by unfold M FourierMoment ff gg; ring

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.unequal_twisted_frequency
#print axioms SuperPolyChar2.Part64.unequal_heavy_frequency
#print axioms SuperPolyChar2.Part64.unequal_heavy_decay
#print axioms SuperPolyChar2.Part64.unequal_heavy_schwartz