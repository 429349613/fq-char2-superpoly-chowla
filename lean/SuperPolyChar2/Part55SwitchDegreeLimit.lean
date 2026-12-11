import SuperPolyChar2.Part55SwitchDegreeIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # True integral limit of the switched reciprocal-degree kernel -/
namespace SuperPolyChar2.Part55SwitchDegreeLimit

open Finset Filter MeasureTheory
open Part55SwitchTriple Part55SwitchDegreeIntegral
open scoped Classical Topology Interval
set_option maxHeartbeats 1500000
set_option maxRecDepth 1500

noncomputable def switchIntegral (Z Y : ℝ) : ℝ :=
  ∫ t in Z..1-2*Y, switchedKernel Y t

private theorem kernel_measurable (Y : ℝ) : Measurable (switchedKernel Y) := by
  unfold switchedKernel
  fun_prop

private theorem kernel_abs_bound {Z Y t : ℝ} (Zp : 0<Z)
    (Ylo : 1/4≤Y) (tlo : Z/2≤t) (thi : t≤1-2*Y) :
    ‖switchedKernel Y t‖ ≤ Real.log 4/(Z/4) := by
  have yp : 0<Y := by linarith
  have tp : 0<t := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg yp tp thi)]
  unfold switchedKernel
  have a0 : 1≤(1-t-Y)/Y := (le_div_iff₀ yp).mpr (by linarith)
  have a4 : (1-t-Y)/Y≤4 := (div_le_iff₀ yp).mpr (by linarith)
  have L := Real.log_le_log (zero_lt_one.trans_le a0) a4
  have P : 0<t*(1-t) := mul_pos tp (by linarith)
  have D : Z/4≤t*(1-t) := by
    have k : (Z/2)*(1/2)≤t*(1-t) :=
      mul_le_mul tlo (show (1:ℝ)/2≤1-t by linarith) (by norm_num) tp.le
    nlinarith only [k]
  have log4 : 0≤Real.log 4 := Real.log_nonneg (by norm_num)
  exact (div_le_div_of_nonneg_right L P.le).trans
    (div_le_div_of_nonneg_left log4 (by positivity) D)

theorem switch_integral_continuity (zs ys : ℕ→ℝ) {Z Y : ℝ}
    (zt : Tendsto zs atTop (𝓝 Z)) (yt : Tendsto ys atTop (𝓝 Y))
    (Zp : 0<Z) (Ylo : 1/4<Y) (Zhi : Z<1-2*Y) :
    Tendsto (fun n => switchIntegral (zs n) (ys n)) atTop (𝓝 (switchIntegral Z Y)) := by
  let len (n : ℕ) := 1-2*ys n-zs n
  let len0 := 1-2*Y-Z
  let t (n : ℕ) (x : ℝ) := zs n+len n*x
  let t0 (x : ℝ) := Z+len0*x
  have lenT : Tendsto len atTop (𝓝 len0) :=
    (tendsto_const_nhds.sub (yt.const_mul 2)).sub zt
  have long : ∀ᶠ n in atTop, 0≤len n :=
    lenT.eventually_const_le (by dsimp [len0]; linarith)
  have hY : ∀ᶠ n in atTop,(1/4:ℝ)≤ys n := yt.eventually_const_le Ylo
  have hZ : ∀ᶠ n in atTop,Z/2≤zs n := zt.eventually_const_le (by linarith)
  let g (n : ℕ) (x : ℝ) := switchedKernel (ys n) (t n x)
  let g0 (x : ℝ) := switchedKernel Y (t0 x)
  have D : Tendsto (fun n=> ∫ x in (0:ℝ)..1,g n x) atTop (𝓝 (∫ x in (0:ℝ)..1,g0 x)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ:=volume) (fun _=>Real.log 4/(Z/4))
    · apply Eventually.of_forall
      intro n
      have m : Measurable (t n) := by unfold t; fun_prop
      exact ((kernel_measurable _).comp m).aestronglyMeasurable
    · filter_upwards [long,hY,hZ] with n ln yn zn
      apply Eventually.of_forall
      intro x hx
      rw [Set.uIoc_of_le (by norm_num)] at hx
      have low : Z/2≤t n x := zn.trans (le_add_of_nonneg_right (mul_nonneg ln hx.1.le))
      have top : t n x≤1-2*ys n := by
        have L := mul_le_mul_of_nonneg_left hx.2 ln
        dsimp [t,len] at *
        linarith
      exact kernel_abs_bound Zp yn low top
    · exact intervalIntegrable_const
    · apply Eventually.of_forall
      intro x hx
      rw [Set.uIoc_of_le (by norm_num)] at hx
      have lp : 0<len0 := by dsimp [len0]; linarith
      have tl : 0<t0 x := by dsimp [t0]; nlinarith [mul_nonneg lp.le hx.1.le]
      have th : t0 x≤1-2*Y := by
        have H := mul_le_mul_of_nonneg_left hx.2 lp.le
        dsimp [t0,len0] at *; linarith
      have yp : 0<Y := by linarith
      have tt : Tendsto (fun n=>t n x) atTop (𝓝 (t0 x)) :=
        zt.add (lenT.mul_const x)
      have ra : Tendsto (fun n=>(1-t n x-ys n)/ys n) atTop (𝓝 ((1-t0 x-Y)/Y)) :=
        ((tendsto_const_nhds.sub tt).sub yt).div yt yp.ne'
      have val : 0<(1-t0 x-Y)/Y := div_pos (by linarith) yp
      have den : Tendsto (fun n=>t n x*(1-t n x)) atTop (𝓝 (t0 x*(1-t0 x))) :=
        tt.mul (tendsto_const_nhds.sub tt)
      exact (ra.log val.ne').div den (mul_ne_zero tl.ne' (by linarith))
  have eq (Z Y : ℝ) :
      (1-2*Y-Z)*(∫ x in (0:ℝ)..1,switchedKernel Y (Z+(1-2*Y-Z)*x)) =
        switchIntegral Z Y := by
    have e : Z+(1-2*Y-Z)=1-2*Y := by ring
    simpa only [smul_eq_mul,mul_zero,add_zero,mul_one,e,switchIntegral] using
      (intervalIntegral.smul_integral_comp_add_mul (a:=0) (b:=1)
        (switchedKernel Y) (1-2*Y-Z) Z)
  have H := lenT.mul D
  rw [show len0*(∫ x in (0:ℝ)..1,g0 x)=switchIntegral Z Y from eq Z Y] at H
  exact H.congr' (Eventually.of_forall (fun n=> eq (zs n) (ys n)))

/-- The reciprocal-degree sum converges to the true switching integral;
the shrinking boundaries are the literal degree windows, not hand
chosen bins. -/
theorem inverse_degree_mass_tendsto (z y : ℕ→ℕ) {Z Y : ℝ}
    (zt : Tendsto (fun n : ℕ=>(z n:ℝ)/n) atTop (𝓝 Z))
    (yt : Tendsto (fun n : ℕ=>(y n:ℝ)/n) atTop (𝓝 Y))
    (Zp : 0<Z) (Ylo : 1/3<Y) (Zhi : Z<1-2*Y) :
    Tendsto (fun n : ℕ=>inverseDegreeMass n (z n) (y n))
      atTop (𝓝 (switchIntegral Z Y)) := by
  let Zs (n : ℕ) := (z n:ℝ)/n
  let Ys (n : ℕ) := (y n:ℝ)/n
  have IT := switch_integral_continuity Zs Ys zt yt Zp (by linarith) Zhi
  have a : ∀ᶠ n in atTop,Z/2≤Zs n := zt.eventually_const_le (by linarith)
  have b : ∀ᶠ n in atTop,(1/3:ℝ)<Ys n := (tendsto_order.mp yt).1 _ Ylo
  have c : ∀ᶠ n in atTop,Zs n≤1-2*Ys n := by
    have U : Tendsto (fun n=>1-2*Ys n-Zs n) atTop (𝓝 (1-2*Y-Z)) :=
      (tendsto_const_nhds.sub (yt.const_mul 2)).sub zt
    exact (U.eventually_const_le (show 0<1-2*Y-Z by linarith)).mono (fun n h=>sub_nonneg.mp h)
  have ev : ∀ᶠ n in atTop,
      0<n ∧ 0<z n ∧ z n≤y n ∧ n<3*y n ∧ n≤4*y n ∧ z n+2*y n≤n := by
    filter_upwards [eventually_ge_atTop 1,a,b,c] with n n1 lo yl top
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have z0 : (0:ℝ)<z n := by
      apply (div_pos_iff_of_pos_right np).mp
      change 0<Zs n
      linarith
    have zy : (z n:ℝ)≤y n := by
      have h : Zs n≤Ys n := by linarith
      exact le_of_mul_le_mul_right ((div_le_div_iff₀ np np).mp h) np
    have yy : (n:ℝ)<3*(y n:ℝ) := by
      have LL := (lt_div_iff₀ np).mp yl
      linarith
    have zz : (z n:ℝ)+2*(y n:ℝ)≤n := by
      have LL : ((z n:ℝ)+2*(y n:ℝ))/n≤1 := by
        rw [add_div,mul_div_assoc]
        change Zs n+2*Ys n≤1
        linarith
      have := (div_le_iff₀ np).mp LL
      linarith
    refine ⟨by omega,by exact_mod_cast z0,by exact_mod_cast zy,by exact_mod_cast yy,?_ ,by exact_mod_cast zz⟩
    have NY : n<3*y n := by exact_mod_cast yy
    omega
  let E (n : ℕ) := inverseDegreeMass n (z n) (y n) - switchIntegral (Zs n) (Ys n)
  let C := Real.log 4/(Z/4) + 16/Z
  have e0 : Tendsto E atTop (𝓝 0) := by
    have V : Tendsto (fun n : ℕ=>C/(n:ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
    apply squeeze_zero' _ _ V
    · filter_upwards [ev] with n ⟨np,zp,zy,y3,y4,nz⟩
      have br := inverse_degree_mass_integral_bracket zp zy y3 y4 nz
      have endEq : (((n-2*y n:ℕ):ℝ)/n)=1-2*Ys n := by
        dsimp [Ys]
        rw [Nat.cast_sub (show 2*y n≤n by omega),Nat.cast_mul,Nat.cast_ofNat]
        have nr : (n:ℝ)≠0 := by exact_mod_cast np.ne'
        field_simp
      have B := br.1
      rw [endEq] at B
      exact sub_nonneg.mpr B
    · filter_upwards [ev,a,b,c] with n Hv zlow ylow zhigh
      obtain ⟨np,zp,zy,y3,y4,nz⟩ := Hv
      have nr : (0:ℝ)<n := by exact_mod_cast np
      have br := inverse_degree_mass_integral_bracket zp zy y3 y4 nz
      have endEq : (((n-2*y n:ℕ):ℝ)/n)=1-2*Ys n := by
        dsimp [Ys]
        rw [Nat.cast_sub (show 2*y n≤n by omega),Nat.cast_mul,Nat.cast_ofNat]
        field_simp [nr.ne']
      have kk := kernel_abs_bound Zp (show (1/4:ℝ)≤Ys n by linarith) zlow zhigh
      have M : switchedKernel (Ys n) (Zs n) ≤ Real.log 4/(Z/4) :=
        (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using kk)
      have zyL : (Z/2)*n≤z n := (le_div_iff₀ nr).mp zlow
      have yyL : (1/4:ℝ)*n≤y n := (le_div_iff₀ nr).mp (show (1/4:ℝ)≤Ys n by linarith)
      have mulL : ((Z/2)*n)*((1/4:ℝ)*n)≤(z n:ℝ)*y n :=
        mul_le_mul zyL yyL (by positivity) (Nat.cast_nonneg _)
      have er : 2*(n:ℝ)/((z n:ℝ)*y n) ≤ (16/Z)/(n:ℝ) := by
        have zyr : 0<(z n:ℝ)*y n := by
          apply mul_pos
          · exact_mod_cast zp
          · exact_mod_cast (show 0<y n by omega)
        calc _ ≤ 2*(n:ℝ)/(((Z/2)*n)*((1/4:ℝ)*n)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) mulL
             _ = _ := by field_simp [nr.ne',Zp.ne']; ring
      have raw : E n ≤ switchedKernel (Ys n) (Zs n)/n + 2*(n:ℝ)/((z n:ℝ)*y n) := by
        rw [endEq] at br
        dsimp [E,switchIntegral,Zs,Ys]
        linarith [br.2]
      exact raw.trans ((add_le_add (div_le_div_of_nonneg_right M nr.le) er).trans_eq
        (by unfold C; rw [add_div]))
  simpa only [E,add_sub_cancel,add_zero] using IT.add e0

/-- Linear degree cutoffs are the actual natural floors, with an
error at most 1/n in their normalized locations. -/
theorem nat_floor_ratio (c d : ℕ) (dp : 0<d) :
    Tendsto (fun n : ℕ=>(((c*n/d:ℕ):ℝ)/(n:ℝ))) atTop (𝓝 ((c:ℝ)/d)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  have T : Tendsto (fun n : ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) _ T
  filter_upwards [eventually_ge_atTop 1] with n hn
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have dr : (0:ℝ)<d := by exact_mod_cast dp
  have modL : 0≤((c*n%d:ℕ):ℝ) := Nat.cast_nonneg _
  have modU : ((c*n%d:ℕ):ℝ)≤d := by exact_mod_cast (Nat.mod_lt _ dp).le
  have eq : ((c*n%d:ℕ):ℝ)+(d:ℝ)*((c*n/d:ℕ):ℝ)=(c:ℝ)*(n:ℝ) := by
    exact_mod_cast Nat.mod_add_div (c*n) d
  have form : (((c*n/d:ℕ):ℝ)/(n:ℝ))-(c:ℝ)/d =
      -((c*n%d:ℕ):ℝ)/((d:ℝ)*(n:ℝ)) := by
    field_simp [dr.ne',np.ne']
    linarith only [eq]
  rw [form,abs_div,abs_neg,abs_of_nonneg modL,abs_of_pos (mul_pos dr np)]
  calc _ ≤ (d:ℝ)/((d:ℝ)*(n:ℝ)) := div_le_div_of_nonneg_right modU (by positivity)
       _ = _ := by rw [div_mul_eq_div_div,div_self dr.ne',one_div]

theorem actual_degree_cutoffs_integral :
    Tendsto (fun n : ℕ=>inverseDegreeMass n (98*n/1000) (386*n/1000))
      atTop (𝓝 (switchIntegral (98/1000) (386/1000))) := by
  exact inverse_degree_mass_tendsto _ _ (nat_floor_ratio 98 1000 (by decide))
    (nat_floor_ratio 386 1000 (by decide)) (by norm_num) (by norm_num) (by norm_num)

end SuperPolyChar2.Part55SwitchDegreeLimit

#print axioms SuperPolyChar2.Part55SwitchDegreeLimit.switch_integral_continuity
#print axioms SuperPolyChar2.Part55SwitchDegreeLimit.inverse_degree_mass_tendsto
#print axioms SuperPolyChar2.Part55SwitchDegreeLimit.actual_degree_cutoffs_integral
