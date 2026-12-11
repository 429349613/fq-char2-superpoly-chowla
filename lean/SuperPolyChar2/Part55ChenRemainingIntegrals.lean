import SuperPolyChar2.Part55ChenIntegralCertificate
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The remaining actual Chen profile integrals -/
namespace SuperPolyChar2.Part55ChenRemainingIntegrals
open Finset Set MeasureTheory Part55ChenThreshold Part55ChenIntegralCertificate
open scoped BigOperators
set_option maxRecDepth 4096
noncomputable section

section Coefficients

variable (R : Type*) [Field R]

def width : R := 1287/980
def base : R := 1+width R
def logSum (r : R) (n : ℕ) : R :=
  2*∑ j ∈ range n, r^(2*j+1)/((2*j+1:ℕ):R)

def logCoef (i : ℕ) : R :=
  if i=0 then logSum R ((base R-1)/(base R+1)) 10
  else if i=18 then -(width R/base R)^18/(1-width R/base R)
  else -(width R/base R)^i/(i:R)

def geoCoef (p : R) (j : ℕ) : R := (width R/p)^j/p

def lowerMoment : R :=
  ∑ j ∈ range 12, geoCoef R (base R+2) j*
    (2/((j+1:ℕ):R) + width R *
      ∑ k ∈ range 16, ∑ i ∈ range 19,
        (2*geoCoef R (base R+1) k)*logCoef R i /
          (((j+1:ℕ):R)*((j+k+i+2:ℕ):R)))

def rationalF : R := (2*logSum R (1/2) 12+width R*lowerMoment R)/(4+width R)
end Coefficients

/-- Kernel-evaluated rational arithmetic: no external evaluator. -/
theorem rational_f_check :
    (561037523480768974995915:ℝ)/1000000000000000000000000 ≤ rationalF ℝ := by
  have h : (561037523480768974995915:ℚ)/1000000000000000000000000 ≤ rationalF ℚ := by
    decide +kernel
  -- Both sides are built from the same rational expression.
  have H : (((561037523480768974995915:ℚ)/1000000000000000000000000):ℝ) ≤
      (rationalF ℚ : ℝ) := by exact_mod_cast h
  have hw : (width ℚ : ℝ) = width ℝ := by norm_num [width]
  have hbase : (base ℚ : ℝ) = base ℝ := by unfold base; push_cast [hw]; rfl
  have hlog (r : ℚ) (n : ℕ) : (logSum ℚ r n : ℝ) = logSum ℝ (r:ℝ) n := by
    unfold logSum
    push_cast
    rfl
  have hg (p : ℚ) (j : ℕ) : (geoCoef ℚ p j : ℝ) = geoCoef ℝ (p:ℝ) j := by
    unfold geoCoef
    push_cast [hw]
    rfl
  have hc (i : ℕ) : (logCoef ℚ i : ℝ) = logCoef ℝ i := by
    unfold logCoef
    split_ifs <;> push_cast [hw,hbase,hlog] <;> rfl
  have hm : (lowerMoment ℚ : ℝ) = lowerMoment ℝ := by
    unfold lowerMoment
    push_cast [hw,hbase,hg,hc]
    rfl
  have hf : (rationalF ℚ : ℝ) = rationalF ℝ := by
    unfold rationalF
    push_cast [hw,hlog,hm]
    rfl
  simpa only [hf,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using H

/-- Odd atanh series supplies an actual lower real logarithm bound. -/
theorem logSum_le_log {p : ℝ} (hp : 1≤p) (n : ℕ) :
    logSum ℝ ((p-1)/(p+1)) n ≤ Real.log p := by
  let r : ℝ := (p-1)/(p+1)
  have r0 : 0≤r := by dsimp [r]; positivity
  have r1 : r<1 := by dsimp [r]; rw [div_lt_iff₀ (by positivity)]; linarith
  have eq : (1+r)/(1-r)=p := by
    dsimp [r]
    field_simp
    ring
  have e := Real.sum_range_le_log_div r0 r1 n
  rw [eq] at e
  have he : logSum ℝ r n = 2*∑ i ∈ range n, r^(2*i+1)/((2:ℝ)*(i:ℝ)+1) := by
    unfold logSum
    push_cast
    rfl
  change logSum ℝ r n ≤ _
  rw [he]
  linarith

def geoPoly (p : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range m, geoCoef ℝ p j*x^j

theorem geoPoly_nonneg {p x : ℝ} (hp : 0<p) (hx : 0≤x) (m : ℕ) :
    0≤geoPoly p m x := by
  unfold geoPoly geoCoef width
  positivity

theorem geoPoly_le_inv {p x : ℝ} (hp : 0<p) (hx : 0≤x)
    (hden : 0<p-width ℝ*x) (m : ℕ) :
    geoPoly p m x ≤ (p-width ℝ*x)⁻¹ := by
  have e : geoPoly p m x=(∑ j ∈ range m, ((width ℝ/p)*x)^j)/p := by
    unfold geoPoly geoCoef
    rw [sum_div]
    apply sum_congr rfl
    intro j _
    rw [mul_pow]
    ring
  have d : 0<1-(width ℝ/p)*x := by
    have h : (1-(width ℝ/p)*x)*p=p-width ℝ*x := by field_simp
    by_contra! hn
    have hm := mul_nonpos_of_nonpos_of_nonneg hn hp.le
    rw [h] at hm
    exact not_le_of_gt hden hm
  have ge : 0≤((width ℝ/p)*x)^m := by unfold width; positivity
  have id : geoPoly p m x*(p-width ℝ*x)=1-((width ℝ/p)*x)^m := by
    rw [e,show p-width ℝ*x = p*(1-(width ℝ/p)*x) by field_simp,← mul_assoc,
      div_mul_cancel₀ _ hp.ne',geom_sum_mul_neg]
  rw [← one_div,le_div_iff₀ hden,id]
  linarith


/-- Reverse and normalize an interval with positive width. -/
theorem reverse_affine_integral (f : ℝ → ℝ) {p q w : ℝ} (hw : w ≠ 0) :
    (∫ t in p..q, f ((q-t)/w)) = w*(∫ x in (0:ℝ)..(q-p)/w, f x) := by
  rw [intervalIntegral.integral_comp_sub_left (f:=fun u => f (u/w)),
    sub_self,intervalIntegral.integral_comp_div f hw,zero_div,smul_eq_mul]

def logPoly (x : ℝ) : ℝ := ∑ i ∈ range 19, logCoef ℝ i*x^i

def approxH (x : ℝ) : ℝ := 2*geoPoly (base ℝ+1) 16 x*logPoly x

def exactH (x : ℝ) : ℝ :=
  2*Real.log (base ℝ-width ℝ*x)/(base ℝ+1-width ℝ*x)

def nearJ (u : ℝ) : ℝ := 2+width ℝ*(∫ v in u..1, approxH v)

def exactJ (u : ℝ) : ℝ := 2+width ℝ*(∫ v in u..1, exactH v)

theorem logPoly_le {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    logPoly x ≤ Real.log (base ℝ-width ℝ*x) := by
  let r := width ℝ/base ℝ
  have r0 : 0≤r := by norm_num [r,width,base]
  have r1 : r<1 := by norm_num [r,width,base]
  have rx0 : 0≤r*x := mul_nonneg r0 hx.1
  have rx1 : r*x≤r := by simpa using mul_le_mul_of_nonneg_left hx.2 r0
  have d : 0 < 1-r*x := by linarith
  have hlog := Real.abs_log_sub_add_sum_range_le (x:=r*x) (by rw [abs_of_nonneg rx0]; exact rx1.trans_lt r1) 17
  rw [abs_of_nonneg rx0] at hlog
  have err : (r*x)^(17+1)/(1-r*x) ≤ (r^18/(1-r))*x^18 := by
    rw [show 17+1=18 by decide, mul_pow]
    calc
      _ ≤ (r^18*x^18)/(1-r) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      _ = _ := by ring
  have e : logPoly x =
      logSum ℝ ((base ℝ-1)/(base ℝ+1)) 10 -
        (∑ i ∈ range 17, (r*x)^(i+1)/((i:ℝ)+1)) -
        (r^18/(1-r))*x^18 := by
    unfold logPoly
    rw [show 19=18+1 by decide,sum_range_succ,show 18=17+1 by decide,sum_range_succ']
    have H : (∑ i ∈ range 17, logCoef ℝ (i+1)*x^(i+1)) =
        -(∑ i ∈ range 17, (r*x)^(i+1)/((i:ℝ)+1)) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i hi
      have i18 : i+1 ≠ 18 := by have := mem_range.mp hi; omega
      simp only [logCoef,Nat.succ_ne_zero,ite_false,i18,Nat.cast_add,Nat.cast_one]
      rw [show width ℝ/base ℝ=r by rfl,mul_pow]
      ring
    rw [H]
    simp only [logCoef,ite_true,pow_zero,mul_one,show (18:ℕ) ≠ 0 by decide,ite_false]
    dsimp only [r]
    ring
  have fac : base ℝ-width ℝ*x = base ℝ*(1-r*x) := by
    dsimp [r]
    have nz : base ℝ ≠ 0 := by norm_num [base,width]
    field_simp
  rw [fac,Real.log_mul (show base ℝ ≠ 0 by norm_num [base,width]) d.ne']
  have C := logSum_le_log (p:=base ℝ) (by norm_num [base,width]) 10
  rw [e]
  have W := (abs_le.mp (hlog.trans err)).1
  linarith only [C,W]

theorem approxH_le {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    approxH x ≤ exactH x := by
  have dh : 0<base ℝ+1-width ℝ*x := by unfold base width; linarith [hx.2]
  have hh : 1≤base ℝ-width ℝ*x := by unfold base width; linarith [hx.2]
  have dg := geoPoly_le_inv (p:=base ℝ+1) (by norm_num [base,width]) hx.1 dh 16
  have dn := geoPoly_nonneg (p:=base ℝ+1) (by norm_num [base,width]) hx.1 16
  unfold approxH exactH
  calc
    _ ≤ 2*geoPoly (base ℝ+1) 16 x*Real.log (base ℝ-width ℝ*x) :=
      mul_le_mul_of_nonneg_left (logPoly_le hx) (by positivity)
    _ ≤ 2*(base ℝ+1-width ℝ*x)⁻¹*Real.log (base ℝ-width ℝ*x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dg (by norm_num)) (Real.log_nonneg hh)
    _ = _ := by ring

theorem approxH_cont : Continuous approxH := by unfold approxH geoPoly logPoly; fun_prop

theorem exactH_cont : ContinuousOn exactH (Icc (0:ℝ) 1) := by
  unfold exactH
  apply ContinuousOn.div
  · apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.log (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
    intro x hx
    change base ℝ-width ℝ*x ≠ 0
    have : 0<base ℝ-width ℝ*x := by unfold base width; linarith [hx.2]
    exact this.ne'
  · exact continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
  · intro x hx
    change base ℝ+1-width ℝ*x ≠ 0
    have : 0<base ℝ+1-width ℝ*x := by unfold base width; linarith [hx.2]
    exact this.ne'

theorem nearJ_le_exactJ {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    nearJ u ≤ exactJ u := by
  have hi : IntervalIntegrable exactH volume u 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu.2]
    exact exactH_cont.mono (Icc_subset_Icc_left hu.1)
  have he := intervalIntegral.integral_mono_on hu.2 (approxH_cont.intervalIntegrable _ _) hi
    (fun _ hx => approxH_le (Icc_subset_Icc_left hu.1 hx))
  unfold nearJ exactJ
  exact add_le_add_right (mul_le_mul_of_nonneg_left he (by norm_num [width] : 0 ≤ width ℝ)) 2

theorem exactJ_ge_two {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 2 ≤ exactJ u := by
  have pos (x : ℝ) (hx : x ∈ Icc u 1) : 0 ≤ exactH x := by
    have hL : 1≤base ℝ-width ℝ*x := by unfold base width; linarith [hx.2]
    have hD : 0<base ℝ+1-width ℝ*x := by unfold base width; linarith [hx.2]
    unfold exactH
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hL)) hD.le
  unfold exactJ
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num [width])
    (intervalIntegral.integral_nonneg hu.2 pos))


/-- Closed power-moment formula on the two-level triangular integration
region, with a proof by elementary integration, not by evaluation. -/
theorem complement_moment (j d : ℕ) (hd : 0<d) :
    (∫ u in (0:ℝ)..1, u^j*(1-u^d)/(d:ℝ)) =
      1/(((j+1:ℕ):ℝ)*((j+d+1:ℕ):ℝ)) := by
  have conv (x : ℝ) : x^j*(1-x^d)/(d:ℝ) = (x^j-x^(j+d))/(d:ℝ) := by rw [pow_add]; ring
  simp_rw [conv]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (f:=fun x : ℝ => x^j) (g:=fun x : ℝ => x^(j+d))
    ((continuous_id.pow j).intervalIntegrable _ _) ((continuous_id.pow (j+d)).intervalIntegrable _ _),
    integral_pow, integral_pow]
  norm_num [Nat.cast_add]
  have dn : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp; ring

def hCoef (k i : ℕ) : ℝ := (2*geoCoef ℝ (base ℝ+1) k)*logCoef ℝ i

theorem approxH_eq (v : ℝ) :
    approxH v = ∑ k ∈ range 16, ∑ i ∈ range 19, hCoef k i*v^(k+i) := by
  unfold approxH geoPoly logPoly
  rw [show (2:ℝ)*(∑ j ∈ range 16, geoCoef ℝ (base ℝ+1) j*v^j) =
    ∑ j ∈ range 16, 2*(geoCoef ℝ (base ℝ+1) j*v^j) by rw [mul_sum],sum_mul]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [pow_add]
  unfold hCoef
  ring

theorem nearJ_eq (u : ℝ) :
    nearJ u = 2+width ℝ*∑ k ∈ range 16, ∑ i ∈ range 19,
      hCoef k i*((1-u^(k+i+1))/((k+i+1:ℕ):ℝ)) := by
  unfold nearJ
  simp_rw [approxH_eq]
  have ic (k i : ℕ) : Continuous (fun v : ℝ => hCoef k i*v^(k+i)) := by fun_prop
  have cj (k : ℕ) : Continuous (fun v : ℝ => ∑ i ∈ range 19,hCoef k i*v^(k+i)) := by fun_prop
  rw [intervalIntegral.integral_finsetSum (fun k _ => (cj k).intervalIntegrable _ _)]
  apply congrArg (fun v : ℝ => 2+width ℝ*v)
  apply sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_finsetSum (fun i _ => (ic k i).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul,integral_pow]
  norm_num [Nat.cast_add]

set_option maxHeartbeats 1500000 in
theorem lowerMoment_integral :
    (∫ u in (0:ℝ)..1, geoPoly (base ℝ+2) 12 u*nearJ u)=lowerMoment ℝ := by
  have E (u : ℝ) : geoPoly (base ℝ+2) 12 u*nearJ u =
      ∑ j ∈ range 12, geoCoef ℝ (base ℝ+2) j*
        (2*u^j+width ℝ*∑ k ∈ range 16, ∑ i ∈ range 19,
          hCoef k i*(u^j*(1-u^(k+i+1))/((k+i+1:ℕ):ℝ))) := by
    rw [nearJ_eq,geoPoly,sum_mul]
    apply sum_congr rfl
    intro j _
    have es : u^j*(∑ k ∈ range 16, ∑ i ∈ range 19,
        hCoef k i*((1-u^(k+i+1))/((k+i+1:ℕ):ℝ))) =
        ∑ k ∈ range 16, ∑ i ∈ range 19,
          hCoef k i*(u^j*(1-u^(k+i+1))/((k+i+1:ℕ):ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    calc
      _ = geoCoef ℝ (base ℝ+2) j*(2*u^j+width ℝ*(u^j*(∑ k ∈ range 16, ∑ i ∈ range 19,
        hCoef k i*((1-u^(k+i+1))/((k+i+1:ℕ):ℝ))))) := by ring
      _ = _ := by rw [es]
  rw [show (fun u : ℝ => geoPoly (base ℝ+2) 12 u*nearJ u) = _ from funext E]
  have contH (j k i : ℕ) : Continuous (fun u : ℝ =>
      hCoef k i*(u^j*(1-u^(k+i+1))/((k+i+1:ℕ):ℝ))) := by fun_prop
  have contK (j k : ℕ) : Continuous (fun u : ℝ =>
      ∑ i ∈ range 19, hCoef k i*(u^j*(1-u^(k+i+1))/((k+i+1:ℕ):ℝ))) := by fun_prop
  have contJ (j : ℕ) : Continuous (fun u : ℝ => ∑ k ∈ range 16, ∑ i ∈ range 19,
      hCoef k i*(u^j*(1-u^(k+i+1))/((k+i+1:ℕ):ℝ))) := by fun_prop
  have contA (j : ℕ) : Continuous (fun u : ℝ => geoCoef ℝ (base ℝ+2) j*
      (2*u^j+width ℝ*∑ k ∈ range 16, ∑ i ∈ range 19,
        hCoef k i*(u^j*(1-u^(k+i+1))/((k+i+1:ℕ):ℝ)))) := by fun_prop
  rw [intervalIntegral.integral_finsetSum (fun j _ => (contA j).intervalIntegrable _ _)]
  unfold lowerMoment
  apply sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (f:=fun u : ℝ => 2*u^j)
    (g:=fun u : ℝ => width ℝ*∑ k ∈ range 16, ∑ i ∈ range 19,
      hCoef k i*(u^j*(1-u^(k+i+1))/((k+i+1:ℕ):ℝ)))
    ((continuous_const.mul (continuous_id.pow j)).intervalIntegrable _ _)
    ((continuous_const.mul (contJ j)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_pow,
    intervalIntegral.integral_finsetSum (fun k _ => (contK j k).intervalIntegrable _ _)]
  have E0 : (2:ℝ)*((1^(j+1)-0^(j+1))/((j:ℝ)+1))=2/((j+1:ℕ):ℝ) := by
    norm_num [Nat.cast_add]
    ring
  rw [E0]
  apply congrArg (fun v : ℝ => geoCoef ℝ (base ℝ+2) j*(2/((j+1:ℕ):ℝ)+width ℝ*v))
  apply sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_finsetSum (fun i _ => (contH j k i).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul, complement_moment j (k+i+1) (by omega)]
  unfold hCoef
  rw [show j+(k+i+1)+1=j+k+i+2 by omega]
  ring

theorem exactH_affine (u : ℝ) :
    (∫ t in (3:ℝ)..(3+width ℝ*(1-u)), 2*Real.log (t-2)/(t-1)) =
      width ℝ*(∫ v in u..1, exactH v) := by
  have w : width ℝ ≠ 0 := by norm_num [width]
  let d := (3:ℝ)+width ℝ
  have E (t : ℝ) : 2*Real.log (t-2)/(t-1)=exactH ((d-t)/width ℝ) := by
    unfold exactH base
    have vv : width ℝ*((d-t)/width ℝ)=d-t := by field_simp
    rw [vv]
    have e1 : 1+width ℝ-(d-t)=t-2 := by dsimp [d]; ring
    have e2 : 1+width ℝ+1-(d-t)=t-1 := by dsimp [d]; ring
    rw [e1,e2]
  simp_rw [E]
  rw [intervalIntegral.integral_comp_sub_left (f:=fun v => exactH (v/width ℝ)),
    intervalIntegral.integral_comp_div exactH w]
  rw [show (d-(3+width ℝ*(1-u)))/width ℝ=u by dsimp only [d]; field_simp;ring,
    show (d-3)/width ℝ=1 by dsimp only [d]; field_simp;ring, smul_eq_mul]

theorem normalizedF_ge_three {s : ℝ} (hs : 3≤s) :
    normalizedF s = (2+∫ t in (3:ℝ)..s, 2*Real.log (t-2)/(t-1))/s := by
  unfold normalizedF
  by_cases h : s=3
  · subst s
    simp
  · rw [ite_eq_right (show ¬s≤3 from fun hle => h (le_antisymm hle hs))]

theorem exact_f_affine :
    normalizedf (level/z0) =
    (2*Real.log 3+width ℝ*(∫ u in (0:ℝ)..1, exactJ u/(base ℝ+2-width ℝ*u)))/(4+width ℝ) := by
  have s_eq : level/z0=4+width ℝ := by norm_num [level,z0,width]
  have w : width ℝ ≠ 0 := by norm_num [width]
  let d : ℝ := 4+width ℝ
  let f (u : ℝ) := exactJ u/(base ℝ+2-width ℝ*u)
  have E : (∫ t in (4:ℝ)..d, normalizedF (t-1)) =
      ∫ t in (4:ℝ)..d, f ((d-t)/width ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (show (4:ℝ)≤d by norm_num [d,width])] at ht
    change normalizedF (t-1) = f ((d-t)/width ℝ)
    rw [normalizedF_ge_three (by linarith [ht.1])]
    dsimp [f,exactJ]
    have E : 3+width ℝ*(1-(d-t)/width ℝ)=t-1 := by
      dsimp only [d]
      field_simp
      ring
    rw [← exactH_affine,E]
    have den : base ℝ+2-width ℝ*((d-t)/width ℝ)=t-1 := by
      dsimp only [d,base]
      field_simp
      ring
    rw [den]
  unfold normalizedf
  rw [s_eq,E,reverse_affine_integral f w,show (d-4)/width ℝ=1 by dsimp [d]; field_simp;ring]


set_option maxHeartbeats 1500000 in
/-- The actual remaining lower-profile bound, with the two nested
integrals certified by a positive polynomial comparison. -/
theorem f_lower_at_script_endpoint :
    (561037523480768974995915:ℝ)/1000000000000000000000000 ≤ normalizedf (level/z0) := by
  have ep (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : 0<base ℝ+2-width ℝ*u := by
    unfold base
    have w0 : 0 ≤ width ℝ := by norm_num [width]
    nlinarith only [mul_nonneg w0 (show 0 ≤ 1-u by linarith [hu.2])]
  have hpt (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      geoPoly (base ℝ+2) 12 u*nearJ u ≤ exactJ u/(base ℝ+2-width ℝ*u) := by
    have bp : 0<base ℝ+2 := by norm_num [base,width]
    have gn := geoPoly_nonneg bp hu.1 12
    have gl := geoPoly_le_inv bp hu.1 (ep u hu) 12
    have jn := exactJ_ge_two hu
    calc
      _ ≤ geoPoly (base ℝ+2) 12 u*exactJ u :=
        mul_le_mul_of_nonneg_left (nearJ_le_exactJ hu) gn
      _ ≤ (base ℝ+2-width ℝ*u)⁻¹*exactJ u :=
        mul_le_mul_of_nonneg_right gl (by linarith)
      _ = _ := by ring
  have hj : ContinuousOn exactJ (Icc (0:ℝ) 1) := by
    unfold exactJ
    apply continuousOn_const.add
    apply continuousOn_const.mul
    have ei : IntegrableOn exactH (uIcc (0:ℝ) 1) volume := by
      rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]
      exact exactH_cont.integrableOn_Icc
    have hh := intervalIntegral.continuousOn_primitive_interval_left ei
    rwa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hh
  have c1 : IntervalIntegrable (fun u : ℝ => exactJ u/(base ℝ+2-width ℝ*u)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    exact hj.div ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn)
      (fun u hu => (ep u hu).ne')
  have H : nearJ = fun u => 2+width ℝ*∑ k ∈ range 16, ∑ i ∈ range 19,
      hCoef k i*((1-u^(k+i+1))/((k+i+1:ℕ):ℝ)) := funext nearJ_eq
  have c0 : IntervalIntegrable (fun u : ℝ => geoPoly (base ℝ+2) 12 u*nearJ u) volume 0 1 := by
    apply Continuous.intervalIntegrable
    rw [H]
    unfold geoPoly
    fun_prop
  have bound := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1) c0 c1 hpt
  rw [lowerMoment_integral] at bound
  have L : logSum ℝ (1/2) 12 ≤ Real.log 3 := by
    have h := logSum_le_log (by norm_num : (1:ℝ)≤3) 12
    norm_num at h
    exact h
  rw [exact_f_affine]
  refine rational_f_check.trans ?_
  unfold rationalF
  apply div_le_div_of_nonneg_right _ (by norm_num [width])
  exact add_le_add (mul_le_mul_of_nonneg_left L (by norm_num))
    (mul_le_mul_of_nonneg_left bound (by norm_num [width]))


/-- The point where the upper sieve profile changes to 2/s. -/
def middleCut : ℝ := level-3*z0

def middleIntegrand (t : ℝ) : ℝ := normalizedF ((level-t)/z0)/(2*t)

/-- Exact analytic evaluation of the right-hand part of the middle
integral, where the delay-equation correction has disappeared. -/
theorem middle_tail_exact :
    (∫ t in middleCut..y0, middleIntegrand t) =
      (z0/level)*Real.log ((y0/middleCut)*((level-middleCut)/(level-y0))) := by
  have hord : middleCut ≤ y0 := by norm_num [middleCut,level,y0,z0]
  have zpos : 0<z0 := by norm_num [z0]
  have dpos : 0<level := by norm_num [level]
  have cpos : 0<middleCut := by norm_num [middleCut,level,z0]
  have ypos : 0<y0 := by norm_num [y0]
  have cypos : 0<level-y0 := by norm_num [level,y0]
  have ccpos : 0<level-middleCut := by norm_num [middleCut,level,z0]
  have S (t : ℝ) (ht : t ∈ Icc middleCut y0) :
      middleIntegrand t=(z0/level)*(t⁻¹+(level-t)⁻¹) := by
    have t0 : 0<t := cpos.trans_le ht.1
    have t1 : 0<level-t := by linarith [ht.2]
    have s3 : (level-t)/z0≤3 := by
      rw [div_le_iff₀ zpos]
      unfold middleCut at ht
      linarith [ht.1]
    unfold middleIntegrand normalizedF
    rw [ite_eq_left s3]
    field_simp [t0.ne',t1.ne',zpos.ne',dpos.ne']
    ring
  rw [intervalIntegral.integral_congr (fun t ht =>
    S t (uIcc_of_le hord ▸ ht)),intervalIntegral.integral_const_mul]
  have i1 : IntervalIntegrable (fun t : ℝ => t⁻¹) volume middleCut y0 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hord]
    exact continuousOn_id.inv₀ (fun t ht => (cpos.trans_le ht.1).ne')
  have i2 : IntervalIntegrable (fun t : ℝ => (level-t)⁻¹) volume middleCut y0 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hord]
    exact (continuousOn_const.sub continuousOn_id).inv₀
      (fun t ht => show level-t ≠ 0 by linarith [ht.2])
  rw [intervalIntegral.integral_add i1 i2,integral_inv_of_pos cpos ypos,
    intervalIntegral.integral_comp_sub_left (f:=fun x : ℝ => x⁻¹),
    integral_inv_of_pos cypos ccpos,
    Real.log_mul (div_ne_zero ypos.ne' cpos.ne') (div_ne_zero ccpos.ne' cypos.ne')]


/-- A rational upper logarithm enclosure, with an explicit geometric
tail for the atanh series. -/
def logUpper (p : ℝ) (n : ℕ) : ℝ :=
  let r := (p-1)/(p+1)
  logSum ℝ r n + 2*r^(2*n+1)/(1-r^2)

theorem log_le_logUpper {p : ℝ} (hp : 1≤p) (n : ℕ) :
    Real.log p ≤ logUpper p n := by
  let r : ℝ := (p-1)/(p+1)
  have r0 : 0≤r := by dsimp [r]; positivity
  have r1 : r<1 := by dsimp [r]; rw [div_lt_iff₀ (by positivity)]; linarith
  have eq : (1+r)/(1-r)=p := by dsimp [r]; field_simp; ring
  have e := Real.log_div_le_sum_range_add r0 r1 n
  rw [eq] at e
  have he : logSum ℝ r n = 2*∑ i ∈ range n, r^(2*i+1)/((2:ℝ)*(i:ℝ)+1) := by
    unfold logSum
    push_cast
    rfl
  change _ ≤ logSum ℝ r n + 2*r^(2*n+1)/(1-r^2)
  rw [he,mul_div_assoc]
  linarith only [e]

/-- The right-hand middle integral is itself numerically certified;
only the left nested profile segment is still needed. -/
theorem middle_tail_upper :
    (∫ t in middleCut..y0, middleIntegrand t) ≤ (247068867:ℝ)/1000000000 := by
  rw [middle_tail_exact]
  have ht : 1 ≤ (y0/middleCut)*((level-middleCut)/(level-y0)) := by
    norm_num [middleCut,level,z0,y0]
  refine (mul_le_mul_of_nonneg_left (log_le_logUpper ht 12)
    (by norm_num [z0,level])).trans ?_
  norm_num [z0,level,y0,middleCut,logUpper,logSum,sum_range_succ]

/-- The remaining left segment, after the same affine change as the
lower-profile proof and a two-term partial fraction. -/
theorem middle_head_exact :
    (∫ t in z0..middleCut, middleIntegrand t) =
      (middleCut-z0)/(2*level) *
        ∫ u in (0:ℝ)..1, exactJ u*((base ℝ+2-width ℝ*u)⁻¹+(1+width ℝ*u)⁻¹) := by
  let d := middleCut-z0
  have d0 : 0<d := by norm_num [d,middleCut,level,z0]
  have dw : d=width ℝ*z0 := by norm_num [d,middleCut,level,z0,width]
  have di : (∫ t in z0..middleCut, middleIntegrand t) =
      d*(∫ u in (0:ℝ)..1,middleIntegrand (d*u+z0)) := by
    have E := intervalIntegral.smul_integral_comp_mul_add middleIntegrand
      (a:=(0:ℝ)) (b:=1) d z0
    simpa only [smul_eq_mul,mul_zero,zero_add,mul_one,
      show d+z0=middleCut by dsimp [d];ring] using E.symm
  rw [di]
  have eq : (∫ u in (0:ℝ)..1,middleIntegrand (d*u+z0)) =
      ∫ u in (0:ℝ)..1, (1/(2*level))*exactJ u*
        ((base ℝ+2-width ℝ*u)⁻¹+(1+width ℝ*u)⁻¹) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hu
    change middleIntegrand (d*u+z0) = _
    have e : (level-(d*u+z0))/z0=3+width ℝ*(1-u) := by
      rw [dw]
      norm_num [level,z0,width]
      ring
    have s : 3≤3+width ℝ*(1-u) := by
      have hp : 0≤width ℝ:=by norm_num [width]
      linarith [mul_nonneg hp (by linarith [hu.2] : 0≤1-u)]
    unfold middleIntegrand
    rw [e,normalizedF_ge_three s,exactH_affine]
    have hs : 0 < 3+width ℝ*(1-u) := by linarith
    have hu' : 0 < 1+width ℝ*u := by
      have hp : 0≤width ℝ:=by norm_num [width]
      linarith [mul_nonneg hp hu.1]
    have er : 3+width ℝ*(1-u)=base ℝ+2-width ℝ*u := by unfold base; ring
    dsimp only
    rw [← er, dw]
    unfold exactJ
    have zpos : 0<z0 := by norm_num [z0]
    have tev : width ℝ*z0*u+z0 = z0*(1+width ℝ*u) := by ring
    have lev : level = z0*((3+width ℝ*(1-u))+(1+width ℝ*u)) := by
      norm_num [z0,level,width]
      ring
    rw [tev,lev]
    field_simp [hs.ne',hu'.ne',zpos.ne',
      show 3+width ℝ*(1-u)+(1+width ℝ*u) ≠ 0 from (add_pos hs hu').ne']
    ring
  have Eq2 : (∫ u in (0:ℝ)..1, (1/(2*level))*exactJ u*
      ((base ℝ+2-width ℝ*u)⁻¹+(1+width ℝ*u)⁻¹)) =
      (1/(2*level))*(∫ u in (0:ℝ)..1, exactJ u*
        ((base ℝ+2-width ℝ*u)⁻¹+(1+width ℝ*u)⁻¹)) := by
    simp only [mul_assoc,intervalIntegral.integral_const_mul]
  rw [eq,Eq2]
  dsimp [d]
  ring

/-- The upper bound for the middle model is the only real enclosure
still needed in the threshold module. -/
theorem endpoints_of_middle
    (hM : middleModel normalizedF ≤
      (494929345600682420288507:ℝ)/1000000000000000000000000) :
    AnalyticEndpoints normalizedf normalizedF :=
  endpoints_of_lower_middle f_lower_at_script_endpoint hM


/-- A shaped positive remainder for geometrically expanding
1/(p-width*x), retaining x^m rather than replacing it by 1. -/
def geoPolyUpper (p : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  geoPoly p m x + ((width ℝ/p)^m/(p-width ℝ))*x^m

theorem inv_le_geoPolyUpper {p x : ℝ} (hp : 0<p-width ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) (m : ℕ) :
    (p-width ℝ*x)⁻¹ ≤ geoPolyUpper p m x := by
  have w0 : 0≤width ℝ := by norm_num [width]
  have p0 : 0<p := by linarith
  have dd : p-width ℝ ≤ p-width ℝ*x := by
    nlinarith only [mul_nonneg w0 (show 0≤1-x by linarith [hx.2])]
  have gd := hp.trans_le dd
  let r := width ℝ/p
  have ee : geoPoly p m x=(∑ j ∈ range m,(r*x)^j)/p := by
    unfold geoPoly geoCoef
    rw [sum_div]
    apply sum_congr rfl
    intro j _
    dsimp only [r]
    rw [mul_pow]
    ring
  have eg : geoPoly p m x*(p-width ℝ*x)=1-(r*x)^m := by
    rw [ee,show p-width ℝ*x=p*(1-r*x) by dsimp [r];field_simp,← mul_assoc,
      div_mul_cancel₀ _ p0.ne',geom_sum_mul_neg]
  have diff : (p-width ℝ*x)⁻¹ - geoPoly p m x =
      (r*x)^m/(p-width ℝ*x) := by
    apply (eq_div_iff gd.ne').mpr
    rw [sub_mul,inv_mul_cancel₀ gd.ne',eg]
    ring
  unfold geoPolyUpper
  have e : (r*x)^m/(p-width ℝ*x) ≤ (r^m/(p-width ℝ))*x^m := by
    rw [mul_pow,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg (div_nonneg w0 p0.le) _) (pow_nonneg hx.1 _)) hp dd
  linarith only [diff,e]

def logPolyUpper (x : ℝ) : ℝ :=
  logUpper (base ℝ) 10 -
    (∑ i ∈ range 17, ((width ℝ/base ℝ)*x)^(i+1)/((i:ℝ)+1)) +
      ((width ℝ/base ℝ)^18/(1-width ℝ/base ℝ))*x^18

theorem log_le_logPolyUpper {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Real.log (base ℝ-width ℝ*x) ≤ logPolyUpper x := by
  let r := width ℝ/base ℝ
  have r0 : 0≤r := by norm_num [r,width,base]
  have r1 : r<1 := by norm_num [r,width,base]
  have rx0 : 0≤r*x := mul_nonneg r0 hx.1
  have rx1 : r*x≤r := by simpa using mul_le_mul_of_nonneg_left hx.2 r0
  have d : 0 < 1-r*x := by linarith
  have hlog := Real.abs_log_sub_add_sum_range_le (x:=r*x)
    (by rw [abs_of_nonneg rx0]; exact rx1.trans_lt r1) 17
  rw [abs_of_nonneg rx0] at hlog
  have err : (r*x)^(17+1)/(1-r*x) ≤ (r^18/(1-r))*x^18 := by
    rw [show 17+1=18 by decide, mul_pow]
    calc
      _ ≤ (r^18*x^18)/(1-r) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      _ = _ := by ring
  have fac : base ℝ-width ℝ*x = base ℝ*(1-r*x) := by
    dsimp [r]
    have nz : base ℝ ≠ 0 := by norm_num [base,width]
    field_simp
  rw [fac,Real.log_mul (show base ℝ ≠ 0 by norm_num [base,width]) d.ne']
  have C := log_le_logUpper (p:=base ℝ) (by norm_num [base,width]) 10
  change _ ≤ logUpper (base ℝ) 10 -
    (∑ i ∈ range 17, (r*x)^(i+1)/((i:ℝ)+1)) + (r^18/(1-r))*x^18
  have W := (abs_le.mp (hlog.trans err)).2
  linarith only [C,W]

def upperH (x : ℝ) : ℝ := 2*geoPolyUpper (base ℝ+1) 16 x*logPolyUpper x

def upperJ (u : ℝ) : ℝ := 2+width ℝ*(∫ v in u..1, upperH v)

theorem exactH_le_upperH {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    exactH x ≤ upperH x := by
  have hh : 1≤base ℝ-width ℝ*x := by unfold base width; linarith [hx.2]
  have hd : 0<base ℝ+1-width ℝ*x := by linarith
  have gl := inv_le_geoPolyUpper (p:=base ℝ+1) (by unfold base; linarith) hx 16
  have lp := log_le_logPolyUpper hx
  unfold exactH upperH
  calc
    _ = 2*(base ℝ+1-width ℝ*x)⁻¹*Real.log (base ℝ-width ℝ*x) := by ring
    _ ≤ 2*(base ℝ+1-width ℝ*x)⁻¹*logPolyUpper x :=
      mul_le_mul_of_nonneg_left lp (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left gl (by norm_num))
      ((Real.log_nonneg hh).trans lp)

theorem upperH_cont : Continuous upperH := by unfold upperH geoPolyUpper geoPoly logPolyUpper; fun_prop

theorem exactJ_le_upperJ {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    exactJ u ≤ upperJ u := by
  have hi : IntervalIntegrable exactH volume u 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu.2]
    exact exactH_cont.mono (Icc_subset_Icc_left hu.1)
  have he := intervalIntegral.integral_mono_on hu.2 hi (upperH_cont.intervalIntegrable _ _)
    (fun _ hx => exactH_le_upperH (Icc_subset_Icc_left hu.1 hx))
  unfold exactJ upperJ
  exact add_le_add_right (mul_le_mul_of_nonneg_left he (by norm_num [width] : 0 ≤ width ℝ)) 2

theorem beta_moment (i j : ℕ) :
    (∫ x in (0:ℝ)..1, x^i*(1-x)^j) =
      ((i.factorial:ℝ)*(j.factorial:ℝ))/((i+j+1).factorial:ℝ) := by
  induction j generalizing i with
  | zero =>
    simp only [pow_zero,mul_one, integral_pow]
    rw [Nat.add_zero, Nat.factorial_succ]
    norm_num
    field_simp [show (i.factorial:ℝ) ≠ 0 by positivity]
  | succ j ih =>
    have e (x : ℝ) : x^i*(1-x)^(j+1) =
        x^i*(1-x)^j-x^(i+1)*(1-x)^j := by rw [pow_succ (1-x),pow_succ x]; ring
    simp_rw [e]
    have cont (a : ℕ) : Continuous (fun x : ℝ => x^a*(1-x)^j) := by fun_prop
    rw [intervalIntegral.integral_sub ((cont i).intervalIntegrable _ _) ((cont (i+1)).intervalIntegrable _ _),
      ih i, ih (i+1)]
    rw [show i+(j+1)+1=(i+j+1)+1 by omega,show i+1+j+1=(i+j+1)+1 by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,Nat.cast_one]
    field_simp
    ring


section UpperCoefficients
variable (R : Type*) [Field R]

def upperGeoCoef (p : R) (m j : ℕ) : R :=
  if j=m then (width R/p)^m/(p-width R) else geoCoef R p j

def logTail (r : R) (n : ℕ) : R := 2*r^(2*n+1)/(1-r^2)

def upperLogCoef (i : ℕ) : R :=
  if i=0 then
    logSum R ((base R-1)/(base R+1)) 10 + logTail R ((base R-1)/(base R+1)) 10
  else if i=18 then (width R/base R)^18/(1-width R/base R)
  else -(width R/base R)^i/(i:R)

def powerMoment (rev : Bool) (j d : ℕ) : R :=
  if rev then ((d.factorial:R)*(j.factorial:R))/((d+j+1).factorial:R)
  else 1/((j+d+1:ℕ):R)

def upperMoment (p : R) (rev : Bool) : R :=
  ∑ j ∈ range 21, upperGeoCoef R p 20 j*
    (2/((j+1:ℕ):R) + width R *
      ∑ k ∈ range 17, ∑ i ∈ range 19,
        (2*upperGeoCoef R (base R+1) 16 k)*upperLogCoef R i *
          ((1/((j+1:ℕ):R)-powerMoment R rev j (k+i+1))/((k+i+1:ℕ):R)))

def rationalMiddleHead : R :=
  ((1287/10000:R)/(2*(5207/10000:R)))*
    (upperMoment R (base R+2) false+upperMoment R (base R) true)

end UpperCoefficients

set_option maxHeartbeats 1500000 in
theorem rational_middle_head_check : rationalMiddleHead ℝ ≤ (247850:ℝ)/1000000 := by
  have h : rationalMiddleHead ℚ ≤ (247850:ℚ)/1000000 := by decide +kernel
  have H : (rationalMiddleHead ℚ : ℝ) ≤ (((247850:ℚ)/1000000):ℝ) := by exact_mod_cast h
  have hw : (width ℚ : ℝ) = width ℝ := by norm_num [width]
  have hb : (base ℚ : ℝ) = base ℝ := by unfold base; push_cast [hw]; rfl
  have lg (r : ℚ) (n : ℕ) : (logSum ℚ r n:ℝ)=logSum ℝ r n := by
    unfold logSum; push_cast; rfl
  have lt (r : ℚ) (n : ℕ) : (logTail ℚ r n:ℝ)=logTail ℝ r n := by
    unfold logTail; push_cast; rfl
  have hg (p : ℚ) (m j : ℕ) : (upperGeoCoef ℚ p m j:ℝ)=upperGeoCoef ℝ p m j := by
    unfold upperGeoCoef geoCoef
    split_ifs <;> push_cast [hw] <;> rfl
  have hl (i : ℕ) : (upperLogCoef ℚ i:ℝ)=upperLogCoef ℝ i := by
    unfold upperLogCoef
    split_ifs <;> push_cast [hw,hb,lg,lt] <;> rfl
  have hf (r : Bool) (i j : ℕ) : (powerMoment ℚ r i j:ℝ)=powerMoment ℝ r i j := by
    unfold powerMoment
    split_ifs <;> push_cast <;> rfl
  have hm (p : ℚ) (r : Bool) : (upperMoment ℚ p r:ℝ)=upperMoment ℝ p r := by
    unfold upperMoment
    push_cast [hw,hb,hg,hl,hf]
    rfl
  unfold rationalMiddleHead at H ⊢
  push_cast [hm,hb] at H
  exact H

theorem geom_upper_eval (p : ℝ) (m : ℕ) (x : ℝ) :
    geoPolyUpper p m x = ∑ j ∈ range (m+1), upperGeoCoef ℝ p m j*x^j := by
  rw [sum_range_succ]
  unfold geoPolyUpper geoPoly
  simp only [upperGeoCoef,ite_true]
  congr 1
  apply sum_congr rfl
  intro j hj
  simp [ne_of_lt (mem_range.mp hj)]

theorem log_upper_eval (x : ℝ) :
    logPolyUpper x=∑ i ∈ range 19, upperLogCoef ℝ i*x^i := by
  let r := width ℝ/base ℝ
  rw [show 19=18+1 by decide,sum_range_succ,show 18=17+1 by decide,sum_range_succ']
  have H : (∑ i ∈ range 17, upperLogCoef ℝ (i+1)*x^(i+1)) =
      -(∑ i ∈ range 17, (r*x)^(i+1)/((i:ℝ)+1)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have i18 : i+1 ≠ 18 := by have := mem_range.mp hi; omega
    simp only [upperLogCoef,Nat.succ_ne_zero,ite_false,i18,Nat.cast_add,Nat.cast_one]
    rw [show width ℝ/base ℝ=r by rfl,mul_pow]
    ring
  rw [H]
  simp only [upperLogCoef,ite_true,pow_zero,mul_one,show (18:ℕ) ≠ 0 by decide,ite_false]
  unfold logPolyUpper logUpper logTail
  dsimp only [r]
  ring

def uCoef (k i : ℕ) : ℝ := (2*upperGeoCoef ℝ (base ℝ+1) 16 k)*upperLogCoef ℝ i

theorem upperJ_eq (u : ℝ) :
    upperJ u = 2+width ℝ*∑ k ∈ range 17, ∑ i ∈ range 19,
      uCoef k i*((1-u^(k+i+1))/((k+i+1:ℕ):ℝ)) := by
  have hh (v : ℝ) : upperH v = ∑ k ∈ range 17, ∑ i ∈ range 19, uCoef k i*v^(k+i) := by
    unfold upperH
    rw [geom_upper_eval,log_upper_eval]
    rw [show (2:ℝ)*(∑ j ∈ range 17, upperGeoCoef ℝ (base ℝ+1) 16 j*v^j) =
      ∑ j ∈ range 17, 2*(upperGeoCoef ℝ (base ℝ+1) 16 j*v^j) by rw [mul_sum],sum_mul]
    apply sum_congr rfl
    intro k _
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_add]
    unfold uCoef
    ring
  unfold upperJ
  simp_rw [hh]
  have ic (k i : ℕ) : Continuous (fun v : ℝ => uCoef k i*v^(k+i)) := by fun_prop
  have cj (k : ℕ) : Continuous (fun v : ℝ => ∑ i ∈ range 19,uCoef k i*v^(k+i)) := by fun_prop
  rw [intervalIntegral.integral_finsetSum (fun k _ => (cj k).intervalIntegrable _ _)]
  apply congrArg (fun v : ℝ => 2+width ℝ*v)
  apply sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_finsetSum (fun i _ => (ic k i).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul,integral_pow]
  norm_num [Nat.cast_add]


def tilt (rev : Bool) (x : ℝ) : ℝ := if rev then 1-x else x

theorem powerMoment_eq (rev : Bool) (j d : ℕ) :
    (∫ x in (0:ℝ)..1, (tilt rev x)^j*x^d) = powerMoment ℝ rev j d := by
  cases rev
  · simp only [tilt,Bool.false_eq_true,ite_false,powerMoment,← pow_add,integral_pow]
    norm_num
  · simp only [tilt,ite_true,powerMoment]
    simpa only [mul_comm] using beta_moment d j


theorem powerMoment_zero (rev : Bool) (j : ℕ) :
    powerMoment ℝ rev j 0 = 1/((j+1:ℕ):ℝ) := by
  cases rev
  · simp [powerMoment]
  · simp only [powerMoment,ite_true,Nat.factorial_zero,Nat.cast_one,one_mul,Nat.zero_add,
      Nat.factorial_succ,Nat.cast_mul]
    field_simp [show (j.factorial:ℝ) ≠ 0 by positivity]

theorem upper_complement_moment (rev : Bool) (j d : ℕ) :
    (∫ x in (0:ℝ)..1, (tilt rev x)^j*(1-x^d)/(d:ℝ)) =
      (1/((j+1:ℕ):ℝ)-powerMoment ℝ rev j d)/(d:ℝ) := by
  have C : Continuous (tilt rev) := by cases rev <;> unfold tilt <;> simp <;> fun_prop
  have eq (x : ℝ) :
      (tilt rev x)^j*(1-x^d)/(d:ℝ) =
        ((tilt rev x)^j*x^0-(tilt rev x)^j*x^d)/(d:ℝ) := by simp only [pow_zero]; ring
  simp_rw [eq]
  have cc (a : ℕ) : IntervalIntegrable (fun x : ℝ => (tilt rev x)^j*x^a) volume 0 1 :=
    ((C.pow j).mul (continuous_id.pow a)).intervalIntegrable _ _
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub (cc 0) (cc d),
    powerMoment_eq,powerMoment_eq]
  rw [powerMoment_zero]

set_option maxHeartbeats 1500000 in
theorem upperMoment_integral (p : ℝ) (rev : Bool) :
    (∫ u in (0:ℝ)..1, geoPolyUpper p 20 (tilt rev u)*upperJ u)=upperMoment ℝ p rev := by
  let c (j : ℕ) := upperGeoCoef ℝ p 20 j
  have E (u : ℝ) : geoPolyUpper p 20 (tilt rev u)*upperJ u =
      ∑ j ∈ range 21, c j*
        (2*(tilt rev u)^j+width ℝ*∑ k ∈ range 17, ∑ i ∈ range 19,
          uCoef k i*((tilt rev u)^j*(1-u^(k+i+1))/((k+i+1:ℕ):ℝ))) := by
    rw [upperJ_eq,geom_upper_eval,sum_mul]
    apply sum_congr rfl
    intro j _
    let U := (tilt rev u)^j
    have es : U*(∑ k ∈ range 17, ∑ i ∈ range 19,
        uCoef k i*((1-u^(k+i+1))/((k+i+1:ℕ):ℝ))) =
        ∑ k ∈ range 17, ∑ i ∈ range 19,
          uCoef k i*(U*(1-u^(k+i+1))/((k+i+1:ℕ):ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    change c j*U*(2+width ℝ*_) = c j*(2*U+width ℝ*_)
    calc
      _ = c j*(2*U+width ℝ*(U*(∑ k ∈ range 17, ∑ i ∈ range 19,
        uCoef k i*((1-u^(k+i+1))/((k+i+1:ℕ):ℝ))))) := by ring
      _ = _ := by rw [es]
  rw [show (fun u : ℝ => geoPolyUpper p 20 (tilt rev u)*upperJ u) = _ from funext E]
  have C : Continuous (tilt rev) := by cases rev <;> unfold tilt <;> simp <;> fun_prop
  have contH (j k i : ℕ) : Continuous (fun u : ℝ =>
      uCoef k i*((tilt rev u)^j*(1-u^(k+i+1))/((k+i+1:ℕ):ℝ))) := by fun_prop
  have contK (j k : ℕ) : Continuous (fun u : ℝ =>
      ∑ i ∈ range 19,uCoef k i*((tilt rev u)^j*(1-u^(k+i+1))/((k+i+1:ℕ):ℝ))) := by fun_prop
  have contJ (j : ℕ) : Continuous (fun u : ℝ => ∑ k ∈ range 17, ∑ i ∈ range 19,
      uCoef k i*((tilt rev u)^j*(1-u^(k+i+1))/((k+i+1:ℕ):ℝ))) := by fun_prop
  have contA (j : ℕ) : Continuous (fun u : ℝ => c j*
      (2*(tilt rev u)^j+width ℝ*∑ k ∈ range 17, ∑ i ∈ range 19,
        uCoef k i*((tilt rev u)^j*(1-u^(k+i+1))/((k+i+1:ℕ):ℝ)))) := by fun_prop
  rw [intervalIntegral.integral_finsetSum (fun j _ => (contA j).intervalIntegrable _ _)]
  unfold upperMoment
  apply sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (f:=fun u : ℝ => 2*(tilt rev u)^j)
    (g:=fun u : ℝ => width ℝ*∑ k ∈ range 17, ∑ i ∈ range 19,
      uCoef k i*((tilt rev u)^j*(1-u^(k+i+1))/((k+i+1:ℕ):ℝ)))
    ((continuous_const.mul (C.pow j)).intervalIntegrable _ _)
    ((continuous_const.mul (contJ j)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun k _ => (contK j k).intervalIntegrable _ _)]
  have p0 : (∫ u in (0:ℝ)..1,(tilt rev u)^j)=1/((j+1:ℕ):ℝ) := by
    have h := powerMoment_eq rev j 0
    simpa only [pow_zero,mul_one,powerMoment_zero] using h
  rw [p0,show (2:ℝ)*(1/((j+1:ℕ):ℝ))=2/((j+1:ℕ):ℝ) by ring]
  change c j*_ = c j*_
  apply congrArg (fun v : ℝ => c j*(2/((j+1:ℕ):ℝ)+width ℝ*v))
  apply sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_finsetSum (fun i _ => (contH j k i).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul,upper_complement_moment]
  unfold uCoef
  ring


theorem exactJ_cont_on : ContinuousOn exactJ (Icc (0:ℝ) 1) := by
  unfold exactJ
  apply continuousOn_const.add
  apply continuousOn_const.mul
  have ei : IntegrableOn exactH (uIcc (0:ℝ) 1) volume := by
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    exact exactH_cont.integrableOn_Icc
  have hh := intervalIntegral.continuousOn_primitive_interval_left ei
  rwa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hh

set_option maxHeartbeats 1500000 in
theorem middle_head_upper :
    (∫ t in z0..middleCut,middleIntegrand t) ≤ (247850:ℝ)/1000000 := by
  let F (u : ℝ) := base ℝ+2-width ℝ*u
  let G (u : ℝ) := 1+width ℝ*u
  let U (u : ℝ) := geoPolyUpper (base ℝ+2) 20 u
  let V (u : ℝ) := geoPolyUpper (base ℝ) 20 (1-u)
  have w0 : 0≤width ℝ := by norm_num [width]
  have fpos (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0<F x := by
    dsimp [F,base]
    nlinarith only [mul_nonneg w0 (show 0≤1-x by linarith [hx.2])]
  have gpos (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0<G x := by
    dsimp [G]
    linarith only [mul_nonneg w0 hx.1]
  have point (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      exactJ x*((F x)⁻¹+(G x)⁻¹) ≤ (U x+V x)*upperJ x := by
    have hx' : 1-x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have q1 : (F x)⁻¹ ≤ U x :=
      inv_le_geoPolyUpper (by unfold base; linarith) hx 20
    have q2 := inv_le_geoPolyUpper (p:=base ℝ) (by unfold base; linarith) hx' 20
    have f2 : base ℝ-width ℝ*(1-x)=G x := by unfold base G; ring
    rw [f2] at q2
    have j0 : 0≤upperJ x := by linarith only [exactJ_ge_two hx,exactJ_le_upperJ hx]
    have fs : 0≤(F x)⁻¹+(G x)⁻¹ :=
      add_nonneg (inv_nonneg.mpr (fpos x hx).le) (inv_nonneg.mpr (gpos x hx).le)
    calc
      _ ≤ upperJ x*((F x)⁻¹+(G x)⁻¹) := mul_le_mul_of_nonneg_right (exactJ_le_upperJ hx) fs
      _ ≤ upperJ x*(U x+V x) := mul_le_mul_of_nonneg_left (add_le_add q1 q2) j0
      _ = _ := mul_comm _ _
  have i1 : IntervalIntegrable (fun x : ℝ => exactJ x*((F x)⁻¹+(G x)⁻¹)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    have f : Continuous F := by unfold F; fun_prop
    have g : Continuous G := by unfold G; fun_prop
    exact exactJ_cont_on.mul ((f.continuousOn.inv₀ (fun x hx => (fpos x hx).ne')).add
      (g.continuousOn.inv₀ (fun x hx => (gpos x hx).ne')))
  have cU : Continuous U := by unfold U geoPolyUpper geoPoly; fun_prop
  have cV : Continuous V := by unfold V geoPolyUpper geoPoly; fun_prop
  have JU : Continuous upperJ := by
    have e : upperJ = fun u => 2+width ℝ*∑ k ∈ range 17, ∑ i ∈ range 19,
        uCoef k i*((1-u^(k+i+1))/((k+i+1:ℕ):ℝ)) := funext upperJ_eq
    rw [e]
    fun_prop
  have hI : (∫ x in (0:ℝ)..1,exactJ x*((F x)⁻¹+(G x)⁻¹)) ≤
      ∫ x in (0:ℝ)..1,(U x+V x)*upperJ x :=
    intervalIntegral.integral_mono_on (by norm_num) i1
      (((cU.add cV).mul JU).intervalIntegrable 0 1) point
  have Ee (x : ℝ) : (U x+V x)*upperJ x=U x*upperJ x+V x*upperJ x := add_mul _ _ _
  rw [show (fun x : ℝ => (U x+V x)*upperJ x) =
    (fun x : ℝ => U x*upperJ x+V x*upperJ x) from funext Ee] at hI
  rw [intervalIntegral.integral_add (f:=fun x => U x*upperJ x) (g:=fun x => V x*upperJ x)
    ((cU.mul JU).intervalIntegrable _ _) ((cV.mul JU).intervalIntegrable _ _)] at hI
  have eu : (∫ x in (0:ℝ)..1,U x*upperJ x)=upperMoment ℝ (base ℝ+2) false := by
    simpa only [tilt,Bool.false_eq_true,ite_false,U] using upperMoment_integral (base ℝ+2) false
  have ev : (∫ x in (0:ℝ)..1,V x*upperJ x)=upperMoment ℝ (base ℝ) true := by
    simpa only [tilt,ite_true,V] using upperMoment_integral (base ℝ) true
  rw [eu,ev] at hI
  rw [middle_head_exact]
  have pref : 0≤(middleCut-z0)/(2*level) := by norm_num [middleCut,z0,level]
  exact (mul_le_mul_of_nonneg_left hI pref).trans (by
    have H := rational_middle_head_check
    unfold rationalMiddleHead at H
    rw [show (middleCut-z0)/(2*level)=(1287/10000:ℝ)/(2*(5207/10000:ℝ)) by
      norm_num [middleCut,level,z0]]
    exact H)

theorem normalizedF_cont_on : ContinuousOn normalizedF (Icc (1:ℝ) 5) := by
  let H (t : ℝ) := 2*Real.log (t-2)/(t-1)
  have hc : ContinuousOn H (Icc (3:ℝ) 5) := by
    unfold H
    exact ((continuousOn_const.mul (((continuous_id.sub continuous_const).continuousOn).log
      (fun t ht => show t-2 ≠ 0 by linarith [ht.1]))).div
      ((continuous_id.sub continuous_const).continuousOn)
      (fun t ht => show t-1 ≠ 0 by linarith [ht.1]))
  have hI : IntegrableOn H (uIcc (3:ℝ) 5) volume := by
    rw [uIcc_of_le (by norm_num : (3:ℝ)≤5)]
    exact hc.integrableOn_Icc
  have hP := intervalIntegral.continuousOn_primitive_interval hI
  rw [uIcc_of_le (by norm_num : (3:ℝ)≤5)] at hP
  have eq (s : ℝ) : normalizedF s = (2+(∫ t in (3:ℝ)..max 3 s,H t))/s := by
    unfold normalizedF H
    by_cases ht : s≤3
    · rw [ite_eq_left ht,max_eq_left ht,intervalIntegral.integral_same,add_zero]
    · rw [ite_eq_right ht,max_eq_right (le_of_not_ge ht)]
  rw [show normalizedF = _ from funext eq]
  have Hnum : ContinuousOn (fun s : ℝ => 2+(∫ t in (3:ℝ)..max 3 s,H t)) (Icc 1 5) := by
    apply continuousOn_const.add
    exact hP.comp ((continuous_const.max continuous_id).continuousOn)
      (fun s hs => ⟨le_max_left _ _,max_le (by norm_num) hs.2⟩)
  exact Hnum.div continuousOn_id (fun s hs => (zero_lt_one.trans_le hs.1).ne')

/-- Last arithmetic-independent analytic certificate: the middle
real integral is below the exact directed-rational script endpoint. -/
theorem middle_upper_at_script_endpoint :
    middleModel normalizedF ≤ (494929345600682420288507:ℝ)/1000000000000000000000000 := by
  have zc : z0≤middleCut := by norm_num [z0,middleCut,level]
  have cy : middleCut≤y0 := by norm_num [middleCut,level,y0,z0]
  have hC : ContinuousOn middleIntegrand (Icc z0 y0) := by
    have hsub : Continuous (fun t : ℝ => (level-t)/z0) := by fun_prop
    have hMap : MapsTo (fun t : ℝ => (level-t)/z0) (Icc z0 y0) (Icc (1:ℝ) 5) := by
      intro t ht
      constructor <;> norm_num [z0,level] <;> linarith [ht.1,ht.2,
        show z0=(49:ℝ)/500 by norm_num [z0],show y0=(193:ℝ)/500 by norm_num [y0]]
    have hF := normalizedF_cont_on.comp hsub.continuousOn hMap
    unfold middleIntegrand
    exact hF.div (by fun_prop)
      (fun t ht => mul_ne_zero (by norm_num) ((show 0<z0 by norm_num [z0]).trans_le ht.1).ne')
  have i₁ : IntervalIntegrable middleIntegrand volume z0 middleCut := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zc]
    exact hC.mono (Icc_subset_Icc_right cy)
  have i₂ : IntervalIntegrable middleIntegrand volume middleCut y0 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le cy]
    exact hC.mono (Icc_subset_Icc_left zc)
  change (∫ t in z0..y0,middleIntegrand t) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i₂]
  exact (add_le_add middle_head_upper middle_tail_upper).trans (by norm_num)

theorem chen_analytic_endpoints_certified : AnalyticEndpoints normalizedf normalizedF :=
  endpoints_of_middle middle_upper_at_script_endpoint

end
end SuperPolyChar2.Part55ChenRemainingIntegrals
#print axioms SuperPolyChar2.Part55ChenRemainingIntegrals.rational_f_check
#print axioms SuperPolyChar2.Part55ChenRemainingIntegrals.logSum_le_log
#print axioms SuperPolyChar2.Part55ChenRemainingIntegrals.geoPoly_le_inv

#print axioms SuperPolyChar2.Part55ChenRemainingIntegrals.approxH_le




#print axioms SuperPolyChar2.Part55ChenRemainingIntegrals.exact_f_affine
#print axioms SuperPolyChar2.Part55ChenRemainingIntegrals.lowerMoment_integral


#print axioms SuperPolyChar2.Part55ChenRemainingIntegrals.f_lower_at_script_endpoint







#print axioms SuperPolyChar2.Part55ChenRemainingIntegrals.middle_tail_exact


#print axioms SuperPolyChar2.Part55ChenRemainingIntegrals.middle_tail_upper
#print axioms SuperPolyChar2.Part55ChenRemainingIntegrals.middle_head_exact
#print axioms SuperPolyChar2.Part55ChenRemainingIntegrals.endpoints_of_middle


#print axioms SuperPolyChar2.Part55ChenRemainingIntegrals.beta_moment



#print axioms SuperPolyChar2.Part55ChenRemainingIntegrals.rational_middle_head_check



#print axioms SuperPolyChar2.Part55ChenRemainingIntegrals.upperMoment_integral


#print axioms SuperPolyChar2.Part55ChenRemainingIntegrals.middle_upper_at_script_endpoint
#print axioms SuperPolyChar2.Part55ChenRemainingIntegrals.chen_analytic_endpoints_certified




