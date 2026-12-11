import SuperPolyChar2.Part55ChenThreshold
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Finite interval certificate for the weighted Chen constants -/
namespace SuperPolyChar2.Part55ChenIntegralCertificate
open Finset Set MeasureTheory Part55ChenThreshold
open scoped BigOperators
noncomputable section

/-- Arbitrary mesh with pointwise lower/upper enclosures on each cell;
the endpoints need not be rational in this general theorem. -/
theorem grid_squeeze (x : ℕ → ℝ) (n : ℕ) (f lo hi : ℝ → ℝ)
    (ord : ∀ j < n, x j ≤ x (j+1))
    (int : ∀ j < n, IntervalIntegrable f volume (x j) (x (j+1)))
    (hl : ∀ j < n, ∀ t ∈ Icc (x j) (x (j+1)), lo (x j) ≤ f t)
    (hh : ∀ j < n, ∀ t ∈ Icc (x j) (x (j+1)), f t ≤ hi (x (j+1))) :
    (∑ j ∈ range n, (x (j+1)-x j)*lo (x j)) ≤ ∫ t in x 0..x n, f t ∧
    (∫ t in x 0..x n, f t) ≤ ∑ j ∈ range n, (x (j+1)-x j)*hi (x (j+1)) := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals int]
  constructor
  · apply sum_le_sum
    intro j hj
    have h := mem_range.mp hj
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      (intervalIntegral.integral_mono_on (ord j h) (intervalIntegrable_const)
        (int j h) (hl j h))
  · apply sum_le_sum
    intro j hj
    have h := mem_range.mp hj
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      (intervalIntegral.integral_mono_on (ord j h) (int j h)
        (intervalIntegrable_const) (hh j h))

/-- Uniform rational bound for the geometric-series remainder. -/
theorem geometric_error {x r : ℝ} (hx : |x| ≤ r) (hr : r < 1) (m : ℕ) :
    |1/(1-x) - ∑ j ∈ range m, x^j| ≤ r^m/(1-r) := by
  have hr0 := (abs_nonneg x).trans hx
  have hd : 0 < 1-x := by linarith [le_abs_self x]
  have h : 1/(1-x) - ∑ j ∈ range m, x^j = x^m/(1-x) := by
    apply (eq_div_iff hd.ne').mpr
    rw [sub_mul, div_mul_cancel₀ _ hd.ne', geom_sum_mul_neg]
    ring
  rw [h,abs_div,abs_pow,abs_of_pos hd]
  calc
    _ ≤ r^m/(1-x) := div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx _) hd.le
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by linarith : 0<1-r)
      (by linarith [le_abs_self x])

/-- Uniform rational bound for the logarithmic-series remainder.
The Taylor estimate is the Mathlib theorem, not an external oracle. -/
theorem logarithmic_error {x r : ℝ} (hx : |x| ≤ r) (hr : r < 1) (m : ℕ) :
    |Real.log (1-x) + ∑ j ∈ range m, x^(j+1)/((j:ℝ)+1)| ≤ r^(m+1)/(1-r) := by
  have hr0 := (abs_nonneg x).trans hx
  have hd : 0 < 1-|x| := by linarith
  have h := Real.abs_log_sub_add_sum_range_le (hx.trans_lt hr) m
  rw [add_comm]
  exact h.trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx _) hd.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by linarith : 0<1-r) (by linarith)))

def a : ℝ := 49/500
def b : ℝ := 57/250
def span : ℝ := 13/100
def c : ℝ := 193/250
def y : ℝ := 193/500

def dc (j : ℕ) : ℝ := (span/b)^j/b + (-span/c)^j/c
def lc (i : ℕ) : ℝ := -(-span/y)^(i+1)/((i:ℝ)+1)
def D (x : ℝ) : ℝ := ∑ j ∈ range 27, dc j*x^j
def L (x : ℝ) : ℝ := ∑ i ∈ range 13, lc i*x^(i+1)
def errD : ℝ := ((3/5:ℝ)^27/(1-3/5))/b + ((1/5:ℝ)^27/(1-1/5))/c
def errL : ℝ := (7/20:ℝ)^14/(1-7/20)

def moment : ℝ :=
  ∑ j ∈ range 27, ∑ i ∈ range 13, dc j*lc i/((j:ℝ)+(i:ℝ)+2)

set_option maxHeartbeats 4000000 in
theorem rational_tail_suffices :
    (2*z0/switchLevel)*span*(moment+errD+20*errL) ≤
      (66026175887315821330325:ℝ)/1000000000000000000000000 := by
  norm_num [z0,switchLevel,span,moment,dc,lc,b,c,y,errD,errL,sum_range_succ]


theorem scaled_geometric_error {p s x r : ℝ} (hp : 0<p)
    (hx : |s/p*x| ≤ r) (hr : r<1) (m : ℕ) :
    |(p-s*x)⁻¹ - ∑ j ∈ range m, (s/p)^j/p*x^j| ≤ (r^m/(1-r))/p := by
  have hx' : 0<1-s/p*x := by linarith [le_abs_self (s/p*x)]
  have hfac : p-s*x = p*(1-s/p*x) := by field_simp
  have hd : p-s*x ≠ 0 := by rw [hfac]; positivity
  have ei : (p-s*x)⁻¹ = (1/(1-s/p*x))/p := by
    rw [hfac]
    field_simp
  have es : (∑ j ∈ range m, (s/p)^j/p*x^j) = (∑ j ∈ range m, (s/p*x)^j)/p := by
    rw [sum_div]
    apply sum_congr rfl
    intro j _
    rw [mul_pow]
    ring
  rw [ei,es,← sub_div,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (geometric_error hx hr m) hp.le

def exactD (x : ℝ) : ℝ := (b-span*x)⁻¹+(c+span*x)⁻¹
def exactL (x : ℝ) : ℝ := Real.log (1+(span/y)*x)

theorem switch_D_error {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |exactD x-D x| ≤ errD := by
  have h₁ : |span/b*x| ≤ (3/5:ℝ) := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num [span,b]) hx.1)]
    norm_num [span,b] at *
    linarith [hx.2]
  have h₂ : |(-span)/c*x| ≤ (1/5:ℝ) := by
    rw [abs_of_nonpos (by unfold span c; exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) hx.1)]
    norm_num [span,c] at *
    linarith [hx.2]
  have g₁ := scaled_geometric_error (p:=b) (s:=span) (x:=x) (by norm_num [b])
    h₁ (by norm_num) 27
  have g₂ := scaled_geometric_error (p:=c) (s:=-span) (x:=x) (by norm_num [c])
    h₂ (by norm_num) 27
  have H : exactD x-D x =
      ((b-span*x)⁻¹ - ∑ j ∈ range 27, (span/b)^j/b*x^j) +
      ((c-(-span)*x)⁻¹ - ∑ j ∈ range 27, ((-span)/c)^j/c*x^j) := by
    simp only [exactD,D,dc,add_mul,sum_add_distrib,neg_mul,sub_neg_eq_add]
    ring
  rw [H]
  exact (abs_add_le ..).trans (add_le_add g₁ g₂)

theorem switch_L_error {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |exactL x-L x| ≤ errL := by
  have h : |(-span)/y*x| ≤ (7/20:ℝ) := by
    rw [abs_of_nonpos (by unfold span y; exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) hx.1)]
    norm_num [span,y] at *
    linarith [hx.2]
  have E : L x = -(∑ i ∈ range 13, ((-span)/y*x)^(i+1)/((i:ℝ)+1)) := by
    unfold L
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_pow]
    unfold lc
    ring
  rw [E,sub_neg_eq_add]
  have eq : 1 + span/y*x = 1 - (-span)/y*x := by ring
  unfold exactL
  rw [eq]
  exact logarithmic_error h (by norm_num) 13

theorem switch_poly_upper {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    exactD x*exactL x ≤ D x*L x+(errD+20*errL) := by
  have lb : 0≤span/y*x := mul_nonneg (by norm_num [span,y]) hx.1
  have ub : span/y*x ≤ 1 := by norm_num [span,y]; linarith [hx.2]
  have hl : |exactL x|≤1 := by
    unfold exactL
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hb : 0<b-span*x := by norm_num [b,span]; linarith [hx.2]
  have hc : 0<c+span*x := by norm_num [c,span]; linarith [hx.1]
  have haD : |exactD x| ≤ 13 := by
    unfold exactD
    rw [abs_of_nonneg (by positivity)]
    have t₁ : (b-span*x)⁻¹ ≤ 11 := by
      rw [← one_div,div_le_iff₀ hb]
      norm_num [b,span]
      linarith [hx.2]
    have t₂ : (c+span*x)⁻¹ ≤ 2 := by
      rw [← one_div,div_le_iff₀ hc]
      norm_num [c,span]
      linarith [hx.1]
    linarith
  have gd := switch_D_error hx
  have gl := switch_L_error hx
  have hD : |D x| ≤ 20 := by
    have E := abs_sub_comm (D x) (exactD x)
    have H := (abs_add_le (D x-exactD x) (exactD x))
    rw [sub_add_cancel,E] at H
    have small : errD ≤ 7 := by norm_num [errD,b,c]
    linarith only [H,gd,haD,small]
  have he :
      exactD x*exactL x-D x*L x =
      (exactD x-D x)*exactL x+D x*(exactL x-L x) := by ring
  have h : exactD x*exactL x-D x*L x ≤ errD+20*errL := by
    rw [he]
    refine (le_abs_self _).trans ((abs_add_le ..).trans ?_)
    rw [abs_mul,abs_mul]
    have t₁ := mul_le_mul gd hl (abs_nonneg _) (show 0≤errD by norm_num [errD,b,c])
    have t₂ := mul_le_mul hD gl (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 20)
    simpa only [mul_one] using add_le_add t₁ t₂
  linarith only [h]

theorem switch_polynomial_moment :
    (∫ x in (0:ℝ)..1, D x*L x) = moment := by
  have E (x : ℝ) : D x*L x =
      ∑ j ∈ range 27, ∑ i ∈ range 13, (dc j*lc i)*x^(j+i+1) := by
    unfold D L
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [show j+i+1=j+(i+1) by omega,pow_add]
    ring
  simp_rw [E]
  have ic (j i : ℕ) : IntervalIntegrable (fun x : ℝ => (dc j*lc i)*x^(j+i+1)) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow _)).intervalIntegrable 0 1
  have ij (j : ℕ) : IntervalIntegrable (fun x : ℝ =>
      ∑ i ∈ range 13, (dc j*lc i)*x^(j+i+1)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_finsetSum (fun j _ => ij j)]
  unfold moment
  apply sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_finsetSum (fun i _ => ic j i)]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul,integral_pow]
  norm_num [Nat.cast_add]
  ring

theorem switched_integral_at_script_endpoint : switchedModel ≤
    (66026175887315821330325:ℝ)/1000000000000000000000000 := by
  have hb : min y0 (1-2*y0) = b := by norm_num [y0,b,min_def]
  have ha : z0 = a := by norm_num [z0,a]
  have hspan : b-a=span := by norm_num [a,b,span]
  have hspan0 : (0:ℝ)<span := by norm_num [span]
  have heq : (∫ t in a..b, Real.log ((1-t-y0)/y0)/(t*(1-t))) =
      span*(∫ x in (0:ℝ)..1, exactD x*exactL x) := by
    let f := fun x : ℝ => exactD x*exactL x
    have sub1 := intervalIntegral.integral_comp_sub_left (f:=fun u : ℝ => f (u/span))
      (a:=a) (b:=b) b
    have sub2 := intervalIntegral.integral_comp_div (f:=f) (a:=(0:ℝ)) (b:=span) hspan0.ne'
    calc
      _ = ∫ t in a..b, f ((b-t)/span) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have hA : a ≤ b := by norm_num [a,b]
        rw [uIcc_of_le hA] at ht
        have t0 : 0<t := (show 0<a by norm_num [a]).trans_le ht.1
        have t1 : t<1 := ht.2.trans_lt (by norm_num [b])
        have A : b-span*((b-t)/span)=t := by field_simp; ring
        have B : c+span*((b-t)/span)=1-t := by
          have cc : c=1-b := by norm_num [c,b]
          rw [cc]
          linarith
        have C : 1+span/y*((b-t)/span)=(1-t-y0)/y0 := by
          have ye : y0=y := by norm_num [y0,y]
          rw [ye]
          field_simp [hspan0.ne',show y ≠ 0 by norm_num [y]]
          norm_num [b,y]
          ring
        dsimp [f,exactD,exactL]
        rw [A,B,C]
        field_simp [t0.ne',show 1-t ≠ 0 by linarith]
        ring
      _ = ∫ u in (0:ℝ)..span, f (u/span) := by simpa only [sub_self,hspan] using sub1
      _ = _ := by simpa only [zero_div,div_self hspan0.ne',smul_eq_mul,f] using sub2
  have hD : ContinuousOn exactD (Icc (0:ℝ) 1) := by
    have hbP (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0<b-span*x := by
      unfold b span; linarith [hx.2]
    have hcP (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0<c+span*x := by
      unfold c span; linarith [hx.1]
    unfold exactD
    apply ContinuousOn.add
    · exact ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.inv₀
        (fun x hx => (hbP x hx).ne'))
    · exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn.inv₀
        (fun x hx => (hcP x hx).ne'))
  have hL : ContinuousOn exactL (Icc (0:ℝ) 1) := by
    have hbP (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0<1+span/y*x := by
      have hp : 0 ≤ span/y := by norm_num [span,y]
      linarith [mul_nonneg hp hx.1]
    unfold exactL
    exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn.log
      (fun x hx => (hbP x hx).ne'))
  have contP : Continuous (fun x => D x*L x) := by unfold D L; fun_prop
  have ip : IntervalIntegrable (fun x => exactD x*exactL x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    exact hD.mul hL
  have iq : IntervalIntegrable (fun x : ℝ => D x*L x+(errD+20*errL)) volume 0 1 :=
    (contP.add continuous_const).intervalIntegrable 0 1
  have bound := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1) ip iq
    (fun _ hx => switch_poly_upper hx)
  rw [intervalIntegral.integral_add (contP.intervalIntegrable _ _) intervalIntegrable_const,
    switch_polynomial_moment,intervalIntegral.integral_const] at bound
  norm_num [smul_eq_mul] at bound
  unfold switchedModel
  rw [hb,ha,heq,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left bound (by norm_num [a,switchLevel,span])).trans
    (by simpa only [ha,add_assoc] using rational_tail_suffices)

theorem switched_integral_certified : switchedModel ≤ switchedUpper :=
  switched_integral_at_script_endpoint.trans rational_endpoints.2.2


/-- The lookup at each endpoint is valid for a monotone integrand.
This is reusable for the remaining f/F quadrature intervals. -/
theorem monotone_grid_squeeze (x : ℕ → ℝ) (n : ℕ) (f : ℝ → ℝ)
    (ord : ∀ j < n, x j ≤ x (j+1))
    (cells : ∀ j < n, Icc (x j) (x (j+1)) ⊆ Icc (x 0) (x n))
    (int : ∀ j < n, IntervalIntegrable f volume (x j) (x (j+1)))
    (mon : MonotoneOn f (Icc (x 0) (x n))) :
    (∑ j ∈ range n, (x (j+1)-x j)*f (x j)) ≤ ∫ t in x 0..x n, f t ∧
    (∫ t in x 0..x n, f t) ≤ ∑ j ∈ range n, (x (j+1)-x j)*f (x (j+1)) :=
  grid_squeeze x n f f f ord int
    (fun j h _t ht => mon (cells j h (left_mem_Icc.mpr (ord j h))) (cells j h ht) ht.1)
    (fun j h _t ht => mon (cells j h ht) (cells j h (right_mem_Icc.mpr (ord j h))) ht.2)

/-- Only two real enclosures now remain as hypotheses in the endpoint gate. -/
theorem endpoints_of_lower_middle
    (hf : (561037523480768974995915:ℝ)/1000000000000000000000000 ≤
      normalizedf (level/z0))
    (hM : middleModel normalizedF ≤
      (494929345600682420288507:ℝ)/1000000000000000000000000) :
    AnalyticEndpoints normalizedf normalizedF :=
  endpoints_of_real_enclosures hf hM switched_integral_at_script_endpoint

end
end SuperPolyChar2.Part55ChenIntegralCertificate
#print axioms SuperPolyChar2.Part55ChenIntegralCertificate.grid_squeeze
#print axioms SuperPolyChar2.Part55ChenIntegralCertificate.geometric_error
#print axioms SuperPolyChar2.Part55ChenIntegralCertificate.logarithmic_error
#print axioms SuperPolyChar2.Part55ChenIntegralCertificate.rational_tail_suffices

#print axioms SuperPolyChar2.Part55ChenIntegralCertificate.switched_integral_certified



#print axioms SuperPolyChar2.Part55ChenIntegralCertificate.switched_integral_at_script_endpoint


#print axioms SuperPolyChar2.Part55ChenIntegralCertificate.monotone_grid_squeeze
#print axioms SuperPolyChar2.Part55ChenIntegralCertificate.endpoints_of_lower_middle




