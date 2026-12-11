import SuperPolyChar2.Part53FixedRoughBinPrime
import SuperPolyChar2.Part46m2PrimeNormalization

/-! # The actual pooled u=3 rough constants -/
namespace SuperPolyChar2.Part53RoughU3Constants
open Finset Filter Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part53FixedRoughBinPrime Part53RoughRayProducts
open scoped Classical Topology
noncomputable section

def cut (n : ℕ) : ℕ := n/3+1

theorem cut_cap (n : ℕ) : n < 3*cut n := by unfold cut; omega

private theorem twice_cut_le {n : ℕ} (hn : 4≤n) : 2*cut n ≤ n := by
  unfold cut
  omega

theorem cut_tendsto : Tendsto cut atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (3*b)] with n hn
  unfold cut
  omega

private theorem inv_nat : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem cut_ratio : Tendsto (fun n : ℕ => (cut n:ℝ)/(n:ℝ)) atTop (𝓝 (1/3)) := by
  have top := tendsto_const_nhds (x:=(1/3:ℝ)).add inv_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using top)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    rw [le_div_iff₀ (show 0<(n:ℝ) by exact_mod_cast hn)]
    have h : n ≤ 3*cut n := (cut_cap n).le
    have h' : (n:ℝ)≤3*(cut n:ℝ) := by exact_mod_cast h
    linarith
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    rw [div_le_iff₀ (show 0<(n:ℝ) by exact_mod_cast hn)]
    have h : 3*cut n ≤ n+3 := by unfold cut; omega
    have h' : 3*(cut n:ℝ) ≤ (n:ℝ)+3 := by exact_mod_cast h
    rw [add_mul,inv_mul_cancel₀ (show (n:ℝ)≠0 by exact_mod_cast (show n≠0 by omega))]
    linarith

theorem log_ratio : Tendsto (fun n : ℕ =>
    Real.log (((n-cut n:ℕ):ℝ)/(cut n:ℝ))) atTop (𝓝 (Real.log 2)) := by
  have t := (cut_ratio.inv₀ (by norm_num)).sub (tendsto_const_nhds (x:=(1:ℝ)))
  have t' : Tendsto (fun n : ℕ => ((n-cut n:ℕ):ℝ)/(cut n:ℝ)) atTop (𝓝 2) := by
    apply (show Tendsto (fun n : ℕ => ((cut n:ℝ)/(n:ℝ))⁻¹-1) atTop (𝓝 2) by
      convert t using 1; norm_num).congr'
    filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
    have hz : (0:ℝ)<cut n := by exact_mod_cast (show 0<cut n by unfold cut; omega)
    have fit := show cut n≤n by have := twice_cut_le hn; omega
    rw [Nat.cast_sub fit,inv_div]
    field_simp
  exact t'.log (by norm_num)

theorem harmonic_limit : Tendsto (fun n : ℕ =>
    ∑ j∈Icc (cut n) (n-cut n), (1:ℝ)/(j:ℝ)) atTop (𝓝 (Real.log 2)) := by
  have inv := inv_nat.comp cut_tendsto
  have up := log_ratio.add inv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' log_ratio
    (by simpa only [add_zero] using up)
  · filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
    have hz : 1≤cut n := by unfold cut; omega
    have fit : cut n≤n-cut n := by have := twice_cut_le hn; omega
    have h := Part32c.sum_inv_Icc_ge_log hz fit
    have hb : (0:ℝ)<((n-cut n:ℕ):ℝ) := by exact_mod_cast (show 0<n-cut n by omega)
    have hcut : (0:ℝ)<cut n := by exact_mod_cast (show 0<cut n by omega)
    refine (Real.log_le_log (div_pos hb hcut) ?_).trans h
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.le_succ (n-cut n)
  · filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
    have hz : 1≤cut n := by unfold cut; omega
    have fit : cut n≤n-cut n := by have := twice_cut_le hn; omega
    simpa only [one_div,Function.comp_def] using Part32c.sum_inv_Icc_le_log hz fit

theorem harmonic_exact {n z : ℕ} (hz : 0<z) (hzn : 2*z≤n) :
    (∑ d∈Icc z (n-z),(n:ℝ)/((d:ℝ)*((n-d:ℕ):ℝ))) =
      2*(∑ d∈Icc z (n-z),(1:ℝ)/(d:ℝ)) := by
  have term (d : ℕ) (hd : d∈Icc z (n-z)) :
      (n:ℝ)/((d:ℝ)*((n-d:ℕ):ℝ)) = 1/(d:ℝ)+1/((n-d:ℕ):ℝ) := by
    obtain ⟨a,b⟩ := mem_Icc.mp hd
    have e : ((n-d:ℕ):ℝ)+(d:ℝ)=n := by exact_mod_cast (Nat.sub_add_cancel (by omega : d≤n))
    have dp : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
    have np : 0<((n-d:ℕ):ℝ) := by exact_mod_cast (show 0<n-d by omega)
    field_simp
    linarith
  have reflectSum :
      ∑ d∈Icc z (n-z),1/((n-d:ℕ):ℝ) =
        ∑ d∈Icc z (n-z),(1:ℝ)/(d:ℝ) := by
    refine sum_bij (fun d _=>n-d) ?_ ?_ ?_ (fun _ _=>rfl)
    · intro d hd
      obtain ⟨a,b⟩ := mem_Icc.mp hd
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro a ha b hb eq
      obtain ⟨a₁,a₂⟩ := mem_Icc.mp ha
      obtain ⟨b₁,b₂⟩ := mem_Icc.mp hb
      omega
    · intro a ha
      obtain ⟨a₁,a₂⟩ := mem_Icc.mp ha
      exact ⟨n-a,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  rw [sum_congr rfl term,sum_add_distrib,reflectSum,two_mul]

theorem kernel_limit : Tendsto (fun n : ℕ =>
    ∑ d∈Icc (cut n) (n-cut n),(n:ℝ)/((d:ℝ)*((n-d:ℕ):ℝ))) atTop
    (𝓝 (2*Real.log 2)) := by
  apply (harmonic_limit.const_mul 2).congr'
  filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
  exact (harmonic_exact (by unfold cut; omega) (twice_cut_le hn)).symm

variable (K : Type*) [Field K] [Fintype K] [CharP K 2]

def pairMass (n : ℕ) : ℝ :=
  (n:ℝ)*(∑ j∈Icc (cut n) (n-cut n), (Iq K j:ℝ)*(Iq K (n-j):ℝ))/(qK K:ℝ)^n

private def primeRatio (n : ℕ) : ℝ := (n:ℝ)*(Iq K n:ℝ)/(qK K:ℝ)^n

private theorem term_factor {n d : ℕ} (dn : d≤n) (dp : 0<d) (np : 0<n-d) :
    (n:ℝ)*((Iq K d:ℝ)*(Iq K (n-d):ℝ))/(qK K:ℝ)^n =
      ((n:ℝ)/((d:ℝ)*((n-d:ℕ):ℝ)))*(primeRatio K d*primeRatio K (n-d)) := by
  have hq := qK_cast_pos (K:=K)
  have dnz : (d:ℝ)≠0 := by exact_mod_cast dp.ne'
  have nnz : ((n-d:ℕ):ℝ)≠0 := by exact_mod_cast np.ne'
  unfold primeRatio
  have e : (qK K:ℝ)^n=(qK K:ℝ)^d*(qK K:ℝ)^(n-d) := by
    rw [←pow_add,Nat.add_sub_of_le dn]
  rw [e]
  field_simp

private theorem pair_mass_as_sum (n : ℕ) :
    pairMass K n = ∑ j∈Icc (cut n) (n-cut n),
      ((n:ℝ)/((j:ℝ)*((n-j:ℕ):ℝ)))*(primeRatio K j*primeRatio K (n-j)) := by
  unfold pairMass
  rw [mul_sum,sum_div]
  apply sum_congr rfl
  intro j hj
  obtain ⟨zj,nj⟩ := mem_Icc.mp hj
  have hcut : 0<cut n := by unfold cut; omega
  exact term_factor K (by omega) (by omega) (by omega)

/-- The actual ordered prime-pair mass tends to 2 log 2. The only
prime input is the elementary prime_ratio_one from the divisor identity. -/
theorem pair_mass_limit : Tendsto (pairMass K) atTop (𝓝 (2*Real.log 2)) := by
  have hprime : Tendsto (primeRatio K) atTop (𝓝 1) := Part46m2.prime_ratio_one K
  let H (n : ℕ) := ∑ d∈Icc (cut n) (n-cut n),(n:ℝ)/((d:ℝ)*((n-d:ℕ):ℝ))
  have Hlim : Tendsto H atTop (𝓝 (2*Real.log 2)) := kernel_limit
  have Cpos : 0 < 2*Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  apply tendsto_order.2
  constructor
  · intro a ha
    let t := Real.sqrt (((max a 0+2*Real.log 2)/2)/(2*Real.log 2))
    have maxlt : max a 0 < 2*Real.log 2 := max_lt ha Cpos
    have t0 : 0≤t := Real.sqrt_nonneg _
    have tsq : t^2 = ((max a 0+2*Real.log 2)/2)/(2*Real.log 2) :=
      Real.sq_sqrt (by positivity)
    have t1 : t<1 := by
      have hh : t^2<1 := by rw [tsq]; exact (div_lt_one Cpos).mpr (by linarith)
      by_contra! h
      nlinarith [sq_nonneg (t-1)]
    have below : a < t^2*(2*Real.log 2) := by
      rw [tsq,div_mul_cancel₀ _ Cpos.ne']
      linarith only [le_max_left a (0:ℝ),ha]
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 hprime).1 t t1)
    have Hbound := (tendsto_order.1 (Hlim.const_mul (t^2))).1 a below
    filter_upwards [Hbound,cut_tendsto.eventually_ge_atTop N] with n Hn zn
    apply Hn.trans_le
    rw [pair_mass_as_sum K n]
    change t^2*(∑ d∈Icc (cut n) (n-cut n),(n:ℝ)/((d:ℝ)*((n-d:ℕ):ℝ)))≤_
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
    have T : t*t ≤ primeRatio K d*primeRatio K (n-d) :=
      mul_le_mul (hN d (zn.trans h₁)).le (hN (n-d) (by omega)).le t0
        (t0.trans (hN d (zn.trans h₁)).le)
    rw [pow_two,mul_comm (t*t)]
    exact mul_le_mul_of_nonneg_left T (by positivity)
  · intro a ha
    filter_upwards [Hlim.eventually_lt_const ha] with n Hn
    apply lt_of_le_of_lt ?_ Hn
    rw [pair_mass_as_sum K n]
    apply sum_le_sum
    intro d hd
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
    have z0 : 0<cut n := by unfold cut;omega
    have bound (j : ℕ) (hj : 0<j) : primeRatio K j ≤ 1 := by
      unfold primeRatio
      rw [div_le_iff₀ (pow_pos (qK_cast_pos (K:=K)) j),one_mul]
      exact_mod_cast Iq_upper_bound (K:=K) hj
    have B : primeRatio K d*primeRatio K (n-d)≤1 := by
      simpa using mul_le_mul (bound d (by omega)) (bound (n-d) (by omega))
        (by unfold primeRatio; positivity) (by norm_num : (0:ℝ)≤1)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left B
      (by positivity : 0≤(n:ℝ)/((d:ℝ)*((n-d:ℕ):ℝ)))

attribute [local instance] fintypeMonicDegK

def diag (n : ℕ) : Finset K[X] :=
  ((primePairs (K:=K) n (cut n)).filter (fun b=>b.1=b.2)).image (fun b=>b.1*b.2)

omit [CharP K 2] in
theorem diag_card (n : ℕ) : (diag K n).card ≤ (qK K)^(n/2) := by
  have S : diag K n ⊆ (monics (K:=K) (n/2)).image (fun P=>P*P) := by
    intro F hF
    obtain ⟨b,hb,he⟩ := mem_image.mp hF
    obtain ⟨hs,e⟩ := mem_filter.mp hb
    obtain ⟨hprod,_,_,sum⟩ := mem_filter.mp hs
    have pd := congrArg natDegree e
    have hm := (mem_primesUpTo.mp (mem_product.mp hprod).1).1
    apply mem_image.mpr
    refine ⟨b.1,?_,by simpa [e] using he⟩
    unfold monics
    exact mem_image.mpr ⟨⟨b.1,hm,by omega⟩,mem_univ _,rfl⟩
  apply (card_le_card S).trans (card_image_le.trans ?_)
  unfold monics
  exact card_image_le.trans (by simp [card_monicDegK])

theorem diag_limit : Tendsto (fun n : ℕ =>
    (n:ℝ)*((diag K n).card:ℝ)/(qK K:ℝ)^n) atTop (𝓝 0) := by
  let q : ℝ := qK K
  have q1 : 1<q := by
    have h : 2≤q := by dsimp [q]; exact_mod_cast two_le_qK (K:=K)
    linarith
  have q0 := zero_lt_one.trans q1
  let b := q⁻¹
  have b0 : 0≤b := inv_nonneg.mpr q0.le
  have b1 : b<1 := inv_lt_one_of_one_lt₀ q1
  have dtop : Tendsto (fun n : ℕ=>n/2) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (2*a)] with n hn
    omega
  have base : Tendsto (fun n : ℕ => (n:ℝ)*b^n) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1 b0 b1
  have geo := tendsto_pow_atTop_nhds_zero_of_lt_one b0 b1
  have major : Tendsto (fun n : ℕ => (2*((n/2:ℕ):ℝ)+1)*b^(n/2)) atTop (𝓝 0) := by
    have e := ((base.const_mul 2).add geo).comp dtop
    simpa only [Function.comp_def,mul_zero,zero_add,add_mul,one_mul,mul_assoc] using e
  apply squeeze_zero' (Eventually.of_forall fun _=>by positivity) ?_ major
  apply Eventually.of_forall
  intro n
  have c : ((diag K n).card:ℝ)≤q^(n/2) := by dsimp [q]; exact_mod_cast diag_card K n
  have e : q^(n/2)/q^n = b^(n-n/2) := by
    conv_lhs => rhs; rw [show n=(n/2)+(n-n/2) by omega,pow_add]
    rw [div_mul_eq_div_div,div_self (pow_ne_zero _ q0.ne'),one_div]
    exact (inv_pow q _).symm
  change (n:ℝ)*((diag K n).card:ℝ)/q^n ≤ _
  calc
    _ ≤ (n:ℝ)*q^(n/2)/q^n := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg _)) (by positivity)
    _ = (n:ℝ)*b^(n-n/2) := by rw [mul_div_assoc,e]
    _ ≤ (2*((n/2:ℕ):ℝ)+1)*b^(n/2) :=
      mul_le_mul (by exact_mod_cast (show n≤2*(n/2)+1 by omega))
        (pow_le_pow_of_le_one b0 b1.le (by omega)) (by positivity) (by positivity)

omit [CharP K 2] in
theorem pair_card (n : ℕ) :
    ((primePairs (K:=K) n (cut n)).card:ℝ) =
      ∑ d∈Icc (cut n) (n-cut n),(Iq K d:ℝ)*(Iq K (n-d):ℝ) := by
  have e := pair_degree_convolution (K:=K) n (cut n)
    (fun _=>1) (fun _ _ _ _ => by simp)
  have h := congrArg Complex.re e
  have fs : (range (n+1)).filter (fun d=>cut n≤d ∧ cut n≤n-d) =
      Icc (cut n) (n-cut n) := by
    ext d
    simp only [mem_filter,mem_range,mem_Icc]
    constructor <;> intro he <;> omega
  simpa only [fs,Complex.re_sum,degreePrime,sum_const,nsmul_eq_mul,mul_one,
    Complex.mul_re,Complex.natCast_re,Complex.one_re,Complex.natCast_im,zero_mul,
    sub_zero,Iq] using h

def total (s : Population) (n : ℕ) : ℝ :=
  ∑ F∈roughMonics (K:=K) n (cut n),(signWeight s F).re

def psgn (s : Population) : ℝ := (primeSign s).re
def dsgn (s : Population) : ℝ := (diagSign s).re

omit [CharP K 2] in
theorem pooled_identity {n : ℕ} (hn : 4≤n) (s : Population) :
    2*total K s n =
      2*psgn s*(Iq K n:ℝ) +
      ((primePairs (K:=K) n (cut n)).card:ℝ) + dsgn s*((diag K n).card:ℝ) := by
  have fit : cut n≤n := by have := twice_cut_le hn; omega
  have e := weighted_rough_identity (K:=K) (show 0<n by omega) fit (cut_cap n) s
    (fun _=>1)
  have eq := congrArg Complex.re e
  cases s <;> simpa [total,psgn,dsgn,primeSign,diagSign,diag,Complex.re_sum,Complex.mul_re,Iq]
    using eq

theorem pooled_limit (s : Population) :
    Tendsto (fun n : ℕ => (n:ℝ)*total K s n/(qK K:ℝ)^n) atTop
      (𝓝 (psgn s+Real.log 2)) := by
  have p := (Part46m2.prime_ratio_one K).const_mul (2*psgn s)
  have d := (diag_limit K).const_mul (dsgn s)
  have t := ((p.add (pair_mass_limit K)).add d).div_const 2
  have target : (2*psgn s*1+2*Real.log 2+dsgn s*0)/2=psgn s+Real.log 2 := by ring
  rw [target] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
  have id := pooled_identity K hn s
  have twoN : 2*total K s n = 2*psgn s*(Iq K n:ℝ) +
      (∑ d∈Icc (cut n) (n-cut n),(Iq K d:ℝ)*(Iq K (n-d):ℝ)) +
      dsgn s*((diag K n).card:ℝ) := by rwa [pair_card K n] at id
  dsimp [pairMass,Function.comp_def]
  rw [show total K s n =
    (2*psgn s*(Iq K n:ℝ) + (∑ d∈Icc (cut n) (n-cut n),(Iq K d:ℝ)*(Iq K (n-d):ℝ)) +
      dsgn s*((diag K n).card:ℝ))/2 by linarith only [twoN]]
  ring

theorem rough_limit : Tendsto (fun n : ℕ=> (n:ℝ)*total K .rough n/(qK K:ℝ)^n)
    atTop (𝓝 (1+Real.log 2)) := by
  simpa [psgn,primeSign] using pooled_limit K .rough

theorem moebius_limit : Tendsto (fun n : ℕ=> (n:ℝ)*total K .moebius n/(qK K:ℝ)^n)
    atTop (𝓝 (-(1-Real.log 2))) := by
  convert pooled_limit K .moebius using 2
  simp [psgn,primeSign]
  ring

theorem liouville_limit : Tendsto (fun n : ℕ=> (n:ℝ)*total K .liouville n/(qK K:ℝ)^n)
    atTop (𝓝 (-(1-Real.log 2))) := by
  convert pooled_limit K .liouville using 2
  simp [psgn,primeSign]
  ring

theorem signed_ratio_limit (s : Population) (hs : s≠.rough) :
    Tendsto (fun n : ℕ=>total K s n/total K .rough n) atTop
      (𝓝 (-(1-Real.log 2)/(1+Real.log 2))) := by
  have signed : Tendsto (fun n : ℕ=> (n:ℝ)*total K s n/(qK K:ℝ)^n)
      atTop (𝓝 (-(1-Real.log 2))) := by
    cases s with
    | rough => exact (hs rfl).elim
    | moebius => exact moebius_limit K
    | liouville => exact liouville_limit K
  have q0 := qK_cast_pos (K:=K)
  have pos : 0<1+Real.log 2 := by linarith [Real.log_pos (show (1:ℝ)<2 by norm_num)]
  apply (signed.div (rough_limit K) pos.ne').congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  change (((n:ℝ)*total K s n)/(qK K:ℝ)^n)/(((n:ℝ)*total K .rough n)/(qK K:ℝ)^n) = _
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ q0.ne'),mul_div_mul_left _ _ np.ne']

end
end SuperPolyChar2.Part53RoughU3Constants
#print axioms SuperPolyChar2.Part53RoughU3Constants.kernel_limit

#print axioms SuperPolyChar2.Part53RoughU3Constants.pair_mass_limit
#print axioms SuperPolyChar2.Part53RoughU3Constants.rough_limit
#print axioms SuperPolyChar2.Part53RoughU3Constants.moebius_limit
#print axioms SuperPolyChar2.Part53RoughU3Constants.liouville_limit
#print axioms SuperPolyChar2.Part53RoughU3Constants.signed_ratio_limit
