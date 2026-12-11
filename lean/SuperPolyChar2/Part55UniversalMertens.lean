import SuperPolyChar2.Part55SwitchProfile
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Universal polynomial Mertens factor with the exact Euler constant -/
namespace SuperPolyChar2.Part55UniversalMertens

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part55SwitchProfile Part55SwitchSieveAssembly
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1800

noncomputable def logHead (K : Type*) [Field K] [Fintype K] (A : ℕ) : ℝ :=
  ∑ d∈Icc 1 A,(Iq K d:ℝ)*∑ k∈range (A/d),
    ((qK K:ℝ)^d)⁻¹^(k+1)/((k:ℝ)+1)

/-- Cutting the Euler logarithm by total prime-power degree reproduces
the harmonic sum exactly (the Gauss divisor identity). -/
theorem logHead_eq_harmonic (A : ℕ) :
    logHead K A = (harmonic A : ℝ) := by
  let q : ℝ := qK K
  have qp : 0<q := qK_cast_pos (K:=K)
  let S := (Icc 1 A).sigma (fun d => range (A/d))
  let key (x : Σ _ : ℕ, ℕ) := x.1*(x.2+1)
  let val (x : Σ _ : ℕ, ℕ) : ℝ := (Iq K x.1:ℝ)*((q^x.1)⁻¹)^(x.2+1)/((x.2:ℝ)+1)
  have maps : ∀ x∈S,key x∈Icc 1 A := by
    intro x hx
    obtain ⟨hd,hk⟩ := mem_sigma.mp hx
    have dpos := (mem_Icc.mp hd).1
    have ks := Nat.succ_le_of_lt (mem_range.mp hk)
    have b : x.1*(A/x.1) ≤ A := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self A x.1
    have le := (Nat.mul_le_mul_left x.1 ks).trans b
    exact mem_Icc.mpr ⟨Nat.mul_pos dpos x.2.succ_pos,le⟩
  have hx : logHead K A = ∑ x∈S,val x := by
    unfold logHead
    simp_rw [mul_sum]
    rw [sum_sigma']
    apply sum_congr rfl
    intro x _
    dsimp [val,q]
    ring
  have layer (j : ℕ) (hj : j∈Icc 1 A) :
      (∑ x∈S.filter (fun x=>key x=j),val x) = (j:ℝ)⁻¹ := by
    have jpos := (mem_Icc.mp hj).1
    have ja := (mem_Icc.mp hj).2
    let v (d : ℕ) : Σ _ : ℕ, ℕ := ⟨d,j/d-1⟩
    have im : S.filter (fun x=>key x=j) = j.divisors.image v := by
      ext x
      constructor
      · intro xx
        obtain ⟨hs,hk⟩ := mem_filter.mp xx
        obtain ⟨d,jj⟩ := mem_sigma.mp hs
        have pd := (mem_Icc.mp d).1
        change x.1*(x.2+1)=j at hk
        have dvd : x.1∣j := ⟨_, hk.symm⟩
        have ed : j/x.1=x.2+1 := by rw [←hk,Nat.mul_div_cancel_left _ (by omega)]
        apply mem_image.mpr
        exact ⟨x.1,Nat.mem_divisors.mpr ⟨dvd,by omega⟩,by
          rcases x with ⟨d,k⟩
          dsimp [v] at *
          congr
          omega⟩
      · rintro xx
        obtain ⟨d,hd,rfl⟩ := mem_image.mp xx
        have dvd := (Nat.mem_divisors.mp hd).1
        have pd := Nat.pos_of_mem_divisors hd
        have dlo := Nat.le_of_dvd (by omega : 0<j) dvd
        have pos : 0 < j/d := Nat.div_pos dlo pd
        refine mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_Icc.mpr ⟨pd,dlo.trans ja⟩,
          mem_range.mpr ?_⟩,?_⟩
        · dsimp [v]
          have le := Nat.div_le_div_right (c:=d) ja
          omega
        · dsimp [v,key]
          rw [Nat.sub_add_cancel (by omega),Nat.mul_comm,Nat.div_mul_cancel dvd]
    have inj : (↑j.divisors : Set ℕ).InjOn v := fun _ _ _ _ e=>congrArg Sigma.fst e
    rw [im,sum_image inj]
    have cal (d : ℕ) (hd : d∈j.divisors) :
        val (v d) = ((q^j)⁻¹*(j:ℝ)⁻¹)*((d:ℝ)*Iq K d) := by
      obtain ⟨dvd,jn⟩ := Nat.mem_divisors.mp hd
      have dp := Nat.pos_of_mem_divisors hd
      have prod : d*(j/d)=j := by rw [Nat.mul_comm,Nat.div_mul_cancel dvd]
      have pos : 0<j/d := Nat.div_pos (Nat.le_of_dvd (by omega : 0<j) dvd) dp
      have eq : (d:ℝ)*(j/d:ℕ)=(j:ℝ) := by exact_mod_cast prod
      have m : j/d-1+1=j/d := by omega
      dsimp only [v,val]
      rw [←Nat.cast_add_one,m,inv_pow,←pow_mul,prod]
      have k0 : ((j/d:ℕ):ℝ)≠0 := by exact_mod_cast pos.ne'
      have j0 : (j:ℝ)≠0 := by exact_mod_cast jn
      have inv_eq : ((j/d:ℕ):ℝ)⁻¹ = (d:ℝ)/(j:ℝ) := by
        field_simp [k0,j0]
        linarith only [eq]
      rw [div_eq_mul_inv,inv_eq,div_eq_mul_inv]
      ring
    rw [sum_congr rfl cal,←mul_sum]
    have total : (∑ d∈j.divisors,(d:ℝ)*Iq K d)=q^j := by
      dsimp [q]
      exact_mod_cast sum_divisors_mul_Iq_eq_pow (K:=K) j jpos
    rw [total]
    field_simp [(pow_pos qp j).ne']
  rw [hx,←sum_fiberwise_of_maps_to (g:=key) maps,sum_congr rfl layer,
    harmonic_eq_sum_Icc]
  push_cast
  rfl

private theorem recip_le_half {d : ℕ} (hd : 1≤d) :
    ((qK K:ℝ)^d)⁻¹ ≤ 1/2 := by
  let q : ℝ := qK K
  have q2 : 2≤q := qK_cast_ge_two
  have le : 2≤q^d := q2.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1≤q by linarith) hd)
  change (q^d)⁻¹ ≤ 1/2
  rw [one_div]
  exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr le

theorem universal_log (A : ℕ) :
    Real.log (universalMertensProduct K (A+1)) =
      ∑ d∈Icc 1 A,(Iq K d:ℝ)*Real.log (1-((qK K:ℝ)^d)⁻¹) := by
  let S := allPlaces K (A+1)
  have mp (p : K[X]) (hp : p∈S) : p.natDegree∈Icc 1 A :=
    mem_Icc.mpr ⟨(mem_allPlaces.mp hp).2.1.natDegree_pos,
      Nat.le_of_lt_succ (mem_allPlaces.mp hp).2.2⟩
  have pos (p : K[X]) (hp : p∈S) : 0<1-residueRecip p := by
    unfold residueRecip
    linarith [recip_le_half (K:=K) (mem_Icc.mp (mp p hp)).1]
  rw [universalMertensProduct,Real.log_prod (fun p hp => (pos p hp).ne')]
  rw [←sum_fiberwise_of_maps_to (g:=Polynomial.natDegree) mp]
  apply sum_congr rfl
  intro d hd
  have eq : S.filter (fun p => p.natDegree=d) = monicIrredFinsetK K d := by
    ext p
    constructor
    · intro hp
      obtain ⟨ps,pd⟩ := mem_filter.mp hp
      exact mem_monicIrredFinsetK_iff.mpr ⟨(mem_allPlaces.mp ps).1,(mem_allPlaces.mp ps).2.1,pd⟩
    · intro hp
      obtain ⟨pm,pi,pd⟩ := mem_monicIrredFinsetK_iff.mp hp
      exact mem_filter.mpr ⟨mem_allPlaces.mpr ⟨pm,pi,by rw [pd]; exact Nat.lt_succ_of_le (mem_Icc.mp hd).2⟩,pd⟩
  rw [eq]
  calc _ = ∑ _p∈monicIrredFinsetK K d,Real.log (1-((qK K:ℝ)^d)⁻¹) :=
           sum_congr rfl (fun p hp=>by rw [residueRecip,(mem_monicIrredFinsetK_iff.mp hp).2.2])
       _ = _ := by rw [sum_const,nsmul_eq_mul]; rfl

theorem universal_positive (z : ℕ) : 0<universalMertensProduct K z := by
  unfold universalMertensProduct
  apply prod_pos
  intro p hp
  unfold residueRecip
  linarith [recip_le_half (K:=K) (mem_allPlaces.mp hp).2.1.natDegree_pos]

theorem log_tail_bound (A : ℕ) :
    |Real.log (universalMertensProduct K (A+1))+(harmonic A:ℝ)| ≤
      2*(A:ℝ)*((qK K:ℝ)⁻¹)^(A/2) := by
  let q : ℝ := qK K
  have q2 : 2≤q := qK_cast_ge_two
  have qp : 0<q := by linarith
  have qinv : 0≤q⁻¹ := (inv_nonneg.mpr qp.le)
  have qinv1 : q⁻¹≤1 := inv_le_one_of_one_le₀ (by linarith)
  rw [universal_log,←logHead_eq_harmonic (K:=K) A,logHead,←sum_add_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ d∈Icc 1 A,2*(q⁻¹)^(A/2) := by
        apply sum_le_sum
        intro d hd
        let x := (q^d)⁻¹
        let f := ∑ k∈range (A/d),x^(k+1)/((k:ℝ)+1)
        have dx := (mem_Icc.mp hd).1
        have da := (mem_Icc.mp hd).2
        have x0 : 0≤x := by dsimp [x]; positivity
        have x2 : x≤1/2 := recip_le_half (K:=K) dx
        have xx : |x| < 1 := by rw [abs_of_nonneg x0]; linarith
        have tail := Real.abs_log_sub_add_sum_range_le xx (A/d)
        rw [abs_of_nonneg x0] at tail
        have j : d*(A/d) ≥ A/2 := by
          have lo := Nat.div_pos da dx
          have mo : A%d<d := Nat.mod_lt _ (by omega)
          have hrec := Nat.mod_add_div A d
          have tm : d ≤ d*(A/d) := by
            exact (by simpa using Nat.mul_le_mul_left d (show 1≤A/d by omega))
          omega
        have pi : (Iq K d:ℝ) ≤ q^d := by
          have P := Iq_upper_bound (K:=K) dx
          have Z := (Nat.le_mul_of_pos_left _ dx).trans P
          dsimp [q]
          exact_mod_cast Z
        change |(Iq K d:ℝ)*Real.log (1-x)+(Iq K d:ℝ)*f| ≤ _
        rw [←mul_add,abs_mul,abs_of_nonneg (by positivity : 0≤(Iq K d:ℝ)),add_comm (Real.log _) f]
        calc _ ≤ (Iq K d:ℝ)*(x^(A/d+1)/(1-x)) :=
                     mul_le_mul_of_nonneg_left tail (by positivity)
             _ ≤ q^d*(x^(A/d+1)/(1-x)) := mul_le_mul_of_nonneg_right pi (div_nonneg (pow_nonneg x0 _) (by linarith))
             _ = x^(A/d)/(1-x) := by
                have eu : q^d*x=1 := mul_inv_cancel₀ (pow_pos qp d).ne'
                rw [pow_succ',←mul_div_assoc,←mul_assoc,eu,one_mul]
             _ ≤ 2*x^(A/d) := by
                have z : 0<1-x := by linarith
                apply (div_le_iff₀ z).mpr
                nlinarith [mul_nonneg (show 0≤x^(A/d) by positivity) (show 0≤1-2*x by linarith)]
             _ ≤ _ := by
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                rw [show x=(q⁻¹)^d by dsimp [x]; rw [inv_pow],←pow_mul]
                exact pow_le_pow_of_le_one qinv qinv1 j
       _ = _ := by
         simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
         ring

theorem universal_mertens_succ :
    Tendsto (fun A : ℕ => ((A:ℝ)+1)*universalMertensProduct K (A+1))
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  let r : ℝ := (qK K:ℝ)⁻¹
  have q2 : (2:ℝ)≤qK K := qK_cast_ge_two
  have rp : 0≤r := by dsimp [r]; positivity
  have r1 : r<1 := inv_lt_one_of_one_lt₀ (by linarith)
  have divs : Tendsto (fun A : ℕ => A/2) atTop atTop := Nat.tendsto_div_const_atTop (by decide)
  have van := (tendsto_self_mul_const_pow_of_lt_one rp r1).const_mul 4
  have van' := (tendsto_pow_atTop_nhds_zero_of_lt_one rp r1).const_mul 2
  have V : Tendsto (fun A : ℕ => 2*(A:ℝ)*r^(A/2)) atTop (𝓝 0) := by
    have LL : Tendsto (fun A : ℕ => (4*((A / 2 : ℕ):ℝ)*r^(A/2))+2*r^(A/2)) atTop (𝓝 0) := by
      have HH := (van.add van').comp divs
      simp only [mul_zero,zero_add] at HH
      apply HH.congr'
      exact Eventually.of_forall (fun A => by dsimp; ring)
    apply squeeze_zero' (Eventually.of_forall (fun A=>by positivity)) _ LL
    exact Eventually.of_forall (fun A=>by
      have nn : (A:ℝ)≤2*((A/2:ℕ):ℝ)+1 := by exact_mod_cast (show A≤2*(A/2)+1 by omega)
      nlinarith [mul_le_mul_of_nonneg_right nn (show 0≤r^(A/2) by positivity)])
  let E (A : ℕ) := Real.log (universalMertensProduct K (A+1))+(harmonic A:ℝ)
  have tE : Tendsto E atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    exact squeeze_zero (fun _=>abs_nonneg _) (fun A=>log_tail_bound (K:=K) A) V
  have TH := Real.tendsto_harmonic_sub_log_add_one
  have H : Tendsto (fun A : ℕ => Real.log (((A:ℝ)+1)*universalMertensProduct K (A+1)))
      atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
    have H := tE.sub TH
    rw [zero_sub] at H
    refine H.congr' (Eventually.of_forall ?_)
    intro A
    change _ = Real.log (((A:ℝ)+1)*universalMertensProduct K (A+1))
    rw [Real.log_mul (by positivity) (universal_positive (K:=K) (A+1)).ne']
    dsimp only [E]
    ring
  exact (Real.continuous_exp.continuousAt.tendsto.comp H).congr' (Eventually.of_forall
    (fun A=>Real.exp_log (mul_pos (by positivity) (universal_positive (K:=K) (A+1)))))

theorem universal_mertens :
    Tendsto (fun z : ℕ => (z:ℝ)*universalMertensProduct K z)
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  have N : Tendsto (fun z : ℕ => z-1) atTop atTop := tendsto_atTop.mpr (fun n => by
    filter_upwards [eventually_ge_atTop (n+1)] with z hz
    omega)
  apply (universal_mertens_succ (K:=K).comp N).congr'
  filter_upwards [eventually_ge_atTop 1] with z hz
  change (((z-1:ℕ):ℝ)+1)*universalMertensProduct K ((z-1)+1) = _
  rw [←Nat.cast_add_one,Nat.sub_add_cancel hz]

/-- Actual switched 1D Selberg profile in a linear box. In particular
if Dsw=2L and L/z tends to s>0, the asymptotic upper coefficient is
exp(gamma)/s in units of the original local sieve product. -/
theorem actual_switch_profile_limit (h : K[X]) (hn : h≠0) (z L : ℕ→ℕ)
    (zt : Tendsto z atTop atTop) (room : ∀ᶠ n in atTop,L n<z n)
    {s : ℝ} (ratio : Tendsto (fun n : ℕ=>((L n:ℝ)+1)/(z n:ℝ)) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ=>profile (z n) (L n) h*localSieveProduct (z n) h)
      atTop (𝓝 (s*Real.exp (-Real.eulerMascheroniConstant))) := by
  let U (n : ℕ) := universalMertensProduct K (z n)
  let C : ℝ := (4*(2:ℝ)^(2*((irredSuppK h).card+(allPlaces K 2).card))*Real.exp (9*(32/7)))
  have M := (universal_mertens (K:=K)).comp zt
  have zR : Tendsto (fun n : ℕ=>(z n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp zt
  have u0 : Tendsto U atTop (𝓝 0) := by
    have H := M.mul (tendsto_inv_atTop_zero.comp zR)
    rw [mul_zero] at H
    apply H.congr'
    filter_upwards [zt.eventually_ge_atTop 1] with n zn
    simp only [Function.comp_apply,U]
    have Z : (z n:ℝ)≠0 := by exact_mod_cast (show z n≠0 by omega)
    field_simp
  let err (n : ℕ) := profile (z n) (L n) h*localSieveProduct (z n) h - ((L n:ℝ)+1)*U n
  have e0 : Tendsto err atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall (fun n=>abs_nonneg _)) _ (by
      simpa only [mul_zero] using u0.const_mul C)
    filter_upwards [room] with n hroom
    exact switched_profile_mertens_reduction (z n) (L n) h hn hroom
  have main := ratio.mul M
  have main' : Tendsto (fun n : ℕ=>((L n:ℝ)+1)*U n) atTop
      (𝓝 (s*Real.exp (-Real.eulerMascheroniConstant))) := by
    apply main.congr'
    filter_upwards [zt.eventually_ge_atTop 1] with n zn
    simp only [Function.comp_apply,U]
    have Z : (z n:ℝ)≠0 := by exact_mod_cast (show z n≠0 by omega)
    field_simp
  simpa only [err,add_sub_cancel,add_zero] using main'.add e0

theorem actual_switch_profile_inverse_limit (h : K[X]) (hn : h≠0) (z L : ℕ→ℕ)
    (zt : Tendsto z atTop atTop) (room : ∀ᶠ n in atTop,L n<z n)
    {s : ℝ} (hs : 0<s)
    (ratio : Tendsto (fun n : ℕ=>((L n:ℝ)+1)/(z n:ℝ)) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ=>(profile (z n) (L n) h)⁻¹/localSieveProduct (z n) h)
      atTop (𝓝 (Real.exp Real.eulerMascheroniConstant/s)) := by
  have H := (actual_switch_profile_limit h hn z L zt room ratio).inv₀
    (mul_ne_zero hs.ne' (Real.exp_pos _).ne')
  simpa only [mul_inv,Real.exp_neg,inv_inv,div_eq_mul_inv,mul_comm] using H

end SuperPolyChar2.Part55UniversalMertens

#print axioms SuperPolyChar2.Part55UniversalMertens.logHead_eq_harmonic
#print axioms SuperPolyChar2.Part55UniversalMertens.log_tail_bound
#print axioms SuperPolyChar2.Part55UniversalMertens.universal_mertens
#print axioms SuperPolyChar2.Part55UniversalMertens.actual_switch_profile_limit
#print axioms SuperPolyChar2.Part55UniversalMertens.actual_switch_profile_inverse_limit
