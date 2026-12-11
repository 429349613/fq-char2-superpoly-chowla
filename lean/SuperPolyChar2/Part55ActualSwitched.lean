import SuperPolyChar2.Part55SwitchDegreeLimit
import SuperPolyChar2.Part55ChenIntegralCertificate
import SuperPolyChar2.Part46m2PrimeNormalization

/-! # Switched Chen leading coefficient on the rational cutoff schedule -/
namespace SuperPolyChar2.Part55ActualSwitched
open Polynomial Filter Finset
open Part55SwitchDegreeLimit Part55SwitchDegreeIntegral Part55SwitchTriple Part55SwitchProfile Part55SwitchWindow
open Part55SwitchSieveAssembly Part55UniversalMertens Part55ChenThreshold Part47e
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Topology Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

def cutoff (n : ℕ) : ℕ := 49*n/100
def levelDegree (n : ℕ) : ℕ := 49999*n/100000
def radius (n : ℕ) : ℕ := 49999*n/200000

noncomputable def scale (h : K[X]) (n : ℕ) : ℝ :=
  Real.exp Real.eulerMascheroniConstant*(Iq K n:ℝ)*localSieveProduct (zDegree n) h

private theorem cutoff_ratio :
    Tendsto (fun n : ℕ=>(cutoff n:ℝ)/n) atTop (𝓝 (49/100)) := nat_floor_ratio _ _ (by decide)

private theorem ordinary_ratio :
    Tendsto (fun n : ℕ=>(zDegree n:ℝ)/n) atTop (𝓝 (98/1000)) := nat_floor_ratio _ _ (by decide)

private theorem radius_ratio :
    Tendsto (fun n : ℕ=>((radius n:ℝ)+1)/n) atTop (𝓝 (49999/200000)) := by
  have H : Tendsto (fun n : ℕ=>(radius n:ℝ)/n) atTop (𝓝 (49999/200000)) :=
    nat_floor_ratio _ _ (by decide)
  simpa only [add_div,one_div,add_zero,Function.comp_apply] using H.add
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

private theorem nat_growth {f : ℕ→ℕ} {c : ℝ}
    (h : Tendsto (fun n : ℕ=>(f n:ℝ)/n) atTop (𝓝 c)) (cp : 0<c) : Tendsto f atTop atTop := by
  refine tendsto_atTop.mpr (fun a=>?_ )
  have E : ∀ᶠ n : ℕ in atTop, (a:ℝ)≤(c/2)*n := by
    have e := tendsto_natCast_atTop_atTop (R:=ℝ)
    exact (e.const_mul_atTop (show 0<c/2 by linarith)).eventually_ge_atTop _
  filter_upwards [E,h.eventually_const_le (show c/2<c by linarith),eventually_ge_atTop 1] with n en cn n1
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  exact_mod_cast en.trans ((le_div_iff₀ np).mp cn)

theorem cutoff_tends : Tendsto cutoff atTop atTop := nat_growth cutoff_ratio (by norm_num)
theorem ordinary_tends : Tendsto zDegree atTop atTop := nat_growth ordinary_ratio (by norm_num)

private theorem eventual_geometry :
    ∀ᶠ n in atTop, zDegree n ≤ cutoff n ∧ radius n < cutoff n := by
  have A := cutoff_ratio.sub ordinary_ratio
  have B := cutoff_ratio.sub radius_ratio
  filter_upwards [A.eventually_const_le (by norm_num : (0:ℝ)<49/100-98/1000),
    B.eventually_const_le (by norm_num : (0:ℝ)<49/100-49999/200000),
    eventually_ge_atTop 1] with n aa bb n1
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have a : (zDegree n:ℝ)/n ≤ (cutoff n:ℝ)/n := sub_nonneg.mp aa
  have b : ((radius n:ℝ)+1)/n ≤ (cutoff n:ℝ)/n := sub_nonneg.mp bb
  exact ⟨by exact_mod_cast (div_le_div_iff_of_pos_right np).mp a,
    by exact_mod_cast (div_le_div_iff_of_pos_right np).mp b⟩

private theorem cut_ratio_limit :
    Tendsto (fun n : ℕ => (zDegree n:ℝ)/cutoff n) atTop (𝓝 ((98/1000)/(49/100))) := by
  apply (ordinary_ratio.div cutoff_ratio (by norm_num)).congr'
  filter_upwards [eventually_ge_atTop 1,cutoff_tends.eventually_ge_atTop 1] with n n1 zn
  have nr : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have zr : (cutoff n:ℝ)≠0 := by exact_mod_cast (show cutoff n≠0 by omega)
  change ((zDegree n:ℝ)/n)/((cutoff n:ℝ)/n) = (zDegree n:ℝ)/cutoff n
  field_simp [nr,zr]

private theorem localSieveProduct_pos (z : ℕ) (h : K[X]) :
    0<localSieveProduct z h := by
  unfold localSieveProduct
  refine prod_pos (fun p hp=>?_ )
  rw [sievePlaces_filter] at hp
  have O : (1:ℝ)<residueUnitCount p := by exact_mod_cast (mem_filter.mp hp).2.2
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ O)

/-- The true finite switched leading coefficient converges to the certified model. -/
theorem switch_main_ratio (h : K[X]) (hn : h≠0) :
    Tendsto (fun n : ℕ=>
      ((((qK K:ℝ)^n/n)/(profile (cutoff n) (radius n) h))*
         inverseDegreeMass n (zDegree n) (yDegree n))/scale h n)
      atTop (𝓝 switchedModel) := by
  have rZ : Tendsto (fun n : ℕ=>((radius n:ℝ)+1)/(cutoff n:ℝ))
      atTop (𝓝 ((49999/200000)/(49/100))) := by
    apply (radius_ratio.div cutoff_ratio (by norm_num)).congr'
    filter_upwards [eventually_ge_atTop 1,cutoff_tends.eventually_ge_atTop 1] with n n1 zn
    have nr : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
    have zr : (cutoff n:ℝ)≠0 := by exact_mod_cast (show cutoff n≠0 by omega)
    change (((radius n:ℝ)+1)/n)/((cutoff n:ℝ)/n) = ((radius n:ℝ)+1)/(cutoff n:ℝ)
    field_simp [nr,zr]
  have sw := actual_switch_profile_inverse_limit h hn cutoff radius cutoff_tends
    (eventual_geometry.mono fun _ e=>e.2) (by norm_num : (0:ℝ)<(49999/200000)/(49/100)) rZ
  have V := local_product_ratio h hn zDegree cutoff ordinary_tends cutoff_tends
    (eventual_geometry.mono fun _ e=>e.1) cut_ratio_limit
  have P := Part46m2.inverse_prime_ratio_one K
  have C := actual_degree_cutoffs_integral
  have H := (((P.mul sw).mul V).mul C).div_const (Real.exp Real.eulerMascheroniConstant)
  have end_eq :
      (((1:ℝ)*(Real.exp Real.eulerMascheroniConstant / ((49999/200000)/(49/100)))) *
         ((98/1000)/(49/100)) * switchIntegral (98/1000) (386/1000)) /
          Real.exp Real.eulerMascheroniConstant = switchedModel := by
    unfold switchedModel switchIntegral switchedKernel z0 y0 switchLevel
    have EP : (min (386/1000:ℝ) (1-2*(386/1000))) = 1-2*(386/1000) := by norm_num
    rw [EP]
    field_simp [(Real.exp_pos _).ne']
    ring
  rw [end_eq] at H
  apply H.congr'
  exact Eventually.of_forall (fun n=>by
    let p := localSieveProduct (cutoff n) h
    have p0 : p≠0 := (localSieveProduct_pos (cutoff n) h).ne'
    have aux (Q N I J W T G : ℝ) :
        (Q/(N*I)*(J⁻¹/p)*(p/W)*T)/G = ((Q/N)/J*T)/(G*I*W) := by
      simp only [div_eq_mul_inv,mul_inv]
      calc _ = (Q*N⁻¹*J⁻¹*T*((G⁻¹*I⁻¹)*W⁻¹))*(p⁻¹*p) := by ring
           _ = _ := by rw [inv_mul_cancel₀ p0,mul_one]
    exact aux _ _ _ _ _ _ _)

noncomputable def correctionBound (h : K[X]) : ℝ :=
    1+4*((2:ℝ)^((irredSuppK h).card+(allPlaces K 2).card)*Real.exp (9*(32/7)))

theorem local_mertens_lower (z : ℕ) (h : K[X]) (hn : h≠0) :
    universalMertensProduct K z ≤ correctionBound h * localSieveProduct z h := by
  let G := eulerCorrection z h
  have coeff0 : G.coeff 0=1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    unfold G eulerCorrection smallEuler zetaInverse
    simp only [Polynomial.eval_mul,Polynomial.eval_prod]
    have A (p : K[X]) (hp : p∈allPlaces K z) :
        (1+Polynomial.C (sieveOdds h p)*Polynomial.X^p.natDegree : ℝ[X]).eval 0=1 := by
      have H := (mem_allPlaces.mp hp).2.1.natDegree_pos.ne'
      simp [H]
    have B (p : K[X]) (hp : p∈allPlaces K z) :
        (1-Polynomial.C (residueRecip p)*Polynomial.X^p.natDegree : ℝ[X]).eval 0=1 := by
      have H := (mem_allPlaces.mp hp).2.1.natDegree_pos.ne'
      simp [H]
    simp only [prod_congr rfl A,prod_congr rfl B,prod_const_one,one_mul]
  have H := finite_linear_error (correction_majorizes z h) 0
  change |(∑ j∈range (0+1),((0+1-j:ℕ):ℝ)*G.coeff j)-((0:ℝ)+1)*G.eval 1| ≤ _ at H
  simp only [range_one,sum_singleton,Nat.sub_zero,Nat.cast_one,one_mul,zero_add,coeff0] at H
  have Ge : G.eval 1 ≤ correctionBound h := by
    have b : G.eval 1-1≤4*(correctionMajorant z h).eval (5/4) :=
      (le_abs_self _).trans (by rwa [abs_sub_comm])
    have u := majorant_uniform z h hn
    unfold correctionBound
    linarith only [b,u]
  rw [←correction_eval_cancel z h]
  exact mul_le_mul_of_nonneg_right Ge (localSieveProduct_nonneg z h)

private theorem poly_geometric (r : ℝ) (r0 : 0≤r) (r1 : r<1) (A : ℕ) :
    Tendsto (fun n : ℕ=>((n:ℝ)+1)^A*r^n) atTop (𝓝 0) := by
  have t := (tendsto_pow_const_mul_const_pow_of_lt_one A r0 r1).const_mul ((2:ℝ)^A)
  have B : Tendsto (fun n : ℕ=>((2:ℝ)^A)*((n:ℝ)^A*r^n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using t
  apply squeeze_zero' (Eventually.of_forall fun _=>by positivity) _ B
  filter_upwards [eventually_ge_atTop 1] with n n1
  rw [←mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith [show (1:ℝ)≤n by exact_mod_cast n1]) _) (by positivity)

private theorem scale_lower (h : K[X]) (hn : h≠0) :
    ∀ᶠ n : ℕ in atTop, (qK K:ℝ)^n/(4*correctionBound h*(n:ℝ)^2) ≤ scale h n := by
  have MM := (universal_mertens (K:=K)).comp ordinary_tends
  have Ep := Real.exp_pos (-Real.eulerMascheroniConstant)
  have p : 0<correctionBound h := by unfold correctionBound; positivity
  filter_upwards [MM.eventually_const_le (show Real.exp (-Real.eulerMascheroniConstant)/2<
        Real.exp (-Real.eulerMascheroniConstant) by linarith),
    eventually_ge_atTop 1] with n m nn
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have zl : (zDegree n:ℝ)≤n := by
    exact_mod_cast (show zDegree n≤n by unfold zDegree; omega)
  have Vp := (localSieveProduct_pos (zDegree n) h).le
  have U := local_mertens_lower (zDegree n) h hn
  have FV : Real.exp (-Real.eulerMascheroniConstant)/2 ≤
        (n:ℝ)*(correctionBound h*localSieveProduct (zDegree n) h) :=
    m.trans ((mul_le_mul_of_nonneg_left U (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right zl (mul_nonneg p.le Vp)))
  have FV' : 1/(2*correctionBound h*(n:ℝ)) ≤
      Real.exp Real.eulerMascheroniConstant*localSieveProduct (zDegree n) h := by
    have k := mul_le_mul_of_nonneg_left FV (Real.exp_pos Real.eulerMascheroniConstant).le
    rw [Real.exp_neg,←mul_div_assoc,mul_inv_cancel₀ (Real.exp_pos _).ne'] at k
    apply (div_le_iff₀ (by positivity)).mpr
    calc (1:ℝ) = 2*(1/2) := by norm_num
         _ ≤ 2*(Real.exp Real.eulerMascheroniConstant*((n:ℝ)*
                 (correctionBound h * localSieveProduct (zDegree n) h))) :=
             mul_le_mul_of_nonneg_left k (by norm_num)
         _ = _ := by ring
  have qpow : (qK K:ℝ)^n ≤ 2*((n:ℝ)*(Iq K n:ℝ)) := by
    exact_mod_cast Iq_lower_bound (K:=K) nn
  have Q : ((qK K:ℝ)^n)/(2*(n:ℝ))≤Iq K n := by
    apply (div_le_iff₀ (by positivity)).mpr
    exact qpow.trans_eq (by ring)
  calc _ = ((qK K:ℝ)^n/(2*(n:ℝ)))*(1/(2*correctionBound h*(n:ℝ))) := by
           rw [div_mul_div_comm,mul_one]
           congr 1
           ring
       _ ≤ _ := (mul_le_mul Q FV' (by positivity) (by positivity)).trans_eq (by unfold scale; ring)

private noncomputable def switchT (n : ℕ) := Part52PrimeBudget.cubeCut (zDegree n)

private theorem switchT_tendsto : Tendsto switchT atTop atTop := by
  have base : Tendsto Part52PrimeBudget.cubeCut atTop atTop := by
    unfold Part52PrimeBudget.cubeCut
    exact (tendsto_nat_floor_atTop (α:=ℝ)).comp
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop)
  exact base.comp ordinary_tends

private theorem switchT_room :
    ∀ᶠ n : ℕ in atTop, n+1≤21*(switchT n+1)^3 := by
  have A := ordinary_ratio.eventually_const_le (by norm_num : (1/20:ℝ)<98/1000)
  filter_upwards [A,eventually_ge_atTop 1] with n B nn
  have p : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have b : (n:ℝ) ≤ 20*(zDegree n:ℝ) := by linarith [(le_div_iff₀ p).mp B]
  have N : n≤20*zDegree n := by exact_mod_cast b
  have H := Part52PrimeBudget.cubeCut_cubes (zDegree n)
  change switchT n^3 ≤ zDegree n ∧ zDegree n+1 ≤ (switchT n+1)^3 at H
  omega

private theorem squared_error_upper (n R T : ℕ) (hr : R≤n) (ht : T≤n) :
    ((uniformSwitchedError K n R T/(qK K:ℝ)^n)*((n:ℝ)+1)^4)^2 ≤
      126*Real.exp 3*((n:ℝ)+1)^79*((qK K:ℝ)⁻¹)^T := by
  let q : ℝ := qK K
  have qp : 0<q := qK_cast_pos (K:=K)
  let P : ℝ := (T:ℝ)+((n:ℝ)+1)^4+(n:ℝ)+2+6*(R:ℝ)+3*(R:ℝ)^2+(R:ℝ)^3
  let S : ℝ := (n:ℝ)+1
  have S1 : 1≤S := by dsimp [S]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have S0 : 0≤S := by dsimp [S]; positivity
  have rR : (R:ℝ)≤n := by exact_mod_cast hr
  have rT : (T:ℝ)≤n := by exact_mod_cast ht
  have ns : (n:ℝ)≤S^4 := (by dsimp [S]; linarith : (n:ℝ)≤S).trans (by
    simpa only [pow_one] using pow_le_pow_right₀ S1 (by decide : 1≤4))
  have ss : 1≤S^4 := one_le_pow₀ S1
  have s2 : (R:ℝ)^2≤S^4 := (pow_le_pow_left₀ (Nat.cast_nonneg _) (by
    dsimp [S]; linarith) 2).trans (pow_le_pow_right₀ S1 (by decide))
  have s3 : (R:ℝ)^3≤S^4 := (pow_le_pow_left₀ (Nat.cast_nonneg _) (by
    dsimp [S]; linarith) 3).trans (pow_le_pow_right₀ S1 (by decide))
  have Pl : P≤18*S^4 := by
    change (T:ℝ)+S^4+(n:ℝ)+2+6*(R:ℝ)+3*(R:ℝ)^2+(R:ℝ)^3≤_
    linarith only [rR,rT,ns,ss,s2,s3]
  have j : q^(n-T)/q^n = (q⁻¹)^T := by
    rw [show q^n=q^(n-T)*q^T by rw [←pow_add,Nat.sub_add_cancel ht]]
    rw [div_mul_eq_div_div,div_self (pow_pos qp _).ne',one_div,inv_pow]
  let V : ℝ := (R:ℝ)+1
  have VL : V≤S := by dsimp [V,S]; linarith
  have c : ((uniformSwitchedError K n R T/q^n)*S^4)^2 =
      7*Real.exp 3*V^67*P*(q⁻¹)^T*S^8 := by
    have eq : uniformSwitchedError K n R T =
        Real.sqrt (7*V^65*q^n*(Real.exp 3*V^2*P*q^(n-T))) := rfl
    rw [eq,mul_pow,div_pow,Real.sq_sqrt (by dsimp [V,P]; positivity),
      show (S^4)^2=S^8 by rw [←pow_mul]]
    rw [show 7*Real.exp 3*V^67*P*(q⁻¹)^T*S^8 =
      7*Real.exp 3*V^67*P*(q^(n-T)/q^n)*S^8 by rw [j]]
    rw [show V^67=V^65*V^2 by rw [←pow_add]]
    field_simp [(pow_pos qp n).ne']
  rw [c]
  calc _ ≤ 7*Real.exp 3*S^67*(18*S^4)*(q⁻¹)^T*S^8 := by
        gcongr
     _ = _ := by
        change _ = 126*Real.exp 3*S^79*(q⁻¹)^T
        rw [show S^79=S^67*S^4*S^8 by rw [←pow_add,←pow_add]]
        ring

theorem normalized_budget_vanishes :
    Tendsto (fun n : ℕ=>
      (uniformSwitchedError K n (levelDegree n) (switchT n)/(qK K:ℝ)^n)*((n:ℝ)+1)^4)
      atTop (𝓝 0) := by
  let q : ℝ := qK K
  have q2 : 2≤q := qK_cast_ge_two
  have qp : 0<q := by linarith
  let r := q⁻¹
  let C : ℝ := (126*Real.exp 3)*(21:ℝ)^79
  have geom := (poly_geometric r (by dsimp [r]; positivity)
    (inv_lt_one_of_one_lt₀ (by linarith)) 237).comp switchT_tendsto
  have g : Tendsto (fun n : ℕ => Real.sqrt (C*((switchT n:ℝ)+1)^237*r^(switchT n)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_assoc,mul_zero,Real.sqrt_zero] using (geom.const_mul C).sqrt
  apply squeeze_zero' (Eventually.of_forall (fun n=>by unfold uniformSwitchedError;positivity)) _ g
  filter_upwards [switchT_room] with n tr
  let Q := uniformSwitchedError K n (levelDegree n) (switchT n)/q^n*((n:ℝ)+1)^4
  have Q0 : 0≤Q := by dsimp [Q,uniformSwitchedError]; positivity
  have L : levelDegree n≤n := by unfold levelDegree; omega
  have T : switchT n≤n := by
    have H := (Part52PrimeBudget.cubeCut_cubes (zDegree n)).1
    change switchT n^3 ≤ zDegree n at H
    have Z : zDegree n≤n := by unfold zDegree; omega
    have I : switchT n≤ switchT n^3 := by
      rcases Nat.eq_zero_or_pos (switchT n) with e|p
      · simp [e]
      · simpa only [pow_one] using Nat.pow_le_pow_right p (by decide : 1≤3)
    exact (I.trans H).trans Z
  have E := squared_error_upper (K:=K) n (levelDegree n) (switchT n) L T
  have a : (n:ℝ)+1 ≤ 21*((switchT n:ℝ)+1)^3 := by exact_mod_cast tr
  have cap : Q^2 ≤ C*((switchT n:ℝ)+1)^237*r^(switchT n) := by
    apply E.trans
    change 126*Real.exp 3*((n:ℝ)+1)^79*r^(switchT n) ≤ _
    calc _ ≤ 126*Real.exp 3*(21*((switchT n:ℝ)+1)^3)^79*r^(switchT n) := by gcongr
         _ = _ := by dsimp only [C]; rw [mul_pow,←pow_mul,show 3*79=237 by decide]; ring
  exact (Real.le_sqrt Q0 ((sq_nonneg Q).trans cap)).mpr cap

private theorem repeats_normalized_vanishes :
    Tendsto (fun n : ℕ=>(n:ℝ)^2*((qK K:ℝ)⁻¹)^(yDegree n)) atTop (𝓝 0) := by
  let r : ℝ := (qK K:ℝ)⁻¹
  have q2 : (2:ℝ)≤qK K := qK_cast_ge_two
  have yr : Tendsto (fun n : ℕ=>(yDegree n:ℝ)/n) atTop (𝓝 (386/1000)) :=
    nat_floor_ratio _ _ (by decide)
  have yt : Tendsto yDegree atTop atTop := nat_growth yr (by norm_num)
  have G := ((poly_geometric r (by dsimp [r];positivity)
    (inv_lt_one_of_one_lt₀ (by linarith)) 2).comp yt).const_mul 16
  have L : Tendsto (fun n : ℕ=>16*((yDegree n:ℝ)+1)^2*r^(yDegree n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_assoc,mul_zero] using G
  apply squeeze_zero' (Eventually.of_forall fun _=>by positivity) _ L
  filter_upwards [yr.eventually_const_le (by norm_num : (1/4:ℝ)<386/1000),
    eventually_ge_atTop 1] with n y nn
  have nr : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have e := (le_div_iff₀ nr).mp y
  have N : (n:ℝ) ≤ 4*((yDegree n:ℝ)+1) := by linarith
  have P := pow_le_pow_left₀ nr.le N 2
  have E : (4*((yDegree n:ℝ)+1))^2 = 16*((yDegree n:ℝ)+1)^2 := by ring
  rw [E] at P
  exact mul_le_mul_of_nonneg_right P (by positivity)

theorem switched_remainders_vanish (h : K[X]) (hn : h≠0) :
    Tendsto (fun n : ℕ=>
      ((((n:ℝ)+1)^2/2)*uniformSwitchedError K n (levelDegree n) (switchT n) +
        2*(qK K:ℝ)^(n-yDegree n))/scale h n) atTop (𝓝 0) := by
  let q : ℝ := qK K
  have qp : 0<q := qK_cast_pos (K:=K)
  let B (n : ℕ) := (uniformSwitchedError K n (levelDegree n) (switchT n)/q^n)*((n:ℝ)+1)^4
  let D (n : ℕ) := (n:ℝ)^2*(q⁻¹)^(yDegree n)
  let U (n : ℕ) := (((n:ℝ)+1)^2/2)*uniformSwitchedError K n (levelDegree n) (switchT n) +
        2*q^(n-yDegree n)
  let C0 := correctionBound h
  have c0 : 0<C0 := by unfold C0 correctionBound; positivity
  have U0 (n : ℕ) : 0≤U n := by dsimp [U,uniformSwitchedError]; positivity
  have B0 : Tendsto B atTop (𝓝 0) := normalized_budget_vanishes
  have D0 : Tendsto D atTop (𝓝 0) := repeats_normalized_vanishes
  have L : Tendsto (fun n=>4*C0*(B n/2+2*D n)) atTop (𝓝 0) := by
    simpa only [zero_div,mul_zero,zero_add] using ((B0.div_const 2).add (D0.const_mul 2)).const_mul (4*C0)
  change Tendsto (fun n=>U n/scale h n) atTop (𝓝 0)
  apply squeeze_zero' _ _ L
  · filter_upwards [scale_lower h hn,eventually_ge_atTop 1] with n t nn
    have pn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    exact div_nonneg (U0 n) ((div_pos (pow_pos qp _) (by positivity)).le.trans t)
  · filter_upwards [scale_lower h hn,eventually_ge_atTop 1] with n t nn
    have pn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have small : (0:ℝ)<q^n/(4*C0*(n:ℝ)^2) := div_pos (pow_pos qp _) (by positivity)
    have yl : yDegree n≤n := by unfold yDegree; omega
    have qY : q^(n-yDegree n)/q^n = (q⁻¹)^(yDegree n) := by
      rw [show q^n=q^(n-yDegree n)*q^(yDegree n) by rw [←pow_add,Nat.sub_add_cancel yl]]
      rw [div_mul_eq_div_div,div_self (pow_pos qp _).ne',one_div,inv_pow]
    have Pn : (n:ℝ)^2≤((n:ℝ)+1)^2 := pow_le_pow_left₀ pn.le (by linarith) _
    have V0 : 0≤uniformSwitchedError K n (levelDegree n) (switchT n)/q^n :=
      div_nonneg (Real.sqrt_nonneg _) (pow_nonneg qp.le _)
    calc _ ≤ U n/(q^n/(4*C0*(n:ℝ)^2)) := div_le_div_of_nonneg_left (U0 n) small t
       _ = 4*C0*((uniformSwitchedError K n (levelDegree n) (switchT n)/q^n)*
                 (((n:ℝ)+1)^2*(n:ℝ)^2)/2+2*D n) := by
          unfold U D
          rw [div_div_eq_mul_div,add_mul,add_div,show
            2*q^(n-yDegree n)*(4*C0*(n:ℝ)^2)/q^n = 4*C0*(2*(n:ℝ)^2*(q⁻¹)^(yDegree n)) by
              rw [←qY]
              ring]
          ring
       _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply add_le_add_left
          apply div_le_div_of_nonneg_right _ (by norm_num)
          unfold B
          apply mul_le_mul_of_nonneg_left _ V0
          rw [show ((n:ℝ)+1)^4=((n:ℝ)+1)^2*((n:ℝ)+1)^2 by rw [←pow_add]]
          exact mul_le_mul_of_nonneg_left Pn (by positivity)

/-- The fixed-shift switched analytic hypothesis in the 0.5207 gate
is automatic at the actual 0.49999 switch schedule. This does not
assume or imply the separate main-sieve BV or signed lambda estimate. -/
theorem actual_switched_budget (h : K[X]) (hn : h≠0) :
    ∀ᶠ n in atTop, Part55ChenThreshold.switchedCount h n ≤
      (switchedModel+tolerance)*scale h n := by
  have t := (switch_main_ratio h hn).add (switched_remainders_vanish h hn)
  rw [add_zero] at t
  have tpos : 0 < tolerance := by norm_num [tolerance]
  have lim := t.eventually_le_const (lt_add_of_pos_right switchedModel tpos)
  have large := switchT_tendsto.eventually_ge_atTop
    (max 500 (⌈224*Real.log (qK K)⌉₊))
  filter_upwards [lim,large,eventually_ge_atTop (h.natDegree+1),eventually_ge_atTop 1,
    scale_lower h hn] with n an T0 nh nn low
  have cube := (Part52PrimeBudget.cubeCut_cubes (zDegree n)).1
  change switchT n^3≤zDegree n at cube
  have Tbig := le_trans (le_max_left 500 _) T0
  have lg : 224*Real.log (qK K) ≤ switchT n := by
    have le := (le_max_right 500 _).trans T0
    exact Nat.le_ceil _ |>.trans (by exact_mod_cast le)
  have t2 : 2≤ switchT n := by omega
  have tr : 6*switchT n≤zDegree n := by
    have I := Nat.mul_le_mul_right (switchT n) (show 6≤(switchT n)^2 by nlinarith)
    have I' : 6*switchT n≤(switchT n)^3 := by simpa only [pow_succ] using I
    exact I'.trans cube
  have ty : 100000*switchT n≤n := by
    have Z : zDegree n≤n := by unfold zDegree; omega
    have H := Nat.mul_le_mul_right (switchT n) (show 100000≤(switchT n)^2 by nlinarith)
    exact (by simpa only [pow_succ] using H : 100000*switchT n≤(switchT n)^3).trans (cube.trans Z)
  have ly : 2*radius n≤levelDegree n := by unfold radius levelDegree; omega
  have lv : 100000*levelDegree n≤49999*n := by unfold levelDegree; omega
  have Z0 : 0<zDegree n := by omega
  have YZ : zDegree n≤yDegree n := by unfold zDegree yDegree; omega
  have Cut : cutoff n≤n := by unfold cutoff; omega
  have Ana := marked_actual_upper h (show h.natDegree<n by omega) Cut Z0 YZ
    (L:=radius n) ly t2 tr cube lg (by omega) ty lv
  have mainCount : Part55ChenThreshold.switchedCount h n =
      ((marked n (zDegree n) (yDegree n) h).card:ℝ) := by
    rw [Part55ChenThreshold.switchedCount,←sum_filter,marked,sum_const,nsmul_eq_mul,mul_one]
  have sc : 0<scale h n := (div_pos (pow_pos (qK_cast_pos (K:=K)) _)
    (by have q : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
        unfold correctionBound; positivity)).trans_le low
  rw [mainCount]
  apply (div_le_iff₀ sc).mp
  have A := div_le_div_of_nonneg_right Ana sc.le
  rw [add_assoc,add_div] at A
  exact A.trans (by simpa only [Pi.add_apply] using an)

end SuperPolyChar2.Part55ActualSwitched

#print axioms SuperPolyChar2.Part55ActualSwitched.switch_main_ratio
#print axioms SuperPolyChar2.Part55ActualSwitched.switched_remainders_vanish
#print axioms SuperPolyChar2.Part55ActualSwitched.actual_switched_budget
