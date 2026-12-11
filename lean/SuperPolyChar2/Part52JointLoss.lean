import SuperPolyChar2.Part52ActualInputRows

/-! # The joint replacement spends both density factors -/
namespace SuperPolyChar2.Part52JointLoss
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part52LocalDensity Part52ActualJointModel Part52ActualInputRows Part52JointBinBound
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem input_product (u : ℕ) (hu : 1≤u) :
    (∏ P∈primeBand K 1 u,(1-localProb P)) ≤ Real.exp 4/(u:ℝ) := by
  have p0 (P : K[X]) : 0≤1-localProb P := by
    unfold localProb
    have q : (2:ℝ)≤qK K := qK_cast_ge_two
    apply sub_nonneg.mpr
    exact pow_le_one₀ (by positivity) ((inv_le_one₀ (by linarith : (0:ℝ)<qK K)).mpr (by linarith))
  have eq : (∑ P∈primeBand K 1 u,localProb P) =
      ∑ j∈Icc 1 u,(Iq K j:ℝ)/(qK K:ℝ)^j := by
    unfold primeBand
    rw [sum_biUnion]
    · apply sum_congr rfl
      intro j _
      rw [sum_congr rfl (fun P hP => by rw [localProb,(mem_monicIrredFinsetK_iff.mp hP).2.2])]
      simp [Iq,nsmul_eq_mul,inv_pow,div_eq_mul_inv]
    · intro i _ j _ ne
      apply disjoint_left.mpr
      intro P hi hj
      exact ne ((mem_monicIrredFinsetK_iff.mp hi).2.2.symm.trans
        (mem_monicIrredFinsetK_iff.mp hj).2.2)
  have lb := Part32c.sum_Iq_div_qpow_ge (K:=K) (jMin:=1) (by decide) hu
  simp only [Nat.cast_one,div_one] at lb
  rw [←eq] at lb
  have up : Real.log (u:ℝ)≤Real.log ((u+1:ℕ):ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0<u by omega)) (by exact_mod_cast Nat.le_succ u)
  calc
    _ ≤ ∏ P∈primeBand K 1 u,Real.exp (-localProb P) := by
      exact prod_le_prod₀ (fun P _ => p0 P) (fun P _ => by
        convert Real.add_one_le_exp (-localProb P) using 1; ring)
    _ = Real.exp (-(∑ P∈primeBand K 1 u,localProb P)) := by rw [←sum_neg_distrib,Real.exp_sum]
    _ ≤ Real.exp (4-Real.log (u:ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_sub,Real.exp_log (by exact_mod_cast (show 0<u by omega))]

theorem loss_le {h : K[X]} (h0 : h≠0) {u z : ℕ} (hu : 1≤u)
    (hz : max 2 (h.natDegree+1)≤z) (k d : ℕ) :
    loss h u z k d ≤ (Real.exp (Real.log ((max 2 (h.natDegree+1):ℕ):ℝ)+12)) *
      ((1+rate 3 d)*rate 4 k)/((u:ℝ)*(z:ℝ)) := by
  have dp : 0≤densityProduct h z := (by positivity : (0:ℝ)≤_).trans (density_bounds h0 hz).1
  have s₃ : 0≤rate 3 d := by unfold rate; positivity
  have s₄ : 0≤rate 4 k := by unfold rate; positivity
  unfold loss
  have H := mul_le_mul ((density_bounds h0 hz).2) (input_product (K:=K) u hu)
    (by
      apply prod_nonneg
      intro P _
      unfold localProb
      have q : (2:ℝ)≤qK K := qK_cast_ge_two
      exact sub_nonneg.mpr (pow_le_one₀ (by positivity)
        ((inv_le_one₀ (by linarith : (0:ℝ)<qK K)).mpr (by linarith))))
    (by positivity)
  apply (show densityProduct h z * (1+rate 3 d) *
      (∏ P∈primeBand K 1 u,(1-localProb P))*rate 4 k =
      (densityProduct h z*(∏ P∈primeBand K 1 u,(1-localProb P)))*((1+rate 3 d)*rate 4 k) from by ring).le.trans
  apply (mul_le_mul_of_nonneg_right H (by positivity)).trans_eq
  rw [show Real.log ((max 2 (h.natDegree+1):ℕ):ℝ)+12 =
    (Real.log ((max 2 (h.natDegree+1):ℕ):ℝ)+8)+4 by ring]
  rw [Real.exp_add (Real.log ((max 2 (h.natDegree+1):ℕ):ℝ)+8) 4]
  ring


open Filter
open scoped Topology

theorem rate_tendsto (C : ℝ) : Tendsto (rate C) atTop (𝓝 0) := by
  have hl : Tendsto (fun k : ℕ => (1/2:ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have E : Tendsto (fun k : ℕ => (4/3:ℝ)*Real.exp (4*C)*(1/2:ℝ)^(2*k+2)) atTop (𝓝 0) := by
    have H := (hl.mul hl).const_mul ((4/3:ℝ)*Real.exp (4*C)*(1/2:ℝ)^2)
    simp only [mul_zero] at H
    convert H using 1
    ext k
    rw [show 2*k+2 = (k+k)+2 by omega, pow_add, pow_add]
    ring
  unfold rate
  simpa only [Function.comp_apply,mul_zero] using (Real.continuous_exp.continuousAt.tendsto.comp E).mul E

theorem loss_tendsto {h : K[X]} (h0 : h≠0) (u z k d : ℕ→ℕ)
    (up : ∀ᶠ n in atTop,1≤u n)
    (zp : ∀ᶠ n in atTop,max 2 (h.natDegree+1)≤z n)
    (dg : Tendsto d atTop atTop)
    (decay : Tendsto (fun n : ℕ => ((n:ℝ)/(u n:ℝ))*rate 4 (k n)) atTop (𝓝 0)) :
    Tendsto (fun n => ((qK K:ℝ)^n*loss h (u n) (z n) (k n) (d n))*(z n:ℝ)/(Iq K n:ℝ))
      atTop (𝓝 0) := by
  let C := Real.exp (Real.log ((max 2 (h.natDegree+1):ℕ):ℝ)+12)
  have R : Tendsto (fun n => (1+rate 3 (d n))) atTop (𝓝 1) := by
    simpa only [add_zero, Function.comp_apply] using ((rate_tendsto 3).comp dg).const_add 1
  have L := (R.mul decay).const_mul (2*C)
  simp only [mul_zero] at L
  have rate0 (a : ℝ) (j : ℕ) : 0≤rate a j := by unfold rate; positivity
  have local0 (P : K[X]) : 0≤1-localProb P := by
    unfold localProb
    have q : (2:ℝ)≤qK K := qK_cast_ge_two
    exact sub_nonneg.mpr (pow_le_one₀ (by positivity)
      ((inv_le_one₀ (by linarith : (0:ℝ)<qK K)).mpr (by linarith)))
  apply squeeze_zero' ?_ ?_ L
  · filter_upwards [zp] with n zz
    have dp := (show (0:ℝ)≤_ from by positivity).trans (density_bounds h0 zz).1
    have pt : 0≤∏ P∈primeBand K 1 (u n),(1-localProb P) := prod_nonneg fun P _ => local0 P
    have h3 := rate0 3 (d n)
    have h4 := rate0 4 (k n)
    unfold loss
    positivity
  · filter_upwards [up,zp,eventually_ge_atTop (1:ℕ)] with n un zn nn
    let I : ℝ := Iq K n
    let Q : ℝ := (qK K:ℝ)^n
    let N : ℝ := n
    let U : ℝ := u n
    let Z : ℝ := z n
    let G := (1+rate 3 (d n))*rate 4 (k n)
    have Qp : 0<Q := pow_pos qK_cast_pos _
    have Upos : 0<U := by dsimp [U]; exact_mod_cast (show 0<u n by omega)
    have Zpos : 0<Z := by dsimp [Z]; exact_mod_cast (show 0<z n by omega)
    have Npos : 0<N := by dsimp [N]; exact_mod_cast (show 0<n by omega)
    have B : Q≤2*(N*I) := by dsimp [Q,N,I]; exact_mod_cast Iq_lower_bound (K:=K) nn
    have Ipos : 0<I := by
      by_contra! a
      have b := mul_nonpos_of_nonneg_of_nonpos Npos.le a
      linarith only [B,Qp,b]
    have g0 : 0≤G := mul_nonneg (by linarith [rate0 3 (d n)]) (rate0 4 (k n))
    have C0 : 0≤C := by dsimp [C]; positivity
    change Q*loss h (u n) (z n) (k n) (d n)*Z/I ≤ _
    calc
      _ ≤ (Q*(C*G/(U*Z))*Z)/I := by gcongr; exact loss_le h0 un zn _ _
      _ = (Q/I)*(C*G/U) := by field_simp [Upos.ne',Zpos.ne',Ipos.ne']
      _ ≤ (2*N)*(C*G/U) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply (div_le_iff₀ Ipos).mpr
        linarith only [B]
      _ = _ := by dsimp [G,N,U]; ring

end SuperPolyChar2.Part52JointLoss
#print axioms SuperPolyChar2.Part52JointLoss.input_product
#print axioms SuperPolyChar2.Part52JointLoss.loss_le
#print axioms SuperPolyChar2.Part52JointLoss.loss_tendsto

