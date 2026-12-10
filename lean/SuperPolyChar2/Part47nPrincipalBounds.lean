import SuperPolyChar2.Part41dMarkedBins
import SuperPolyChar2.Part47mWeilCoefficientRate
import SuperPolyChar2.Part39dWitnessParameters
import SuperPolyChar2.Part47n2PrincipalEuler

/-! # Uniform bounds for the local factors of the principal L-series -/

namespace SuperPolyChar2.Part47n

open Filter Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Topology Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def principalEuler (m : K[X]) : ℂ[X] :=
  ∏ P ∈ irredSuppK m, (1-X^P.natDegree)

private theorem square_sum (k : ℕ) : (∑ d ∈ Icc 1 k, 1/(d:ℝ)^2) ≤ 2-2/((k:ℝ)+1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega : 1≤k+1)]
    push_cast
    have hp : (0:ℝ) < k+1 := by positivity
    have hp' : (0:ℝ) < (k+1:ℝ)+1 := by positivity
    have he : 1/((k:ℝ)+1)^2 ≤ 2/((k:ℝ)+1)-2/((k:ℝ)+1+1) := by
      field_simp [hp.ne',hp'.ne']
      nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    linarith

/-- Summation by irreducible degree uses the exact prime-count upper bound.
The extra reciprocal degree ensures a bounded sum even at radius q^(-1/2). -/
private theorem reciprocal_degree_sum (m : K[X]) (hm : m ≠ 0) {r : ℝ}
    (hs : (qK K:ℝ)*r^2 ≤ 1) :
    ∑ P ∈ irredSuppK m, (r^P.natDegree)^2/(P.natDegree:ℝ) ≤ 2 := by
  classical
  let S := irredSuppK m
  have degs : ∀ P∈S, P.natDegree∈Icc 1 m.natDegree := fun _ hp =>
    mem_Icc.mpr ⟨(irreducible_of_mem_irredSuppK hp).natDegree_pos,
      natDegree_le_of_dvd ((mem_irredSuppK_iff hm).mp hp).2.2 hm⟩
  rw [←sum_fiberwise_of_maps_to degs]
  refine (sum_le_sum ?_).trans ((square_sum m.natDegree).trans (sub_le_self _ (by positivity)))
  intro d hd
  have pos := (mem_Icc.mp hd).1
  have dr : (0:ℝ)<d := by exact_mod_cast pos
  let T := S.filter fun P => P.natDegree=d
  have sub : T ⊆ monicIrredFinsetK K d := by
    intro P hp
    obtain ⟨hP,hdeg⟩ := mem_filter.mp hp
    exact mem_monicIrredFinsetK_iff.mpr ⟨monic_of_mem_irredSuppK hP,irreducible_of_mem_irredSuppK hP,hdeg⟩
  have H : (d:ℝ)*T.card ≤ (qK K:ℝ)^d := by
    exact_mod_cast (Nat.mul_le_mul_left d (card_le_card sub)).trans (Iq_upper_bound (K:=K) pos)
  have hw : (qK K:ℝ)^d*(r^d)^2 ≤ 1 := by
    have h := pow_le_one₀ (show 0≤(qK K:ℝ)*r^2 by positivity) hs (n:=d)
    simpa only [mul_pow, ←pow_mul, Nat.mul_comm 2 d] using h
  change (∑ P ∈ T, (r^P.natDegree)^2/(P.natDegree:ℝ)) ≤ 1/(d:ℝ)^2
  rw [sum_congr rfl (g:=fun _ => (r^d)^2/(d:ℝ)) (fun p hp => by rw [(mem_filter.mp hp).2]), sum_const,nsmul_eq_mul]
  rw [←mul_div_assoc, div_le_div_iff₀ dr (sq_pos_of_pos dr), one_mul]
  nlinarith only [mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right H (sq_nonneg (r^d))).trans hw) dr.le]

/-- Weighted Cauchy--Schwarz bounds the entire sum on the closed square-root
disc using the degree budget of the distinct prime divisors of the modulus. -/
theorem prime_divisor_radius_sum (m : K[X]) (hm : m ≠ 0) {r : ℝ}
    (hs : (qK K:ℝ)*r^2 ≤ 1) :
    ∑ P ∈ irredSuppK m, r^P.natDegree ≤ Real.sqrt (2*m.natDegree) := by
  classical
  let S := irredSuppK m
  let a (P : K[X]) := Real.sqrt (P.natDegree:ℝ)
  let b (P : K[X]) := r^P.natDegree/a P
  have dp {P} (hp : P∈S) : 0<(P.natDegree:ℝ) := by exact_mod_cast (irreducible_of_mem_irredSuppK hp).natDegree_pos
  have ap {P} (hp : P∈S) : 0<a P := Real.sqrt_pos.mpr (dp hp)
  have a2 (P : K[X]) : a P^2 = P.natDegree := Real.sq_sqrt (Nat.cast_nonneg _)
  have pair (P) (hp:P∈S) : a P*b P = r^P.natDegree := by
    dsimp only [b];field_simp [(ap hp).ne']
  have A : (∑ P ∈ S, a P^2) ≤ (m.natDegree:ℝ) := by
    simp_rw [a2]
    by_cases empty : S.Nonempty
    · obtain ⟨p,hp⟩ := empty
      have h := Part41d.row_bin_budget hm hp
      rw [Finset.sum_erase_add _ _ hp] at h
      exact_mod_cast h
    · rw [not_nonempty_iff_eq_empty.mp empty];simp
  have B : (∑ P∈S,(b P)^2) ≤ 2 := by
    simpa only [b,div_pow,a2] using reciprocal_degree_sum m hm hs
  have cs := Finset.sum_mul_sq_le_sq_mul_sq S a b
  rw [sum_congr rfl pair] at cs
  exact Real.le_sqrt_of_sq_le (cs.trans (by
    simpa only [mul_comm (m.natDegree:ℝ) 2] using mul_le_mul A B
      (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)))

/-- Absolute value of the Euler factor polynomial and its inverse on the
whole critical disc. The reciprocal estimate in particular excludes zeros. -/
theorem principal_euler_circle {m : K[X]} (hm : m ≠ 0) {z : ℂ}
    (hr : (qK K:ℝ)*‖z‖^2 ≤ 1) :
    (principalEuler m).eval z ≠ 0 ∧
    ‖(principalEuler m).eval z‖ ≤ Real.exp (Real.sqrt (2*m.natDegree)) ∧
    ‖(principalEuler m).eval z‖⁻¹ ≤ Real.exp (4*Real.sqrt (2*m.natDegree)) := by
  classical
  let r := ‖z‖
  have r0 : 0≤r := norm_nonneg _
  have rsmall : r ≤ 3/4 := by
    have q2 := qK_cast_ge_two (K:=K)
    change (qK K:ℝ)*r^2≤1 at hr
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right q2 (sq_nonneg r),sq_nonneg (r-3/4)]
  let S := irredSuppK m
  have degpos {P} (hp : P∈S) := (irreducible_of_mem_irredSuppK hp).natDegree_pos
  have R {P} (hp : P∈S) : r^P.natDegree ≤ 3/4 := by
    have h := pow_le_pow_of_le_one r0 (by linarith : r≤1) (degpos hp)
    simpa only [pow_one] using h.trans (by simpa only [pow_one] using rsmall)
  have low {P} (hp : P∈S) : 1-r^P.natDegree ≤ ‖1-z^P.natDegree‖ := by
    simpa only [norm_one,norm_pow,r] using norm_sub_norm_le (1:ℂ) (z^P.natDegree)
  have nz {P} (hp : P∈S) : 0 < ‖1-z^P.natDegree‖ := by linarith [low hp,R hp]
  have ev : (principalEuler m).eval z = ∏ P ∈ S,(1-z^P.natDegree) := by
    simp [principalEuler,S,Polynomial.eval_prod]
  have sum := prime_divisor_radius_sum m hm hr
  have a (P : K[X]) : ‖1-z^P.natDegree‖ ≤ Real.exp (r^P.natDegree) := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_pow]
    linarith [Real.add_one_le_exp (r^P.natDegree)]
  have b (P : K[X]) (hp : P∈S) : ‖1-z^P.natDegree‖⁻¹ ≤ Real.exp (4*r^P.natDegree) := by
    have u := R hp
    have p : 0<1-r^P.natDegree := by linarith
    refine ((inv_le_inv₀ (nz hp) p).mpr (low hp)).trans ?_
    have hx := Real.one_sub_inv_le_log_of_pos p
    have hrec : (1-r^P.natDegree)⁻¹ ≤ 1+4*r^P.natDegree := by
      rw [inv_le_iff_one_le_mul₀ p]
      nlinarith [mul_nonneg (pow_nonneg r0 P.natDegree) (show 0≤3-4*r^P.natDegree by linarith)]
    apply (Real.log_le_iff_le_exp (inv_pos.mpr p)).mp
    rw [Real.log_inv]
    linarith
  rw [ev]
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun P hp => norm_pos_iff.mp (nz hp)),?_,?_⟩
  · rw [norm_prod]
    calc _ ≤ ∏ P ∈ S,Real.exp (r^P.natDegree) := prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun P _=>a P)
         _ ≤ _ := by rw [←Real.exp_sum];exact Real.exp_le_exp.mpr sum
  · rw [norm_prod, ←Finset.prod_inv_distrib]
    calc _ ≤ ∏ P ∈ S, Real.exp (4*r^P.natDegree) := prod_le_prod₀ (fun _ _=>inv_nonneg.mpr (norm_nonneg _)) b
         _ ≤ _ := by rw [←Real.exp_sum,←mul_sum];exact Real.exp_le_exp.mpr (by linarith)

/-- At any radius below the critical circle the numerator of a principal
squared character has just the rational zeta denominator. -/
theorem principal_square_numerator {m : K[X]} (hm : m ≠ 0) {z : ℂ}
    (hr : (qK K:ℝ)*‖z‖^2 < 1) :
    ‖(principalEuler m).eval (z^2)/(1-(qK K:ℂ)*z^2)‖ ≤
      Real.exp (Real.sqrt (2*m.natDegree)) * (1-(qK K:ℝ)*‖z‖^2)⁻¹ := by
  have q2 := qK_cast_ge_two (K:=K)
  have r0 := norm_nonneg z
  have rs : ‖z‖^2 ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_right q2 (sq_nonneg ‖z‖),hr,sq_nonneg ‖z‖]
  have hs : (qK K:ℝ)*‖z^2‖^2 ≤ 1 := by
    rw [norm_pow]
    refine (mul_le_mul_of_nonneg_left (?_ : (‖z‖^2)^2 ≤ ‖z‖^2) (Nat.cast_nonneg _)).trans hr.le
    simpa only [sq] using mul_le_mul_of_nonneg_left rs (sq_nonneg ‖z‖) |>.trans_eq (mul_one _)
  have hLow : 1-(qK K:ℝ)*‖z‖^2 ≤ ‖1-(qK K:ℂ)*z^2‖ := by
    have nn : ‖(qK K:ℂ)*z^2‖ = (qK K:ℝ)*‖z‖^2 := by
      rw [Complex.norm_mul,Complex.norm_natCast,norm_pow]
    calc _ = ‖(1:ℂ)‖-‖(qK K:ℂ)*z^2‖ := by rw [norm_one,nn]
         _ ≤ _ := norm_sub_norm_le ..
  have pos : 0 < 1-(qK K:ℝ)*‖z‖^2 := sub_pos.mpr hr
  rw [norm_div,div_eq_mul_inv]
  exact mul_le_mul (principal_euler_circle hm hs).2.1 ((inv_le_inv₀ (pos.trans_le hLow) pos).mpr hLow)
    (inv_nonneg.mpr (norm_nonneg _)) (Real.exp_pos _).le

open Part47c Part47j

omit [Fintype K] [CharP K 2] in
private theorem principalEuler_series (m : K[X]) :
    ((principalEuler m : ℂ[X]) : PowerSeries ℂ) =
      ∏ P ∈ irredSuppK m, (1-PowerSeries.X^P.natDegree : PowerSeries ℂ) := by
  classical
  change Polynomial.coeToPowerSeries.ringHom (∏ P ∈ irredSuppK m,(1-X^P.natDegree : ℂ[X])) = _
  simp only [map_prod,map_sub,map_one,map_pow,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_X]

/-- The principal Liouville series, with both finite Euler polynomials
and the exact linear and quadratic zeta factors. -/
theorem principal_liouville_finite_euler {m : K[X]} (hm : m.Monic)
    (χ : PolynomialCharacter m) (principal : χ.IsPrincipal) :
    weightedSeries χ Part34.lamK * ((principalEuler m : ℂ[X]) : PowerSeries ℂ) *
        (1-PowerSeries.C (qK K:ℂ)*PowerSeries.X^2) =
      PowerSeries.expand 2 (by decide) ((principalEuler m : ℂ[X]) : PowerSeries ℂ) *
        (1-PowerSeries.C (qK K:ℂ)*PowerSeries.X) := by
  have sqp : (Part46l.sqChar χ).IsPrincipal := by
    intro F hF
    change χ.value F^2=1
    rw [principal F hF,one_pow]
  have h := Part47n2.principal_euler hm (Part46l.sqChar χ) sqp
  rw [←principalEuler_series] at h
  have doubled := congrArg (PowerSeries.expand (R:=ℂ) 2 (by decide)) h
  simp only [map_mul,map_sub,map_one,PowerSeries.expand_C,PowerSeries.expand_X] at doubled
  have mu := Part47n2.principal_mobius_finite_euler hm χ principal
  rw [←principalEuler_series] at mu
  change weightedSeries χ lambdaK * _ * _ = _
  rw [liouville_series,←doubled,←mu]
  ring

/-- Cauchy's estimate for the reciprocal of the principal Euler product
with its zeta numerator retained. -/
theorem principal_mobius_circle {m : K[X]} (hm : m.Monic) (χ : PolynomialCharacter m)
    (principal : χ.IsPrincipal) {ρ : ℝ} (hρ : 0<ρ)
    (hsmall : Real.sqrt (qK K)*ρ<1) (k : ℕ) :
    ‖weightedCoeff χ muK k‖ ≤
      ((1+(qK K:ℝ))*Real.exp (4*Real.sqrt (2*m.natDegree)))/ρ^k := by
  let q : ℝ := qK K
  let p : ℂ[X] := 1-C (qK K:ℂ)*X
  let b := principalEuler m
  have qpos : 0<q := qK_cast_pos (K:=K)
  have rs : ρ≤1 := by
    have rt : 1≤Real.sqrt q := Real.one_le_sqrt.mpr (by linarith [qK_cast_ge_two (K:=K)])
    change Real.sqrt q*ρ<1 at hsmall
    nlinarith [mul_le_mul_of_nonneg_right rt hρ.le]
  have full {z : ℂ} (hz : ‖z‖≤ρ) : (qK K:ℝ)*‖z‖^2 ≤ 1 := by
    have a : Real.sqrt q*‖z‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg q)).trans hsmall.le
    have ha : 0 ≤ Real.sqrt q*‖z‖ := mul_nonneg (Real.sqrt_nonneg q) (norm_nonneg _)
    have e := mul_self_le_mul_self ha a
    calc _ = (Real.sqrt q*‖z‖)*(Real.sqrt q*‖z‖) := by
                change q*‖z‖^2 = _
                calc _ = (Real.sqrt q)^2*‖z‖^2 := by rw [Real.sq_sqrt qpos.le]
                     _ = _ := by ring
         _ ≤ _ := by simpa using e
  have b0 : b.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact (principal_euler_circle (m:=m) hm.ne_zero (z:=0) (by simp)).1
  have id : (b : PowerSeries ℂ) * weightedSeries χ muK = (p : PowerSeries ℂ) := by
    rw [mul_comm,show b=principalEuler m from rfl,principalEuler_series,
      Part47n2.principal_mobius_finite_euler hm χ principal]
    simp only [p,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,Polynomial.coe_one]
  have hj := Part47i.rational_jet b0 _ id k
  have hd : DiffContOnCl ℂ (fun z => p.eval z/b.eval z) (Metric.ball 0 ρ) := by
    apply DifferentiableOn.diffContOnCl
    apply p.differentiable.differentiableOn.div b.differentiable.differentiableOn
    intro z hz
    apply (principal_euler_circle hm.ne_zero (full (z:=z) ?_)).1
    simpa [closure_ball _ hρ.ne',Metric.mem_closedBall,dist_zero_right] using hz
  have bound (z : ℂ) (hz : z∈Metric.sphere (0:ℂ) ρ) :
      ‖p.eval z / b.eval z‖ ≤ (1+q)*Real.exp (4*Real.sqrt (2*m.natDegree)) := by
    have hzρ : ‖z‖=ρ := by simpa [Metric.mem_sphere,dist_zero_right] using hz
    have num : ‖p.eval z‖ ≤ 1+q := by
      simp only [p,eval_sub,eval_one,eval_mul,eval_C,eval_X]
      apply (norm_sub_le _ _).trans
      rw [norm_one,Complex.norm_mul,Complex.norm_natCast,hzρ]
      exact add_le_add_right (by simpa using mul_le_mul_of_nonneg_left rs qpos.le) _
    rw [norm_div,div_eq_mul_inv]
    exact mul_le_mul num (principal_euler_circle hm.ne_zero (full hzρ.le)).2.2
      (inv_nonneg.mpr (norm_nonneg _)) (by linarith)
  rw [←coeff_weightedSeries,hj,norm_mul,norm_inv,Complex.norm_natCast,mul_comm,←div_eq_mul_inv]
  rw [div_le_iff₀ (by positivity : 0<(k.factorial:ℝ))]
  calc _ ≤ _ := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hρ hd bound
       _ = _ := by dsimp only [q]; ring

/-- A common degree threshold works for every principal modulus, including
the unit modulus, and all coefficient indices in the ambient box. -/
theorem principal_mobius_coefficients :
    ∀ᶠ N : ℕ in atTop, ∀ {m : K[X]}, m.Monic → m.natDegree≤N →
      ∀ (χ : PolynomialCharacter m), χ.IsPrincipal → ∀ k : ℕ, k≤N →
      ‖weightedCoeff χ muK k‖ ≤ (qK K:ℝ)^((k:ℝ)/2+5*N*Part47f.rate N) := by
  let q : ℝ := qK K
  have hq : 1<q := by dsimp only [q]; linarith [qK_cast_ge_two (K:=K)]
  filter_upwards [Part47m.eventual_circle q hq,Part39d.log_le_sqrt_eventually 9,
    eventually_ge_atTop ((qK K)^2),eventually_ge_atTop 2] with N H logBound Nq Ntwo
  dsimp only at H
  intro m hm hN χ principal k hk
  apply (principal_mobius_circle hm χ principal H.1 H.2.1 k).trans
  apply LE.le.trans _ (H.2.2.2.2 k hk)
  apply div_le_div_of_nonneg_right _ (pow_nonneg H.1.le _)
  have nr : 0≤(N:ℝ) := Nat.cast_nonneg N
  have logpos : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have root := Real.sq_sqrt nr
  have qs : q ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by dsimp only [q]; exact_mod_cast Nq)
  have ms : Real.sqrt (2*m.natDegree) ≤ 2*Real.sqrt N := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · have d : (m.natDegree:ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
  have cost : 9*Real.sqrt (N:ℝ) ≤ 7*N/Real.log N := by
    rw [le_div_iff₀ logpos]
    nlinarith [mul_le_mul_of_nonneg_left logBound (Real.sqrt_nonneg (N:ℝ))]
  calc _ ≤ Real.exp q * Real.exp (4*Real.sqrt (2*m.natDegree)) := by
             apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
             linarith [Real.add_one_le_exp q]
       _ ≤ _ := by rw [←Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

theorem principal_liouville_coefficients :
    ∀ᶠ N : ℕ in atTop, ∀ {m : K[X]}, m.Monic → m.natDegree≤N →
      ∀ (χ : PolynomialCharacter m), χ.IsPrincipal → ∀ k : ℕ, k≤N →
      ‖weightedCoeff χ Part34.lamK k‖ ≤ (qK K:ℝ)^((k:ℝ)/2+6*N*Part47f.rate N) := by
  have hq : 1 < (qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  filter_upwards [principal_mobius_coefficients (K:=K),Part47m.cardinal_factor _ hq] with N H cost
  intro m hm hN χ principal k hk
  have T := liouville_of_mobius_bounds χ k (5*N*Part47f.rate N)
    (fun j hj => H hm hN χ principal j (hj.trans hk))
  have hc : ((k/2+1:ℕ):ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast (show k/2+1 ≤ N+1 by omega)
  apply T.trans
  calc _ ≤ (qK K:ℝ)^((N:ℝ)*Part47f.rate N) * (qK K:ℝ)^((k:ℝ)/2+5*N*Part47f.rate N) :=
             mul_le_mul_of_nonneg_right (hc.trans cost) (by positivity)
       _ = _ := by rw [←Real.rpow_add (qK_cast_pos (K:=K))]; congr 1; ring

end SuperPolyChar2.Part47n
