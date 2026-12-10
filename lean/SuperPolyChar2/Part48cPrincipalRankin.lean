import SuperPolyChar2.Part47nPrincipalBounds

/-! # Real weighted coefficient estimates for the principal character

Every estimate below comes from formal coefficient recurrences and real
nonnegative weights. At the critical weight the two parity classes of the
Liouville numerator differ by a factor of the square root of the field size.
-/

namespace SuperPolyChar2.Part48c

open Finset Filter Polynomial Char2Chowla.Part27a1
open Part47c Part47j
open scoped Classical Topology

private theorem remove_factor (S : PowerSeries ℂ) {j : ℕ} (hj : 0<j)
    {x C : ℝ} (hx : 0<x) (hx1 : x<1) (hC : 0≤C)
    (H : ∀ n, ‖PowerSeries.coeff n ((1-PowerSeries.X^j)*S)‖*x^n ≤ C) :
    ∀ n, ‖PowerSeries.coeff n S‖*x^n ≤ C/(1-x^j) := by
  have hr := pow_lt_one₀ hx.le hx1 hj.ne'
  have hpos := sub_pos.mpr hr
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hb := H n
    rw [sub_mul,one_mul,map_sub,PowerSeries.coeff_X_pow_mul'] at hb
    by_cases h : j≤n
    · rw [ite_eq_left h] at hb
      have hstep := ih (n-j) (by omega)
      have hsplit : x^n = x^(n-j)*x^j := by rw [←pow_add,Nat.sub_add_cancel h]
      have htri := norm_sub_norm_le (PowerSeries.coeff n S) (PowerSeries.coeff (n-j) S)
      have htri' := mul_le_mul_of_nonneg_right htri (pow_nonneg hx.le n)
      have hprev : ‖PowerSeries.coeff (n-j) S‖*x^n ≤ C/(1-x^j)*x^j := by
        rw [hsplit,←mul_assoc]
        exact mul_le_mul_of_nonneg_right hstep (pow_nonneg hx.le _)
      calc _ ≤ C+C/(1-x^j)*x^j := by linarith only [htri',hprev,hb,sub_mul (‖PowerSeries.coeff n S‖) (‖PowerSeries.coeff (n-j) S‖) (x^n)]
           _ = _ := by field_simp;ring
    · simp only [ite_eq_right h,sub_zero] at hb
      exact hb.trans ((le_div_iff₀ hpos).mpr (by nlinarith [mul_nonneg hC (pow_nonneg hx.le j)]))

private theorem remove_factors {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (hd : ∀ i∈s, 0<d i) {x C : ℝ} (hx : 0<x) (hx1 : x<1) (hC : 0≤C)
    (S : PowerSeries ℂ)
    (H : ∀ n, ‖PowerSeries.coeff n ((∏ i∈s,(1-PowerSeries.X^(d i) : PowerSeries ℂ))*S)‖ * x^n ≤ C) :
    ∀ n, ‖PowerSeries.coeff n S‖*x^n ≤ C*∏ i∈s, (1-x^(d i))⁻¹ := by
  classical
  induction s using Finset.induction_on generalizing S with
  | empty => simpa using H
  | @insert i t hi ih =>
    let A : PowerSeries ℂ := (1-PowerSeries.X^(d i))*S
    have he : ∀ n, ‖PowerSeries.coeff n ((∏ k∈t,(1-PowerSeries.X^(d k) : PowerSeries ℂ))*A)‖*x^n ≤ C := by
      intro n
      simpa only [A,prod_insert hi,mul_assoc,mul_comm,mul_left_comm] using H n
    have hpos (k) (hk:k∈t) : 0 < 1-x^(d k) :=
      sub_pos.mpr (pow_lt_one₀ hx.le hx1 (hd k (mem_insert_of_mem hk)).ne')
    have ht := ih (fun k hk => hd k (mem_insert_of_mem hk)) A he
    have hr := remove_factor S (hd i (mem_insert_self _ _)) hx hx1
      (mul_nonneg hC (prod_nonneg (fun k hk => (inv_pos.mpr (hpos k hk)).le))) ht
    intro n
    simpa only [prod_insert hi,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hr n

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Denominator removal for the actual principal Möbius series at any real
weight strictly inside the unit interval. -/
theorem mobius_rankin {m : K[X]} (hm : m.Monic) (χ : PolynomialCharacter m)
    (hp : χ.IsPrincipal) {x : ℝ} (hx : 0<x) (hx1 : x<1) (n : ℕ) :
    ‖weightedCoeff χ muK n‖*x^n ≤
      (1+(qK K:ℝ)*x)*∏ P∈irredSuppK m,(1-x^P.natDegree)⁻¹ := by
  classical
  rw [←coeff_weightedSeries]
  apply remove_factors _ Polynomial.natDegree (fun P hP => (irreducible_of_mem_irredSuppK hP).natDegree_pos)
    hx hx1 (by positivity)
  intro k
  rw [mul_comm _ (weightedSeries χ muK),Part47n2.principal_mobius_finite_euler hm χ hp,map_sub,PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_X]
  by_cases h0 : k=0
  · subst k;simp;positivity
  by_cases h1 : k=1
  · subst k;simp
  · simp [h0,h1];positivity

private theorem add_factors {ι : Type*} (s : Finset ι) (d : ι → ℕ) {x C : ℝ}
    (hx : 0≤x) (hC : 0≤C) (S : PowerSeries ℂ) (H : ∀ n, ‖PowerSeries.coeff n S‖*x^n≤C) :
    ∀ n, ‖PowerSeries.coeff n (S*∏ i∈s,(1+PowerSeries.X^(d i) : PowerSeries ℂ))‖*x^n ≤
      C*∏ i∈s,(1+x^(d i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using H
  | @insert i t hi ih =>
    intro n
    let F := S*∏ i∈t,(1+PowerSeries.X^(d i) : PowerSeries ℂ)
    rw [prod_insert hi,prod_insert hi,show S*((1+PowerSeries.X^(d i))*_)=(1+PowerSeries.X^(d i))*F by
      dsimp [F];ring,add_mul,one_mul,map_add,PowerSeries.coeff_X_pow_mul']
    have hpos : 0≤C*∏ i∈t,(1+x^(d i)) := mul_nonneg hC
      (prod_nonneg fun _ _ => by positivity)
    by_cases hn : d i ≤ n
    · rw [ite_eq_left hn]
      have he : x^n = x^(n-d i)*x^(d i) := by rw [←pow_add,Nat.sub_add_cancel hn]
      have hprev : ‖PowerSeries.coeff (n-d i) F‖*x^n ≤ (C*∏ j∈t,(1+x^d j))*x^(d i) := by
        rw [he,←mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih _) (pow_nonneg hx _)
      apply (mul_le_mul_of_nonneg_right (norm_add_le ..) (pow_nonneg hx _)).trans
      rw [add_mul]
      calc _ ≤ C*∏ i∈t,(1+x^(d i))+(C*∏ j∈t,(1+x^d j))*x^(d i) := add_le_add (ih _) hprev
           _ = _ := by ring
    · rw [ite_eq_right hn,add_zero]
      apply (ih n).trans
      nlinarith only [mul_nonneg hpos (pow_nonneg hx (d i))]


private theorem base_liouville {q x : ℝ} (hq : 1≤q) (hx : 0<x) (hcrit : q*x^2=1)
    (S : PowerSeries ℂ)
    (hS : (1-PowerSeries.C (q:ℂ)*PowerSeries.X^2)*S=1-PowerSeries.C (q:ℂ)*PowerSeries.X) :
    ∀ n, ‖PowerSeries.coeff n S‖*x^n ≤ 1+q*x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hc := congrArg (PowerSeries.coeff n (R:=ℂ)) hS
    rw [sub_mul,one_mul,map_sub,mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',
      map_sub,PowerSeries.coeff_one,PowerSeries.coeff_C_mul,PowerSeries.coeff_X] at hc
    by_cases h0 : n=0
    · subst n;simp at hc
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,hc,pow_zero,mul_one,norm_one];linarith [mul_nonneg (by linarith : 0≤q) hx.le]
    by_cases h1 : n=1
    · subst n;simp at hc
      rw [hc,pow_one,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤q)]
      linarith
    have hn : 2≤n := by omega
    simp only [ite_eq_left hn,ite_eq_right h0,ite_eq_right h1,mul_zero,sub_zero,sub_eq_zero] at hc
    rw [hc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤q)]
    rw [show x^n=x^(n-2)*x^2 by rw [←pow_add,Nat.sub_add_cancel hn]]
    calc _ = (q*x^2)*(‖PowerSeries.coeff (n-2) S‖*x^(n-2)) := by ring
         _ ≤ _ := by rw [hcrit,one_mul];exact ih (n-2) (by omega)

/-- Rankin bound at the critical real weight. In particular, the odd
coefficients of the zeta numerator retain their extra factor `q*x`. -/
theorem liouville_rankin {m : K[X]} (hm : m.Monic) (χ : PolynomialCharacter m)
    (hp : χ.IsPrincipal) {x : ℝ} (hx : 0<x) (hcrit : (qK K:ℝ)*x^2=1) (n : ℕ) :
    ‖weightedCoeff χ Part34.lamK n‖*x^n ≤
      (1+(qK K:ℝ)*x)*∏ P∈irredSuppK m,(1+x^P.natDegree) := by
  classical
  let E : PowerSeries ℂ := ∏ P∈irredSuppK m,(1-PowerSeries.X^P.natDegree)
  let A : PowerSeries ℂ := ∏ P∈irredSuppK m,(1+PowerSeries.X^P.natDegree)
  let B : PowerSeries ℂ := 1-PowerSeries.C (qK K:ℂ)*PowerSeries.X^2
  let Z : PowerSeries ℂ := 1-PowerSeries.C (qK K:ℂ)*PowerSeries.X
  let S := B.invOfUnit 1 * Z
  have b₀ : B.constantCoeff=1 := by simp [B]
  have nzB : B≠0 := fun h => by simp [h] at b₀
  have he : ((Part47n.principalEuler m:ℂ[X]): PowerSeries ℂ)=E := by
    change Polynomial.coeToPowerSeries.ringHom (∏ P ∈ irredSuppK m,(1-X^P.natDegree : ℂ[X])) = _
    simp only [map_prod,map_sub,map_one,map_pow,Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_X,E]
  have e₀ : E.constantCoeff=1 := by
    dsimp [E];rw [map_prod]
    apply Finset.prod_eq_one
    intro P hP
    have hd := (irreducible_of_mem_irredSuppK hP).natDegree_pos
    simp [hd.ne']
  have nzE : E≠0 := fun h => by simp [h] at e₀
  have hdouble : PowerSeries.expand 2 (by decide) E = E*A := by
    dsimp [E,A]
    rw [map_prod,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro P _
    rw [map_sub,map_one,map_pow,PowerSeries.expand_X,←pow_mul, mul_comm 2, pow_mul]
    ring
  have hbase : B*S=Z := by
    dsimp only [S];rw [←mul_assoc,PowerSeries.mul_invOfUnit B 1 b₀,one_mul]
  have hW : weightedSeries χ Part34.lamK = S*A := by
    apply mul_right_cancel₀ (mul_ne_zero nzE nzB)
    have H := Part47n.principal_liouville_finite_euler hm χ hp
    rw [he,hdouble] at H
    change _ * E * B = E*A*Z at H
    calc
      _ = weightedSeries χ Part34.lamK * E * B := by ring
      _ = _ := H
      _ = _ := by rw [←hbase];ring
  rw [←coeff_weightedSeries,hW]
  exact add_factors _ Polynomial.natDegree hx.le (by positivity) S
    (base_liouville (by linarith [qK_cast_ge_two (K:=K)]) hx hcrit S hbase) n


/-- A finite, contour-free bound for both actual signed sums. Both may be
estimated at the critical real weight because the Möbius numerator is a
polynomial and the Liouville zeta factor has an explicit two-step recurrence. -/
theorem principal_critical {m : K[X]} (hm : m.Monic) (χ : PolynomialCharacter m)
    (hp : χ.IsPrincipal) (n : ℕ) (f : K[X] → ℤ) (hf : f=muK ∨ f=Part34.lamK) :
    ‖weightedCoeff χ f n‖ ≤ (1+Real.sqrt (qK K))*
      Real.exp (4*Real.sqrt (2*m.natDegree))*(Real.sqrt (qK K))^n := by
  classical
  let q : ℝ := qK K
  let r := Real.sqrt q
  let x := r⁻¹
  have hq : 2≤q := qK_cast_ge_two
  have hr : 0<r := Real.sqrt_pos.mpr (by linarith)
  have hr2 : r^2=q := Real.sq_sqrt (by linarith)
  have hr1 : 1<r := (Real.lt_sqrt zero_le_one).mpr (by linarith)
  have hx : 0<x := inv_pos.mpr hr
  have hx1 : x<1 := (inv_lt_one₀ hr).mpr hr1
  have crit : q*x^2=1 := by dsimp only [x];rw [inv_pow,hr2,mul_inv_cancel₀ (by linarith)]
  have xsmall : x≤3/4 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg x),sq_nonneg (x-3/4)]
  have hbound {P : K[X]} (hP:P∈irredSuppK m) : x^P.natDegree ≤ 3/4 := by
    have h := pow_le_pow_of_le_one hx.le hx1.le (irreducible_of_mem_irredSuppK hP).natDegree_pos
    simpa only [pow_one] using h.trans (by simpa only [pow_one] using xsmall)
  have hrec : (∏ P ∈ irredSuppK m,(1-x^P.natDegree)⁻¹) ≤
      Real.exp (4*Real.sqrt (2*m.natDegree)) := by
    calc
      _ ≤ ∏ P ∈ irredSuppK m, Real.exp (4*x^P.natDegree) := by
        apply prod_le_prod₀
        · intro P hP; exact inv_nonneg.mpr (by linarith [hbound hP])
        · intro P hP
          have hu : 0<1-x^P.natDegree := by linarith [hbound hP]
          apply LE.le.trans _ (Real.add_one_le_exp _)
          rw [inv_le_iff_one_le_mul₀ hu]
          nlinarith [mul_nonneg (pow_nonneg hx.le P.natDegree)
            (show 0≤3-4*x^P.natDegree by linarith [hbound hP])]
      _ ≤ _ := by
        rw [←Real.exp_sum,←mul_sum]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (Part47n.prime_divisor_radius_sum m hm.ne_zero crit.le) (by norm_num))
  have hplus : (∏ P ∈ irredSuppK m,(1+x^P.natDegree)) ≤ Real.exp (4*Real.sqrt (2*m.natDegree)) := by
    apply LE.le.trans _ hrec
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro P hP
    rw [←one_div,le_div_iff₀ (show 0<1-x^P.natDegree by linarith [hbound hP])]
    nlinarith [sq_nonneg (x^P.natDegree)]
  have cap : ‖weightedCoeff χ f n‖*x^n ≤ (1+q*x)*Real.exp (4*Real.sqrt (2*m.natDegree)) := by
    rcases hf with rfl|rfl
    · exact (mobius_rankin hm χ hp hx hx1 n).trans (mul_le_mul_of_nonneg_left hrec (by positivity))
    · exact (liouville_rankin hm χ hp hx crit n).trans (mul_le_mul_of_nonneg_left hplus (by positivity))
  have qx : q*x=r := by dsimp only [x];rw [←hr2];field_simp
  rw [qx,show x^n=(r^n)⁻¹ by simp [x],←div_eq_mul_inv,div_le_iff₀ (pow_pos hr _)] at cap
  exact cap

/-- In particular both principal signed sums satisfy any fixed exponent
strictly above one half, uniformly for monic moduli of degree at most n. -/
theorem principal_power {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {m : K[X]}, m.Monic → m.natDegree≤n →
      ∀ χ : PolynomialCharacter m, χ.IsPrincipal → ∀ f : K[X] → ℤ,
      (f=muK ∨ f=Part34.lamK) →
      ‖weightedCoeff χ f n‖ ≤ (qK K:ℝ)^(((1/2:ℝ)+ε)*n) := by
  let q : ℝ := qK K
  have hq : 2≤q := qK_cast_ge_two
  have qpos : 0<q := by linarith
  have logpos := Real.log_pos (by linarith : 1<q)
  let τ := ε*Real.log q
  have hτ : 0<τ := mul_pos hε logpos
  have hlarge := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    ((9+Real.sqrt q)/τ)
  filter_upwards [hlarge,eventually_ge_atTop 1] with n large hn
  intro m hm hd χ principal f hf
  have npos : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn2 := Real.sq_sqrt (Nat.cast_nonneg n)
  have hroot : 1 ≤ Real.sqrt (n:ℝ) := Real.one_le_sqrt.mpr npos
  have large' : 9+Real.sqrt q ≤ Real.sqrt (n:ℝ)*τ := (div_le_iff₀ hτ).mp large
  have hm' : Real.sqrt (2*m.natDegree) ≤ 2*Real.sqrt n := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have := (show (m.natDegree:ℝ)≤n by exact_mod_cast hd)
    nlinarith
  have paid : Real.sqrt q+4*Real.sqrt (2*m.natDegree) ≤ (n:ℝ)*τ := by
    have H := mul_le_mul_of_nonneg_right large' (Real.sqrt_nonneg (n:ℝ))
    rw [show Real.sqrt (n:ℝ)*τ*Real.sqrt n=n*τ by rw [mul_right_comm,←sq,hn2]] at H
    nlinarith [mul_nonneg (Real.sqrt_nonneg q) (sub_nonneg.mpr hroot)]
  have sqpow : (Real.sqrt q)^n = Real.exp (Real.log q*((n:ℝ)/2)) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul qpos.le,Real.rpow_def_of_pos qpos]
    congr 1;ring
  apply (principal_critical hm χ principal n f hf).trans
  calc
    _ ≤ Real.exp (Real.sqrt q)*Real.exp (4*Real.sqrt (2*m.natDegree))*(Real.sqrt q)^n := by
      gcongr
      simpa [add_comm] using Real.add_one_le_exp (Real.sqrt q)
    _ ≤ _ := by
      rw [sqpow,←Real.exp_add,←Real.exp_add,Real.rpow_def_of_pos qpos,Real.exp_le_exp]
      dsimp only [τ] at paid;linarith only [paid]

end SuperPolyChar2.Part48c
