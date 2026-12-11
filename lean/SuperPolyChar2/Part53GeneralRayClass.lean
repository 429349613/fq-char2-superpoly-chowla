import SuperPolyChar2.Part53DickmanBuchstab

/-! # Actual fixed-Hayes-ray asymptotics at every fixed strict linear cutoff -/
namespace SuperPolyChar2.Part53GeneralRayClass
open Finset Filter Polynomial UniqueFactorizationMonoid Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part53FixedRoughBinPrime Part53GeneralRoughPopulation Part53HarmonicSimplex Part53HarmonicLimit
open Part53RaySeries Part53RayEuler Part53RayPolynomial Part53RoughRayProducts
open Part53GeneralPooledLimit Part53DickmanBuchstab
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
private theorem qs (n : ℕ) : 0 < (qK K:ℝ)^n := by
  have q : 0 < (qK K:ℝ) := by
    exact_mod_cast (show 0<qK K from Fintype.card_pos)
  positivity

private theorem norm_weight {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k→*ℂ) (P : K[X]) :
    ‖Part53RayPrime.valueOnMonics (rayWeight M k chi) P‖ ≤ 1 := by
  by_cases pm : P.Monic
  · unfold Part53RayPrime.valueOnMonics
    rw [dite_eq_left pm]
    exact norm_rayValue_le hm k chi P pm
  · simp [Part53RayPrime.valueOnMonics,pm]

omit [Fintype K] [CharP K 2] in
private theorem norm_sign (s : Population) (P : K[X]) : ‖signWeight s P‖ ≤ 1 := by
  cases s
  · simp [signWeight]
  · by_cases h : Squarefree P
    · simp [signWeight,muK,h,norm_pow]
    · simp [signWeight,muK_of_not_squarefree h]
  · by_cases h : P=0
    · simp [signWeight,lambdaK,h]
    · simp [signWeight,lambdaK,h,norm_pow]

/-- A fixed nonprincipal ray gives a uniformly vanishing prime-row ratio
over every sufficiently large degree, with no Weil/RH input. -/
theorem prime_row_small {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k→*ℂ) (non : ∃ g, chi g ≠ 1) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ z : ℕ in atTop, ∀ d ≥ z,
      ‖degreePrime (Part53RayPrime.valueOnMonics (rayWeight M k chi)) d‖
         ≤ ε*(qK K:ℝ)^d/(d:ℝ) := by
  obtain ⟨R,R0,Rq,bound⟩ := Part53FixedRayPrime.fixed_nonprincipal_prime_bound hm chi non
  let q : ℝ := qK K
  have q0 : 0<q := by simpa [q] using (qs (K:=K) 1)
  have q1 : 1<q := by
    dsimp [q]
    exact_mod_cast (show 1<qK K from Fintype.one_lt_card)
  have sqrtlt : Real.sqrt q < q := by
    by_contra! h
    have e := mul_self_le_mul_self q0.le h
    have sq := Real.sq_sqrt q0.le
    nlinarith [mul_pos q0 (sub_pos.mpr q1)]
  have a : Tendsto (fun d : ℕ => (R/q)^d) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg R0 q0.le) ((div_lt_one q0).2 Rq)
  have b : Tendsto (fun d : ℕ => (d:ℝ)*(Real.sqrt q/q)^d) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1
      (div_nonneg (Real.sqrt_nonneg _) q0.le) ((div_lt_one q0).2 sqrtlt)
  have h := (a.const_mul ((rayPolynomial M k chi).natDegree:ℝ)).add b
  have E := h.eventually (eventually_le_nhds (by simpa only [mul_zero,zero_add] using he))
  obtain ⟨N,hN⟩ := eventually_atTop.mp E
  filter_upwards [eventually_ge_atTop (max N 1)] with z hz d hd
  have dp : 0<d := (le_max_right N 1).trans (hz.trans hd)
  have H := bound d dp
  rw [norm_mul,Complex.norm_natCast] at H
  have D := hN d ((le_max_left N 1).trans (hz.trans hd))
  change (((rayPolynomial M k chi).natDegree:ℝ)*(R/q)^d) +
    (d:ℝ)*(Real.sqrt q/q)^d ≤ ε at D
  rw [div_pow,div_pow,←mul_div_assoc,←mul_div_assoc,←add_div] at D
  have Q := (div_le_iff₀ (pow_pos q0 _)).mp D
  apply (le_div_iff₀ (by exact_mod_cast dp)).mpr
  rw [mul_comm]
  exact H.trans Q

private theorem harmonic_nonneg (n z r : ℕ) : 0 ≤ harmonicLayer n z r := by
  unfold harmonicLayer harmonicSum harmonicProduct
  positivity

omit [CharP K 2] in
private theorem simplex_norm_bound {n z r : ℕ} (_hz : 0 < z)
    (w : K[X] → ℂ) {ε : ℝ} (_he : 0 ≤ ε)
    (row : ∀ d ≥ z, ‖degreePrime w d‖ ≤ ε*(qK K:ℝ)^d/(d:ℝ)) :
    ((n:ℝ)/(r.factorial:ℝ)/(qK K:ℝ)^n) *
      ‖∑ d ∈ degreeSimplex n z r, ∏ i, degreePrime w (d i)‖
        ≤ ε^r * harmonicLayer n z r := by
  let q : ℝ := qK K
  have q0 : 0<q := by simpa [q] using (qs (K:=K) 1)
  have E (d : Fin r → ℕ) (hd : d∈degreeSimplex n z r) :
      ‖∏ i, degreePrime w (d i)‖ ≤ (ε^r*q^n)*harmonicProduct d := by
    rw [norm_prod]
    calc
      _ ≤ ∏ i, (ε*q^(d i))*(d i:ℝ)⁻¹ := by
        apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        rw [←div_eq_mul_inv]
        exact row _ ((mem_degreeSimplex.mp hd).1 i)
      _ = _ := by
        rw [harmonicProduct,prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,
          Fintype.card_fin,prod_pow_eq_pow_sum,(mem_degreeSimplex.mp hd).2]
  change ((n:ℝ)/(r.factorial:ℝ)/q^n) * ‖_‖ ≤ _
  have P := (norm_sum_le _ _).trans (sum_le_sum E)
  refine (mul_le_mul_of_nonneg_left P (by positivity)).trans_eq ?_
  rw [←mul_sum,harmonicLayer,harmonicSum]
  field_simp [q0.ne', show (r.factorial:ℝ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero r]

private theorem normalized_simplex_zero {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k→*ℂ) (non : ∃ g, chi g ≠ 1) (j : ℕ)
    (n z : ℕ → ℕ) {u : ℝ} (hu : 1<u)
    (hz : Tendsto z atTop atTop)
    (hr : Tendsto (fun l => (n l:ℝ)/(z l:ℝ)) atTop (𝓝 u)) :
    Tendsto (fun l => (((n l:ℝ)/((j+1).factorial:ℝ)/(qK K:ℝ)^(n l):ℝ):ℂ) *
      ∑ d ∈ degreeSimplex (n l) (z l) (j+1),
        ∏ i, degreePrime (Part53RayPrime.valueOnMonics (rayWeight M k chi)) (d i)) atTop (𝓝 0) := by
  let B := |kernel j u|+1
  have B0 : 0 < B := by dsimp [B]; positivity
  have hB : ∀ᶠ l in atTop, harmonicLayer (n l) (z l) (j+1) ≤ B :=
    (harmonic_layer_tendsto j n z hu hz hr).eventually (eventually_le_nhds (show kernel j u < B by
      dsimp [B]; linarith [le_abs_self (kernel j u)]))
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let ε := min 1 (η/(2*B))
  have e0 : 0 < ε := lt_min zero_lt_one (by positivity)
  have E := hz.eventually (prime_row_small hm chi non e0)
  filter_upwards [E,hB,tendsto_atTop.mp hz 1] with l hrow hbl hzl
  rw [dist_zero_right,norm_mul,Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (n l:ℝ)/((j+1).factorial:ℝ)/(qK K:ℝ)^(n l))]
  refine (simplex_norm_bound hzl _ e0.le hrow).trans_lt ?_
  calc
    _ ≤ ε^1*B := mul_le_mul
      (pow_le_pow_of_le_one e0.le (min_le_left _ _) (by omega)) hbl
      (harmonic_nonneg _ _ _) (by positivity)
    _ ≤ η/2 := by
      rw [pow_one]
      calc
        _ ≤ (η/(2*B))*B := mul_le_mul_of_nonneg_right (min_le_right _ _) B0.le
        _ = _ := by field_simp [B0.ne']
    _ < η := by linarith

private def scale (n : ℕ) : ℝ := (n:ℝ)/(qK K:ℝ)^n

omit [CharP K 2] in
private theorem repeats_scaled_zero (n z : ℕ → ℕ) {u : ℝ} (hu : 1<u)
    (hz : Tendsto z atTop atTop)
    (hr : Tendsto (fun l => (n l:ℝ)/(z l:ℝ)) atTop (𝓝 u))
    {α : Type*} (S : ℕ → Finset α) (W : ℕ → α → ℂ) (C : ℝ) (hc : 0<C)
    (card : ∀ l, ((S l).card:ℝ) ≤ C*(((n l:ℝ)+1)*(qK K:ℝ)^(n l-z l)))
    (norm : ∀ l a, a ∈ S l → ‖W l a‖ ≤ 1) :
    Tendsto (fun l => ((scale (K:=K) (n l)/C:ℝ):ℂ)*∑ a ∈ S l, W l a) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have L := Metric.tendsto_nhds.mp (repeatedScale_tendsto K n z hu hz hr) ε he
  filter_upwards [L] with l hl
  rw [dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by
    unfold scale; positivity)]
  have B : ‖∑ a ∈ S l, W l a‖ ≤ ((S l).card:ℝ) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (norm l)).trans_eq ?_)
    simp
  have E : scale (K:=K) (n l)/C*(C*(((n l:ℝ)+1)*(qK K:ℝ)^(n l-z l))) =
      (n l:ℝ)*((n l:ℝ)+1)*(qK K:ℝ)^(n l-z l)/(qK K:ℝ)^(n l) := by
    unfold scale
    field_simp [hc.ne', (qs (K:=K) (n l)).ne']
  refine ((mul_le_mul_of_nonneg_left (B.trans (card l)) (by unfold scale; positivity)).trans_eq E).trans_lt ?_
  rw [Real.dist_eq,sub_zero] at hl
  exact (le_abs_self _).trans_lt hl

private theorem squarefree_weight_zero {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k→*ℂ) (non : ∃ g, chi g ≠ 1) (j : ℕ)
    (n z : ℕ → ℕ) {u : ℝ} (hu : 1<u)
    (hz : Tendsto z atTop atTop)
    (hr : Tendsto (fun l => (n l:ℝ)/(z l:ℝ)) atTop (𝓝 u)) :
    Tendsto (fun l => (scale (K:=K) (n l):ℂ) *
      ∑ F ∈ squarefreeLayer (n l) (z l) (j+1), Part53RayPrime.valueOnMonics
        (rayWeight M k chi) F) atTop (𝓝 0) := by
  let v := rayWeight M k chi
  let w := Part53RayPrime.valueOnMonics v
  let f : ℝ := (j+1).factorial
  have f0 : 0<f := by dsimp [f]; exact_mod_cast Nat.factorial_pos (j+1)
  have rep := repeats_scaled_zero (K:=K) n z hu hz hr
    (fun l => orderedRepeated (K:=K) (n l) (z l) (j+1)) (fun _ t => w (tupleProduct t))
    f f0 (fun l => by dsimp [f]; exact_mod_cast ordered_repeated_count_le (K:=K) (n l) (z l) (j+1))
    (fun _ t _ => norm_weight hm chi (tupleProduct t))
  have h := (normalized_simplex_zero hm chi non j n z hu hz hr).sub rep
  rw [sub_zero] at h
  apply h.congr
  intro l
  have E := actual_layer_simplex (n l) (z l) (j+1) v
  change (((n l:ℝ)/f/(qK K:ℝ)^(n l):ℝ):ℂ)*(∑ d∈degreeSimplex (n l) (z l) (j+1),
    ∏ i, degreePrime w (d i)) - ((scale (K:=K) (n l)/f:ℝ):ℂ)*
    (∑ t∈orderedRepeated (K:=K) (n l) (z l) (j+1),w (tupleProduct t)) = _
  have Eq : ((n l:ℝ)/f/(qK K:ℝ)^(n l)) = scale (K:=K) (n l)/f := by unfold scale; ring
  rw [Eq,←mul_sub,←E]
  have f1 : (f:ℂ) ≠ 0 := by exact_mod_cast f0.ne'
  change (((scale (K:=K) (n l)/f:ℝ):ℂ)) * ((f:ℂ)*_) = _
  rw [Complex.ofReal_div]
  field_simp [f1]
  rfl

/-- Nonprincipal weighted rough mass tends to zero after normalizing by
q^n/n, for any fixed u and all three actual populations. -/
theorem strict_nonprincipal_rough_zero {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k→*ℂ) (non : ∃ g, chi g ≠ 1) (s : Population)
    {u : ℝ} (hu : 1<u) :
    Tendsto (fun n : ℕ => (scale (K:=K) n:ℂ) *
      ∑ F ∈ roughMonics n (strictCut u n), signWeight s F *
        Part53RayPrime.valueOnMonics (rayWeight M k chi) F) atTop (𝓝 0) := by
  let z := strictCut u
  have up := lt_trans zero_lt_one hu
  have hz := strictCut_tendsto up
  have hr := strictCut_ratio_tendsto up
  let R := ⌈u⌉₊
  let w := Part53RayPrime.valueOnMonics (rayWeight M k chi)
  have rep := repeats_scaled_zero (K:=K) id z hu hz hr
    (fun n => roughRepeated (K:=K) n (z n)) (fun _ F => w F * signWeight s F) 1 zero_lt_one
    (fun n => by simpa only [one_mul] using
      (show ((roughRepeated (K:=K) n (z n)).card:ℝ) ≤ _ by
        exact_mod_cast repeated_count_le (K:=K) n (z n)))
    (fun _ F _ => by
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul (norm_weight hm chi F) (norm_sign s F)
        (norm_nonneg _) (zero_le_one : (0:ℝ)≤1))
  have S := tendsto_finsetSum (range R) (fun j _ =>
    (squarefree_weight_zero hm chi non j id z hu hz hr).const_mul (rowSign s (j+1)))
  simp only [mul_zero,sum_const_zero] at S
  have H := S.add rep
  simp only [zero_add,id_eq,div_one] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have nz : 0<z n := Nat.succ_pos _
  have cap := strictCut_factor_cap up n
  have Z : squarefreeLayer (K:=K) n (z n) 0 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro F hF
    have f := (mem_filter.mp (mem_filter.mp hF).1).1
    let := fintypeMonicDegK K n
    simp [monics,MonicDegK] at f
    have E := prod_normalizedFactors_monic f.1
    rw [Multiset.card_eq_zero.mp (mem_filter.mp hF).2.2,Multiset.prod_zero] at E
    have : F.natDegree = 0 := by simp [←E]
    omega
  have empty {j : ℕ} (hj : j∉range (n/z n+1)) :
      squarefreeLayer (K:=K) n (z n) j = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro F hF
    have f := (mem_filter.mp (mem_filter.mp hF).1).1
    let := fintypeMonicDegK K n
    simp [monics,MonicDegK] at f
    have b := normalized_factor_count F (mem_filter.mp (mem_filter.mp hF).1).2
    rw [f.2,(mem_filter.mp hF).2.2] at b
    exact hj (mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le nz).mpr b)))
  have E := pooled_factor_partition (n:=n) nz s w
  rw [sum_subset (range_mono (Nat.succ_le_succ cap))] at E
  · rw [sum_range_succ',Z,sum_empty,mul_zero,add_zero] at E
    simp_rw [mul_comm (signWeight s _)]
    change (∑ j∈range R, rowSign s (j+1)*((scale (K:=K) n:ℂ)*
      ∑ F∈squarefreeLayer n (z n) (j+1),w F)) + (scale (K:=K) n:ℂ)*
      (∑ F∈roughRepeated n (z n),w F*signWeight s F) =
      (scale (K:=K) n:ℂ)*(∑ F∈roughMonics n (z n),w F*signWeight s F)
    rw [E,mul_add]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  · intro j _ hj
    rw [empty hj,sum_empty,mul_zero]


omit [Fintype K] [CharP K 2] in
private theorem coprime_general_rough {M : K[X]} (hm : M.Monic) {F : K[X]}
    (fm : F.Monic) {z : ℕ} (hz : Rough z F) (small : M.natDegree < z) :
    IsCoprime F M := by
  have H (S : Multiset K[X]) (hp : ∀ P ∈ S, Irreducible P ∧ z ≤ P.natDegree) :
      IsCoprime S.prod M := by
    induction S using Multiset.induction_on with
    | empty => exact isCoprime_one_left
    | @cons P S ih =>
      have p := hp P (Multiset.mem_cons_self _ _)
      have cop : IsCoprime P M := p.1.coprime_iff_not_dvd.mpr (fun d => by
        have H := natDegree_le_of_dvd d hm.ne_zero
        omega)
      rw [Multiset.prod_cons]
      exact cop.mul_left (ih (fun Q hQ => hp Q (Multiset.mem_cons_of_mem hQ)))
  rw [←prod_normalizedFactors_monic fm]
  exact H _ (fun P hP => ⟨irreducible_of_normalized_factor P hP,hz P hP⟩)

omit [Fintype K] [CharP K 2] in
private theorem ray_class_pointwise {M : K[X]} {k : ℕ} [Fintype (Ray M k)]
    [Fintype (MulChar (Ray M k) ℂ)] (g : Ray M k) (P : K[X]) :
    rayClass g P = ∑ chi : MulChar (Ray M k) ℂ,
      (chi g⁻¹/(Fintype.card (Ray M k):ℂ)) *
      Part53RayPrime.valueOnMonics (rayWeight M k chi.toMonoidHom) P := by
  let phase (y : Ray M k) : ℂ := if y=g then 1 else 0
  have C (chi : MulChar (Ray M k) ℂ) :
      Part53RayInversion.rayCoefficient phase chi=chi g⁻¹/(Fintype.card (Ray M k):ℂ) := by
    unfold Part53RayInversion.rayCoefficient
    simp only [phase,ite_mul,one_mul,zero_mul]
    rw [←sum_filter]
    have e : (univ.filter (fun y : Ray M k=>y=g))={g} := by ext y; simp
    rw [e,sum_singleton]
  simp_rw [←C]
  by_cases hp : P.Monic
  · unfold rayClass Part53RayPrime.valueOnMonics
    simp only [dite_eq_left hp,rayWeight,rayValue]
    generalize he : point M k P.natDegree ⟨P,hp,rfl⟩ = pt
    change (if pt=some g then (1:ℂ) else 0) = ∑ chi : MulChar (Ray M k) ℂ,
      Part53RayInversion.rayCoefficient phase chi * pt.elim 0 chi
    cases pt with
    | none => simp
    | some y =>
      simp only [Option.some.injEq,Option.elim_some]
      exact (Part53RayInversion.inversion phase y).symm
  · simp [rayClass,Part53RayPrime.valueOnMonics,hp]

omit [Fintype K] [CharP K 2] in
private theorem class_weighted_expansion {M : K[X]} {k : ℕ} [Fintype (Ray M k)]
    [Fintype (MulChar (Ray M k) ℂ)] (g : Ray M k) (S : Finset K[X]) (w : K[X]→ℂ) :
    (∑ F∈S, w F*rayClass g F) =
      ∑ chi : MulChar (Ray M k) ℂ, (chi g⁻¹/(Fintype.card (Ray M k):ℂ)) *
        ∑ F∈S, w F * Part53RayPrime.valueOnMonics (rayWeight M k chi.toMonoidHom) F := by
  simp_rw [ray_class_pointwise g,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro chi _
  apply sum_congr rfl
  intro F _
  ring

/-- Actual fixed finite- and top-coefficient ray class asymptotics for all
three populations at every fixed real u>1. This uses the strict fixed-ray
spectral gap with no uniformity assumption in increasing conductors. -/
theorem strict_ray_class_limit {M : K[X]} (hm : M.Monic) {k : ℕ}
    [Fintype (Ray M k)] [Fintype (MulChar (Ray M k) ℂ)]
    (g : Ray M k) (s : Population) {u : ℝ} (hu : 1<u) :
    Tendsto (fun n : ℕ => (n:ℝ)/(qK K:ℝ)^n *
      ∑ F∈roughMonics n (strictCut u n), (signWeight s F * rayClass g F).re) atTop
      (𝓝 (classicalConstant s u/(Fintype.card (Ray M k):ℝ))) := by
  let I := MulChar (Ray M k) ℂ
  let z := strictCut u
  let w (chi : I) := Part53RayPrime.valueOnMonics (rayWeight M k chi.toMonoidHom)
  let A (chi : I) (n : ℕ) : ℝ :=
    ((chi g⁻¹/(Fintype.card (Ray M k):ℂ)) *
       ((scale (K:=K) n:ℂ) * ∑ F ∈ roughMonics n (z n), signWeight s F*w chi F)).re
  have P (n : ℕ) : ((n:ℝ)/(qK K:ℝ)^n) *
      (∑ F∈roughMonics n (z n), (signWeight s F*rayClass g F).re) = ∑ chi, A chi n := by
    have L (a : ℂ) : ((scale (K:=K) n:ℂ)*a).re = scale (K:=K) n*a.re := by
      simp [Complex.mul_re]
    calc
      _ = (((scale (K:=K) n:ℂ)) *
          ∑ F∈roughMonics n (z n), signWeight s F * rayClass g F).re := by
        rw [L,Complex.re_sum]
        rfl
      _ = _ := by
        rw [class_weighted_expansion,mul_sum,Complex.re_sum]
        apply sum_congr rfl
        intro chi _
        unfold A
        congr 1
        ring
  let C (chi : I) : ℝ := if chi=1 then classicalConstant s u/(Fintype.card (Ray M k):ℝ) else 0
  have each (chi : I) : Tendsto (A chi) atTop (𝓝 (C chi)) := by
    by_cases hchi : chi = 1
    · subst chi
      have E := (strict_pooled_classical K s hu).div_const (Fintype.card (Ray M k):ℝ)
      rw [show C 1 = classicalConstant s u/(Fintype.card (Ray M k):ℝ) by simp [C]]
      apply E.congr'
      have big := tendsto_atTop.mp (strictCut_tendsto (lt_trans zero_lt_one hu)) (M.natDegree+1)
      filter_upwards [big] with n hn
      change M.natDegree+1 ≤ z n at hn
      have one : ((1 : I).toMonoidHom) = 1 := by
        ext x
        exact MulChar.one_apply (Group.isUnit x)
      have all (F : K[X]) (hF : F∈roughMonics n (z n)) : w 1 F = 1 := by
        have E := (mem_filter.mp hF).1
        let := fintypeMonicDegK K n
        simp [monics,MonicDegK] at E
        have cop := coprime_general_rough hm E.1 (mem_filter.mp hF).2 (by omega)
        unfold w Part53RayPrime.valueOnMonics
        rw [one,dite_eq_left E.1]
        exact (Part53RayPrincipal.value_one M k E.1).trans (ite_eq_left cop)
      have S : (∑ F∈roughMonics (K:=K) n (z n),signWeight s F*w 1 F) =
          ∑ F∈roughMonics (K:=K) n (z n),signWeight s F := by
        exact sum_congr rfl (fun F hF => by rw [all F hF,mul_one])
      unfold A
      rw [S,MulChar.one_apply (Group.isUnit g⁻¹)]
      have DC : (1/(Fintype.card (Ray M k):ℂ)) =
          ((1/(Fintype.card (Ray M k):ℝ):ℝ):ℂ) := by push_cast; rfl
      rw [DC]
      rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
        Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum]
      unfold scale total
      change _ = (1/(Fintype.card (Ray M k):ℝ))*
        ((n:ℝ)/(qK K:ℝ)^n * ∑ F∈roughMonics (K:=K) n (z n),(signWeight s F).re)
      ring
    · have non : ∃ x, chi.toMonoidHom x≠1 := by
        by_contra! H
        apply hchi
        apply MulChar.ext
        intro a
        exact (H a).trans (MulChar.one_apply a.isUnit).symm
      have H := (strict_nonprincipal_rough_zero hm chi.toMonoidHom non s hu).const_mul
        (chi g⁻¹/(Fintype.card (Ray M k):ℂ))
      rw [mul_zero] at H
      rw [show C chi = 0 by simp [C,hchi]]
      simpa only [A,Function.comp_def,Complex.zero_re] using
        (Complex.continuous_re.tendsto (0:ℂ)).comp H
  have H := tendsto_finsetSum (univ : Finset I) (fun chi _ => each chi)
  have E : (∑ chi, C chi) = classicalConstant s u/(Fintype.card (Ray M k):ℝ) := by
    unfold C
    rw [sum_eq_single 1]
    · simp
    · intro chi _ hchi
      simp [hchi]
    · simp
  rw [E] at H
  exact H.congr (fun n => (P n).symm)


end
end SuperPolyChar2.Part53GeneralRayClass

#print axioms SuperPolyChar2.Part53GeneralRayClass.strict_nonprincipal_rough_zero

#print axioms SuperPolyChar2.Part53GeneralRayClass.strict_ray_class_limit

