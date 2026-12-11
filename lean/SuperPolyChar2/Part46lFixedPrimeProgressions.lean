import SuperPolyChar2.Part47cDirichletInput
import SuperPolyChar2.Part34aDilatedSquareReduction

/-! # Finite character sums for fixed polynomial moduli

For a nonprincipal character the monic sums vanish from the modulus degree
onward. The real-part inequality below is applied to the actual prime-power
trace; it is the coefficient form of the de la Vallée Poussin argument.
-/
namespace SuperPolyChar2.Part46l

open Polynomial Finset Char2Chowla.Part27a1 SuperPolyChar2.Part47c
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

private theorem sum_via_residues {m a : K[X]} (hm : m.Monic) (ha : IsCoprime m a)
    (χ : PolynomialCharacter m) {n : ℕ} (dn : m.natDegree≤n) :
    (∑ F : MonicDegK K n, χ.value (a*F.1)) =
      ∑ r : degreeLT K m.natDegree, ((qK K)^(n-m.natDegree):ℕ) * (χ.value r.1 : ℂ) := by
  classical
  let res (F : MonicDegK K n) : degreeLT K m.natDegree :=
    ⟨(a*F.1)%ₘm,Polynomial.mem_degreeLT.mpr (by
      rw [←degree_eq_natDegree hm.ne_zero]; exact degree_modByMonic_lt _ hm)⟩
  rw [←sum_fiberwise_of_maps_to (t:=univ) (g:=res) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro r _
  have rmod : r.1 %ₘ m = r.1 := (modByMonic_eq_self_iff hm).mpr (by
    rw [degree_eq_natDegree hm.ne_zero];exact mem_degreeLT.mp r.2)
  have iffR (F : MonicDegK K n) : res F=r ↔ m∣a*F.1-r.1 := by
    rw [← modByMonic_eq_zero_iff_dvd hm,sub_modByMonic,rmod,sub_eq_zero]
    exact Subtype.ext_iff
  have setEq : (univ.filter (fun F => res F=r)) =
      univ.filter (fun F : MonicDegK K n => m∣a*F.1 + -r.1) := by
    ext F; simpa [sub_eq_add_neg] using iffR F
  calc
    _ = ∑ _F ∈ univ.filter (fun F => res F=r), χ.value r.1 := by
      apply sum_congr rfl
      intro F hf
      exact χ.periodic _ _ ((iffR F).mp (mem_filter.mp hf).2)
    _ = _ := by
      rw [sum_const, setEq, Part34.card_monicDegK_ap_dvd_eq hm ha dn, nsmul_eq_mul]

/-- Exact vanishing on every complete degree layer for a nonprincipal
character. The power of q from each residue class cancels identically. -/
theorem monic_sum_zero {m : K[X]} (hm : m.Monic) (χ : PolynomialCharacter m)
    (hχ : ¬χ.IsPrincipal) {n : ℕ} (dn : m.natDegree≤n) : χ.monicSum n=0 := by
  classical
  unfold PolynomialCharacter.IsPrincipal at hχ
  push Not at hχ
  obtain ⟨a,ha,hval⟩ := hχ
  have eqn := (sum_via_residues hm ha.symm χ dn).trans
    (sum_via_residues (a:=1) hm isCoprime_one_right χ dn).symm
  simp only [map_mul,←mul_sum,one_mul] at eqn
  change χ.value a * χ.monicSum n=χ.monicSum n at eqn
  exact (mul_eq_zero.mp (show (χ.value a-1)*χ.monicSum n=0 by linear_combination eqn)).resolve_left
    (sub_ne_zero.mpr hval)

/-- The second character power, zero-extended at nonunit classes. -/
noncomputable def sqChar {m : K[X]} (χ : PolynomialCharacter m) : PolynomialCharacter m where
  value := χ.value^2
  periodic f g h := by change (χ.value f)^2=(χ.value g)^2;rw [χ.periodic f g h]
  norm_eq f := by
    change ‖(χ.value f)^2‖=_
    rw [norm_pow,χ.norm_eq]
    split_ifs <;> norm_num

private theorem three_four_one (w : ℂ) (hw : ‖w‖≤1) :
    0 ≤ 3 + 4*w.re + (w^2).re := by
  rw [sq,Complex.mul_re]
  have hsq := mul_self_le_mul_self (norm_nonneg w) hw
  have he := Complex.sq_norm w
  rw [Complex.normSq_apply] at he
  nlinarith only [he,hsq,sq_nonneg (1+w.re)]

/-- Coefficientwise positivity of the classical 3–4–1 combination for
any unit-circle rotation and the genuine polynomial character Euler trace. -/
theorem euler_trace_three_four_one [CharP K 2] {m : K[X]} (χ : PolynomialCharacter m)
    (w : ℂ) (hw : ‖w‖=1) {n : ℕ} (hn : 0<n) :
    0 ≤ 3*(qK K:ℝ)^n + 4*(w^n * χ.eulerTrace n).re +
      ((w^n)^2 * (sqChar χ).eulerTrace n).re := by
  classical
  have term (d : ℕ) (P : K[X]) :
      0 ≤ 3*(d:ℝ) + 4*(w^n * ((d:ℂ)*(χ.value P)^(n/d))).re +
        ((w^n)^2 * ((d:ℂ)*((sqChar χ).value P)^(n/d))).re := by
    let z := w^n*(χ.value P)^(n/d)
    have h1 : ‖χ.value P‖≤1 := by rw [χ.norm_eq];split_ifs <;> norm_num
    have hz : ‖z‖≤1 := by
      simp only [z,norm_mul,norm_pow,hw,one_pow,one_mul]
      exact pow_le_one₀ (norm_nonneg _) h1
    have hsq : ((sqChar χ).value P)^(n/d)=((χ.value P)^(n/d))^2 := by
      change ((χ.value P)^2)^(n/d)=_
      rw [←pow_mul,←pow_mul,Nat.mul_comm 2]
    rw [hsq, show w^n*((d:ℂ)*(χ.value P)^(n/d))=(d:ℂ)*z by dsimp [z];ring,
      show (w^n)^2*((d:ℂ)*((χ.value P)^(n/d))^2)=(d:ℂ)*z^2 by dsimp [z];ring]
    simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
    nlinarith only [mul_nonneg (Nat.cast_nonneg d) (three_four_one z hz)]
  have sumpos := sum_nonneg (s:=n.divisors) (fun d _ =>
    sum_nonneg (s:=monicIrredFinsetK K d) (fun P _ => term d P))
  have total : (∑ d ∈ n.divisors, ∑ _P ∈ monicIrredFinsetK K d, (d:ℝ)) = (qK K:ℝ)^n := by
    simp only [sum_const,nsmul_eq_mul]
    change ∑ d ∈ n.divisors,(Iq K d:ℝ)*d=_
    exact_mod_cast (by simpa only [mul_comm] using sum_divisors_mul_Iq_eq_pow (K:=K) n hn :
      ∑ d ∈ n.divisors, Iq K d*d=qK K^n)
  rw [←total]
  simpa only [PolynomialCharacter.eulerTrace,Finset.mul_sum,Complex.re_sum,
    Finset.sum_add_distrib] using sumpos

open Filter
open scoped Topology

/-- Real Cesàro mean over positive degrees. -/
noncomputable def degreeMean (u : ℕ→ℝ) (N : ℕ) : ℝ :=
  (N:ℝ)⁻¹ * ∑ j ∈ range N, u (j+1)

/-- A complex mode of modulus at most one contributes its full mass at
one and zero mass at every other frequency, including roots of unity. -/
theorem cesaro_mode (z : ℂ) (hz : ‖z‖≤1) :
    Tendsto (degreeMean (fun n => (z^n).re)) atTop (𝓝 (if z=1 then 1 else 0)) := by
  classical
  by_cases h1 : z=1
  · subst z
    simp only [ite_true,one_pow,Complex.one_re]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
    simp [degreeMean,hne]
  rw [ite_eq_right h1]
  have bound (n : ℕ) : ‖∑ j ∈ range n,z^(j+1)‖ ≤ 2/‖z-1‖ := by
    simp_rw [pow_succ]
    rw [←sum_mul,geom_sum_eq h1,norm_mul,norm_div]
    have num : ‖z^n-1‖≤2 :=
      (norm_sub_le _ _).trans (by rw [norm_pow,norm_one]; linarith [pow_le_one₀ (n:=n) (norm_nonneg z) hz])
    exact (mul_le_of_le_one_right (by positivity) hz).trans
      (div_le_div_of_nonneg_right num (norm_nonneg _))
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun _ => abs_nonneg _) _ (tendsto_const_div_atTop_nhds_zero_nat (2/‖z-1‖))
  intro n
  dsimp only [degreeMean]
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),←Complex.re_sum]
  calc _ ≤ (n:ℝ)⁻¹ * (2/‖z-1‖) := mul_le_mul_of_nonneg_left
             ((Complex.abs_re_le_norm _).trans (bound n)) (by positivity)
       _ = _ := by ring

private theorem degreeMean_sum {ι : Type*} [Fintype ι] (u : ι→ℕ→ℝ) (N : ℕ) :
    degreeMean (fun n => ∑ i,u i n) N = ∑ i, degreeMean (u i) N := by
  unfold degreeMean;rw [sum_comm, mul_sum]

private theorem cesaro_modes {ι : Type*} [Fintype ι] (z : ι→ℂ) (hz : ∀ i, ‖z i‖≤1) :
    Tendsto (degreeMean (fun n => (∑ i,(z i)^n).re)) atTop
      (𝓝 (∑ i, if z i=1 then (1:ℝ) else 0)) := by
  simp only [Complex.re_sum]
  have eqn : degreeMean (fun n => ∑ i,((z i)^n).re) =
      fun N => ∑ i, degreeMean (fun n => ((z i)^n).re) N := by
    funext N; exact degreeMean_sum _ _
  rw [eqn]
  exact tendsto_finsetSum _ fun i _ => cesaro_mode _ (hz i)

/-- A finite reciprocal-root realization of the genuine Euler traces has
spectral radius at most q. This follows from elementary prime-power
counting and does not require a Riemann-hypothesis input. -/
theorem reciprocal_norm_le_of_trace_bound {ι : Type*} [Fintype ι]
    {q : ℝ} (qpos : 0 < q) (α : ι → ℂ)
    (bound : ∀ n : ℕ, 0 < n → ‖∑ i, (α i)^n‖ ≤ q^n) (i : ι) :
    ‖α i‖ ≤ q := by
  classical
  by_contra! fail
  obtain ⟨j,_,maxj⟩ := univ.exists_max_image (fun t => ‖α t‖) ⟨i,mem_univ _⟩
  have large := fail.trans_le (maxj i (mem_univ _))
  have pos := qpos.trans large
  have nz : α j≠0 := norm_pos_iff.mp pos
  let z (t : ι) := α t/α j
  have small (t : ι) : ‖z t‖≤1 := by
    change ‖α t/α j‖≤1
    rw [norm_div,div_le_one pos];exact maxj t (mem_univ _)
  have rate : q/‖α j‖ < 1 := (div_lt_one pos).mpr large
  have hn (n:ℕ) (h : 0<n) : ‖∑ t,(z t)^n‖ ≤ (q/‖α j‖)^n := by
    simp only [z,div_pow,←sum_div,norm_div,norm_pow]
    exact div_le_div_of_nonneg_right (bound n h) (by positivity)
  have vanish : Tendsto (fun n:ℕ => (∑ t,(z t)^(n+1)).re) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero (fun _ => abs_nonneg _) (fun n =>
      (Complex.abs_re_le_norm _).trans (hn (n+1) (by omega)))
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) rate).comp
      (tendsto_add_atTop_nat 1)
  have zero := vanish.cesaro
  have ident := tendsto_nhds_unique zero (cesaro_modes z small)
  have zj : z j=1 := div_self nz
  have one : (1:ℝ) ≤ ∑ t, if z t=1 then (1:ℝ) else 0 := by
    have H := single_le_sum (f:=fun t => if z t=1 then (1:ℝ) else 0)
      (fun t _ => by split_ifs <;> norm_num) (mem_univ j)
    simpa only [zj,ite_true] using H
  linarith

theorem reciprocal_norm_le [CharP K 2] {m : K[X]} (χ : PolynomialCharacter m)
    {ι : Type*} [Fintype ι] (α : ι→ℂ)
    (trace : ∀ n:ℕ, 0<n → χ.eulerTrace n = -(∑ i, (α i)^n)) (i : ι) :
    ‖α i‖ ≤ (qK K:ℝ) := by
  apply reciprocal_norm_le_of_trace_bound (qK_cast_pos (K:=K)) α _ i
  intro n hn
  simpa only [trace n hn,norm_neg] using χ.norm_eulerTrace_le hn


private noncomputable def rotated {m : K[X]} (χ : PolynomialCharacter m) (w : ℂ) (n : ℕ) : ℝ :=
  (w^n*χ.eulerTrace n).re/(qK K:ℝ)^n

private theorem rotated_limit [CharP K 2] {m : K[X]} (χ : PolynomialCharacter m) (w : ℂ)
    (hw : ‖w‖=1) {ι : Type*} [Fintype ι] (α : ι→ℂ)
    (tr : ∀ n:ℕ, 0<n → χ.eulerTrace n = -(∑ i, (α i)^n)) :
    Tendsto (degreeMean (rotated χ w)) atTop
      (𝓝 (-(∑ i, if w*α i/(qK K:ℂ)=1 then (1:ℝ) else 0))) := by
  let z := fun i => w*α i/(qK K:ℂ)
  have hz (i) : ‖z i‖≤1 := by
    simp only [z,norm_div,norm_mul,hw,one_mul,Complex.norm_natCast]
    exact (div_le_one (qK_cast_pos (K:=K))).mpr (reciprocal_norm_le χ α tr i)
  have h (n : ℕ) (hn : 0<n) : rotated χ w n = -(∑ i,(z i)^n).re := by
    simp only [z,div_pow,mul_pow,←sum_div,←mul_sum,rotated,tr n hn,mul_neg,Complex.neg_re]
    rw [show (qK K:ℂ)^n=((qK K:ℝ)^n:ℝ) by push_cast;rfl,Complex.div_ofReal_re]
    ring
  have hh : degreeMean (rotated χ w) = fun N => -degreeMean (fun n => (∑ i,(z i)^n).re) N := by
    funext N
    simp only [degreeMean, h _ (Nat.succ_pos _), sum_neg_distrib, mul_neg]
  rw [hh];exact (cesaro_modes z hz).neg

/-- A principal character omits only powers of primes dividing its fixed
modulus. Their total degree in each trace is bounded independently of n. -/
theorem principal_trace_error [CharP K 2] {m : K[X]} (hm : m≠0)
    (χ : PolynomialCharacter m) (H : χ.IsPrincipal) {n : ℕ} (hn : 0<n) :
    ‖χ.eulerTrace n-(qK K:ℂ)^n‖ ≤
      ∑ d ∈ range (m.natDegree+1), 2*(d:ℝ)*(Iq K d : ℝ) := by
  classical
  have total : (∑ d ∈ n.divisors,∑ _P ∈ monicIrredFinsetK K d,(d:ℂ))=(qK K:ℂ)^n := by
    simp only [sum_const,nsmul_eq_mul]
    change ∑ d ∈ n.divisors,(Iq K d:ℂ)*d=_
    exact_mod_cast (by simpa only [mul_comm] using sum_divisors_mul_Iq_eq_pow (K:=K) n hn :
      ∑ d ∈ n.divisors,Iq K d*d=qK K^n)
  rw [←total,PolynomialCharacter.eulerTrace,←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  let cost (d : ℕ) := 2*(d:ℝ)*(Iq K d:ℝ)
  have bound (d : ℕ) : ‖(∑ P ∈ monicIrredFinsetK K d,(d:ℂ)*(χ.value P)^(n/d))-
      ∑ _P ∈ monicIrredFinsetK K d, (d:ℂ)‖ ≤ if d≤m.natDegree then cost d else 0 := by
    split_ifs with dm
    · rw [←sum_sub_distrib];apply (norm_sum_le ..).trans
      calc
        _ ≤ ∑ _P ∈ monicIrredFinsetK K d, 2*(d:ℝ) := sum_le_sum fun P _ => by
          apply (norm_sub_le ..).trans
          rw [norm_mul,norm_pow,Complex.norm_natCast]
          have Hnorm : ‖χ.value P‖≤1 := by rw [χ.norm_eq];split_ifs <;>norm_num
          have := mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=n/d) (norm_nonneg _) Hnorm)
            (Nat.cast_nonneg d : (0:ℝ)≤_)
          linarith
        _ = cost d := by simp only [sum_const,nsmul_eq_mul,cost,Iq];ring
    · have same (P : K[X]) (hP : P∈monicIrredFinsetK K d) : χ.value P=1 := by
        obtain ⟨_,ir,dP⟩ := Char2Chowla.Part27b2A.mem_monicIrredFinsetK_iff.mp hP
        apply H
        refine (ir.isCoprime_or_dvd m).resolve_right ?_
        intro dvd
        have le := natDegree_le_of_dvd dvd hm
        omega
      have hh : (∑ P ∈ monicIrredFinsetK K d,(d:ℂ)*(χ.value P)^(n/d)) =
          ∑ _P ∈ monicIrredFinsetK K d,(d:ℂ) := sum_congr rfl fun P hp => by simp [same P hp]
      rw [hh,sub_self,norm_zero]
  apply (sum_le_sum fun d _ => bound d).trans
  rw [←sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun d hd => mem_range.mpr (by
    have := (mem_filter.mp hd).2;omega)) (fun _ _ _ => by dsimp [cost];positivity)

private theorem principal_rotated_limit [CharP K 2] {m : K[X]} (hm : m≠0)
    (χ : PolynomialCharacter m) (H : χ.IsPrincipal) (w : ℂ) (hw : ‖w‖=1) :
    Tendsto (degreeMean (rotated χ w)) atTop (𝓝 (if w=1 then 1 else 0)) := by
  let C := ∑ d ∈ range (m.natDegree+1),2*(d:ℝ)*(Iq K d:ℝ)
  have hq := qK_cast_pos (K:=K)
  have gr := qK_cast_ge_two (K:=K)
  have diff (n : ℕ) (hn : 0<n) : |rotated χ w n-(w^n).re| ≤ C/(qK K:ℝ)^n := by
    have hd := principal_trace_error hm χ H hn
    have Hre : rotated χ w n-(w^n).re =
        (w^n*(χ.eulerTrace n-(qK K:ℂ)^n)).re/(qK K:ℝ)^n := by
      simp only [rotated,mul_sub,Complex.sub_re]
      have scalar (v : ℂ) (t : ℝ) : (v*(t:ℂ)).re=v.re*t := by
        simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      rw [show (w^n*(qK K:ℂ)^n).re=(w^n).re*(qK K:ℝ)^n by
        simpa only [Complex.ofReal_pow,Complex.ofReal_natCast] using scalar (w^n) ((qK K:ℝ)^n)]
      field_simp
    rw [Hre,abs_div,abs_of_pos (pow_pos hq _)]
    apply div_le_div_of_nonneg_right _ (pow_pos hq _).le
    exact (Complex.abs_re_le_norm _).trans (by simpa only [norm_mul,norm_pow,hw,one_pow,one_mul] using hd)
  have toZero : Tendsto (fun j : ℕ => rotated χ w (j+1)-(w^(j+1)).re) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero (fun _ => abs_nonneg _) (fun j => diff _ (Nat.succ_pos j))
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(qK K:ℝ)⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ (by linarith))).comp (tendsto_add_atTop_nat 1)
    simpa [div_eq_mul_inv] using hh.const_mul C
  have comb := toZero.cesaro.add (cesaro_mode w hw.le)
  simp only [zero_add] at comb
  exact comb.congr (fun N => by simp [degreeMean,sum_sub_distrib,mul_sub])

private theorem averaged_341 [CharP K 2] {m : K[X]} (χ : PolynomialCharacter m) (w : ℂ)
    (hw : ‖w‖=1) (N : ℕ) (hN : 0<N) :
    0 ≤ 3+4*degreeMean (rotated χ w) N + degreeMean (rotated (sqChar χ) (w^2)) N := by
  have term (n : ℕ) (hn : 0<n) : 0≤3+4*rotated χ w n+rotated (sqChar χ) (w^2) n := by
    have he := div_nonneg (euler_trace_three_four_one χ w hw hn)
      (pow_nonneg (qK_cast_pos (K:=K)).le n)
    have pos := pow_pos (qK_cast_pos (K:=K)) n
    rw [add_div,add_div,mul_div_assoc,div_self pos.ne',mul_one,mul_div_assoc] at he
    simpa only [rotated,←pow_mul,Nat.mul_comm 2 n] using he
  have sum := Finset.sum_nonneg (s:=range N) (fun i _ => term (i+1) (by omega))
  have ord := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N : (0:ℝ)≤_)) sum
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←Finset.mul_sum] at ord
  unfold degreeMean
  have nz : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  field_simp [nz] at ord ⊢
  nlinarith only [ord]

/-- A peripheral reciprocal root can only come from a real quadratic
character, and its sign is then real. The input about the squared
character is its finite Newton trace realization, with no spectral bound. -/
theorem peripheral_exception [CharP K 2] {m : K[X]} (hm : m≠0) (χ : PolynomialCharacter m)
    {ι : Type*} [Fintype ι] (α : ι→ℂ)
    (tr : ∀ n:ℕ, 0<n → χ.eulerTrace n = -(∑ i,(α i)^n))
    (tr₂ : ¬(sqChar χ).IsPrincipal → ∃ d : ℕ, ∃ β : Fin d→ℂ,
      ∀ n:ℕ, 0<n → (sqChar χ).eulerTrace n = -(∑ i,(β i)^n))
    (i : ι) (he : ‖α i‖=(qK K:ℝ)) :
    (sqChar χ).IsPrincipal ∧ (α i=(qK K:ℂ) ∨ α i= -(qK K:ℂ)) := by
  classical
  let q : ℂ := qK K
  let w := q/α i
  have qa : 0<(qK K:ℝ) := qK_cast_pos
  have nz : α i≠0 := norm_pos_iff.mp (he ▸ qa)
  have qnz : q≠0 := by dsimp [q];exact_mod_cast (Fintype.card_ne_zero (α:=K))
  have hw : ‖w‖=1 := by simp [w,q,he,qa.ne']
  have hw₂ : ‖w^2‖=1 := by rw [norm_pow,hw,one_pow]
  let mass : ℝ := ∑ j, if w*α j/q=1 then (1:ℝ) else 0
  have hi : w*α i/q=1 := by dsimp [w];field_simp
  have large : 1≤mass := by
    have h := Finset.single_le_sum (f:=fun j => if w*α j/q=1 then (1:ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) (mem_univ i)
    simpa only [hi,ite_true] using h
  have H₁ : Tendsto (degreeMean (rotated χ w)) atTop (𝓝 (-mass)) := rotated_limit χ w hw α tr
  have force {b : ℝ} (H₂ : Tendsto (degreeMean (rotated (sqChar χ) (w^2))) atTop (𝓝 b)) :
      0<b := by
    have lim := (tendsto_const_nhds (x:=(3:ℝ))).add (H₁.const_mul 4) |>.add H₂
    have pos : 0≤3+4*(-mass)+b := le_of_tendsto_of_tendsto' tendsto_const_nhds lim (fun N =>
      by by_cases hn : 0<N
         · exact averaged_341 χ w hw N hn
         · simp [show N=0 by omega,degreeMean])
    linarith
  have principal : (sqChar χ).IsPrincipal := by
    by_contra h
    obtain ⟨d,β,trace₂⟩ := tr₂ h
    have c := force (rotated_limit (sqChar χ) (w^2) hw₂ β trace₂)
    exact (not_lt_of_ge (neg_nonpos.mpr (sum_nonneg fun j _ => by split_ifs <;> norm_num))) c
  have unitSq := force (principal_rotated_limit hm (sqChar χ) principal (w^2) hw₂)
  have w2 : w^2=1 := by by_contra h;simp [h] at unitSq
  refine ⟨principal,?_⟩
  rcases sq_eq_one_iff.mp w2 with h|h
  · exact Or.inl (by have h' := (div_eq_iff nz).mp h; simpa using h'.symm)
  · right
    have h' := (div_eq_iff nz).mp h
    linear_combination h'

private theorem proper_prime_power_error [CharP K 2] {m : K[X]} (χ : PolynomialCharacter m)
    {n : ℕ} (hn : 0<n) :
    ‖χ.eulerTrace n - n * ∑ P ∈ monicIrredFinsetK K n, χ.value P‖ ≤
      (n:ℝ)*(Real.sqrt (qK K))^n := by
  classical
  have q0 := (qK_cast_pos (K:=K)).le
  have q1 : (1:ℝ)≤qK K := by linarith [qK_cast_ge_two (K:=K)]
  have root1 := Real.one_le_sqrt.mpr q1
  let row (d : ℕ) := ∑ P ∈ monicIrredFinsetK K d,(d:ℂ)*(χ.value P)^(n/d)
  have er : χ.eulerTrace n - n*∑ P ∈ monicIrredFinsetK K n, χ.value P =
      ∑ d ∈ n.properDivisors, row d := by
    unfold PolynomialCharacter.eulerTrace
    rw [←Nat.insert_self_properDivisors hn.ne',sum_insert Nat.self_notMem_properDivisors]
    simp only [Nat.div_self hn,pow_one,←mul_sum,row]
    ring
  have bound (d : ℕ) (hd : d∈n.properDivisors) : ‖row d‖≤(Real.sqrt (qK K))^n := by
    obtain ⟨hdn,lt⟩ := Nat.mem_properDivisors.mp hd
    have dp := Nat.pos_of_mem_properDivisors hd
    have twice : 2*d≤n := by
      obtain ⟨k,rfl⟩ := hdn
      by_cases hk : 2≤k
      · simpa [mul_comm] using Nat.mul_le_mul_left d hk
      · interval_cases k <;> simp_all
    have rowbd : ‖row d‖ ≤ d * (Iq K d : ℝ) := by
      apply (norm_sum_le ..).trans
      calc
        _ ≤ ∑ _P ∈ monicIrredFinsetK K d,(d:ℝ) := sum_le_sum fun P _ => by
          rw [norm_mul,norm_pow,Complex.norm_natCast]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _)
            (by rw [χ.norm_eq];split_ifs <;>norm_num))
        _ = _ := by simp only [sum_const,nsmul_eq_mul,Iq];ring
    calc ‖row d‖ ≤ d*(Iq K d:ℝ) := rowbd
         _ ≤ (qK K:ℝ)^d := by exact_mod_cast Iq_upper_bound (K:=K) dp
         _ = (Real.sqrt (qK K))^(2*d) := by rw [pow_mul,Real.sq_sqrt q0]
         _ ≤ _ := pow_le_pow_right₀ root1 twice
  rw [er]
  apply (norm_sum_le ..).trans ((sum_le_sum bound).trans ?_)
  have count : n.properDivisors.card ≤ n := by
    simpa using (card_le_card (show n.properDivisors ⊆ range n from
      fun d hd => mem_range.mpr (Nat.mem_properDivisors.mp hd).2))
  simp only [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)

set_option maxHeartbeats 1600000 in
/-- A strict reciprocal-root bound, however small its improvement on q,
implies cancellation in the ordinary degree-n prime average. The higher
prime powers and the prime-count denominator are estimated explicitly. -/
theorem prime_mean_of_strict_roots [CharP K 2] {m : K[X]} (χ : PolynomialCharacter m)
    {ι : Type*} [Fintype ι] (α : ι→ℂ)
    (tr : ∀ n:ℕ, 0<n → χ.eulerTrace n= -(∑ i,(α i)^n))
    (strict : ∀ i, ‖α i‖ < (qK K:ℝ)) :
    Tendsto (fun n => (∑ P ∈ monicIrredFinsetK K n, χ.value P)/(Iq K n:ℂ)) atTop (𝓝 0) := by
  classical
  let q : ℝ := qK K
  have q0 : 0<q := qK_cast_pos
  have q1 : 1<q := by dsimp only [q];linarith [qK_cast_ge_two (K:=K)]
  let r := Real.sqrt q / q
  have rnon : 0≤r := div_nonneg (Real.sqrt_nonneg _) q0.le
  have rsmall : r<1 := (div_lt_one q0).mpr ((Real.sqrt_lt' q0).mpr (by nlinarith))
  let seq (n : ℕ) := ∑ i,(‖α i‖/q)^n
  have seq0 : Tendsto seq atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum univ (fun i _ =>
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg (α i)) q0.le)
        ((div_lt_one q0).mpr (strict i)))
  have major : Tendsto (fun n : ℕ => 2*(seq n + n*r^n)) atTop (𝓝 0) := by
    simpa using (seq0.add (tendsto_self_mul_const_pow_of_lt_one rnon rsmall)).const_mul 2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ major
  filter_upwards [eventually_ge_atTop 1] with n hn
  let S := ∑ P ∈ monicIrredFinsetK K n, χ.value P
  have qn := pow_pos q0 n
  have piLow : q^n ≤ 2*((n:ℝ)*Iq K n) := by dsimp [q];exact_mod_cast Iq_lower_bound (K:=K) hn
  have ip : 0<(Iq K n:ℝ) := by
    by_contra! hz
    have hh := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hz
    linarith
  have er := proper_prime_power_error χ hn
  have hh := norm_sub_le (χ.eulerTrace n) (χ.eulerTrace n-(n:ℂ)*S)
  rw [sub_sub_cancel,norm_mul,Complex.norm_natCast] at hh
  have A : (n:ℝ)*‖S‖≤(∑ i,‖α i‖^n)+n*(Real.sqrt q)^n := by
    have et : ‖χ.eulerTrace n‖≤∑ i,‖α i‖^n := by
      rw [tr n hn,norm_neg]
      simpa only [norm_pow] using (norm_sum_le (univ : Finset ι) (fun i => (α i)^n))
    exact hh.trans (add_le_add et er)
  have pre : ‖S‖/(Iq K n:ℝ) ≤ 2*(((n:ℝ)*‖S‖)/q^n) := by
    rw [←mul_div_assoc,div_le_div_iff₀ ip qn]
    nlinarith only [mul_le_mul_of_nonneg_right piLow (norm_nonneg S)]
  rw [norm_div,Complex.norm_natCast]
  apply (pre.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right A qn.le)
    (by norm_num : (0:ℝ)≤2))).trans_eq
  simp only [seq,r,div_pow,sum_div,add_div,mul_div_assoc]

end SuperPolyChar2.Part46l
