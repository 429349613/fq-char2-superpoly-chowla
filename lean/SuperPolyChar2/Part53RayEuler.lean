import SuperPolyChar2.Part47i2NewtonRoots
import SuperPolyChar2.Part53RayPolynomial

/-! # Joint ray characters: exact Newton–Euler coefficients and reciprocal roots -/
namespace SuperPolyChar2.Part53RayEuler
open Polynomial Finset Char2Chowla.Part27a1
open Part53RayPolynomial Part53RaySeries Part53HayesUnits
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

/-- A weight only on monics: no periodicity or artificial extension to zero
and nonmonic polynomials is required for the Newton–Euler argument. -/
structure MonicWeight (K : Type*) [Field K] where
  value : ∀ (F : K[X]), F.Monic → ℂ
  one : value 1 monic_one = 1
  mul : ∀ {F G : K[X]} (hF : F.Monic) (hG : G.Monic),
    value (F*G) (hF.mul hG) = value F hF * value G hG

def MonicWeight.coeff (v : MonicWeight K) (n : ℕ) : ℂ :=
  ∑ F : MonicDegK K n, v.value F.1 F.2.1

def MonicWeight.trace (v : MonicWeight K) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, ∑ P ∈ monicIrredFinsetK K d,
    (d : ℂ) * (if hp : P.Monic then v.value P hp else 0)^(n/d)

omit [Fintype K] in
private theorem value_pow (v : MonicWeight K) {P : K[X]} (hp : P.Monic) (e : ℕ) :
    v.value (P^e) (hp.pow e) = (v.value P hp)^e := by
  induction e with
  | zero => simpa using v.one
  | succ e ih =>
    have h := congrArg (fun z : {F : K[X] // F.Monic} => v.value z.1 z.2) (Subtype.ext (pow_succ P e) : (⟨P^(e+1),hp.pow (e+1)⟩ : {F : K[X] // F.Monic}) = ⟨P^e*P,(hp.pow e).mul hp⟩)
    rw [pow_succ (v.value P hp) e]
    refine h.trans ?_
    exact (v.mul (hp.pow e) hp).trans (by rw [ih])

private theorem divisor_sum (v : MonicWeight K) {b : K[X]} (hb : b.Monic)
    {j n : ℕ} (dj : b.natDegree=j) (hjn : j≤n) :
    (∑ F : MonicDegK K n, if b ∣ F.1 then v.value F.1 F.2.1 else 0) =
      v.value b hb * v.coeff (n-j) := by
  classical
  let lift (a : MonicDegK K (n-j)) : MonicDegK K n :=
    ⟨b*a.1,hb.mul a.2.1,by rw [hb.natDegree_mul a.2.1,dj,a.2.2];omega⟩
  have inj : Function.Injective lift := fun _ _ h =>
    Subtype.ext (mul_left_cancel₀ hb.ne_zero (congrArg Subtype.val h))
  have heq : univ.filter (fun F : MonicDegK K n => b ∣ F.1) = univ.image lift := by
    ext F
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨a,ha⟩
      have am := Monic.of_mul_monic_left hb (ha ▸ F.2.1)
      have deg := F.2.2
      rw [ha,hb.natDegree_mul am,dj] at deg
      exact ⟨⟨a,am,by omega⟩,Subtype.ext ha.symm⟩
    · rintro ⟨a,rfl⟩
      exact dvd_mul_right ..
  rw [← sum_filter,heq,sum_image inj.injOn,MonicWeight.coeff,mul_sum]
  exact sum_congr rfl fun a _ => v.mul hb a.2.1

/-- Exact coefficient identity for a polynomial character, including
principal and imprimitive characters. -/
theorem monicSum_recurrence (v : MonicWeight K) (n : ℕ) :
    (n:ℂ)*v.coeff n = ∑ j ∈ Icc 1 n, v.trace j * v.coeff (n-j) := by
  classical
  calc
    _ = ∑ F : MonicDegK K n, ∑ j ∈ Icc 1 n, ∑ d ∈ j.divisors,
        ∑ P ∈ monicIrredFinsetK K d, if P^(j/d) ∣ F.1 then (d:ℂ)*v.value F.1 F.2.1 else 0 := by
      rw [MonicWeight.coeff,mul_sum]
      apply sum_congr rfl
      intro F _
      have H := Part47i.prime_power_degree F.2.1
      rw [F.2.2] at H
      have HC := congrArg (Nat.cast : ℕ→ℂ) H
      simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero] at HC
      rw [← HC]
      simp only [sum_mul,ite_mul,zero_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [MonicWeight.trace,sum_mul,sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [sum_mul,sum_comm]
      apply sum_congr rfl
      intro P hP
      obtain ⟨hp,hdeg,_⟩ := mem_monicIrredFinsetK.mp hP
      have powerDeg : (P^(j/d)).natDegree=j := by
        rw [hp.natDegree_pow,hdeg,Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1]
      have H := divisor_sum v (hp.pow (j/d)) powerDeg (mem_Icc.mp hj).2
      calc _ = (d:ℂ) * ∑ F : MonicDegK K n, if P^(j/d) ∣ F.1 then v.value F.1 F.2.1 else 0 := by
                 simp only [mul_sum,mul_ite,mul_zero]
           _ = _ := by rw [H,value_pow,dite_eq_left hp,mul_assoc]


omit [Fintype K] in
def rayWeight (M : K[X]) (k : ℕ) (chi : Ray M k →* ℂ) : MonicWeight K where
  value := rayValue M k chi
  one := by
    have h := value_mul M k chi (P:=1) (Q:=1) monic_one monic_one
    simp only [one_mul] at h
    have nz : rayValue M k chi 1 monic_one ≠ 0 := by
      unfold rayValue point
      have hu : IsUnit (AdjoinRoot.mk M (1 : K[X])) := by simpa only [map_one] using isUnit_one
      simp only [dite_eq_left hu,Option.elim_some]
      intro hz
      have he := congrArg (fun z : ℂ => z * chi ((hu.unit, reverseUnit k (monic_one : (1 : K[X]).Monic))⁻¹)) hz
      rw [zero_mul,← map_mul,mul_inv_cancel,map_one] at he
      exact one_ne_zero he
    exact mul_left_cancel₀ nz (by rw [mul_one,← h])
  mul := fun hF hG => value_mul M k chi hF hG

theorem ray_coeff (M : K[X]) (k : ℕ) (chi : Ray M k →* ℂ) (n : ℕ) :
    (rayWeight M k chi).coeff n = coeffRay M k chi n := by
  apply sum_congr rfl
  rintro ⟨F,hF,dF⟩ _
  subst n
  rfl

theorem MonicWeight.coeff_zero (v : MonicWeight K) : v.coeff 0 = 1 := by
  let o : MonicDegK K 0 := ⟨1,monic_one,natDegree_one⟩
  unfold MonicWeight.coeff
  rw [sum_eq_single o]
  · exact v.one
  · intro a _ ha
    exact (ha (Subtype.ext (eq_one_of_monic_natDegree_zero a.2.1 a.2.2))).elim
  · simp

/-- Exact trace identity for any multiplicative monic weight whose ordinary
degree series is a polynomial. -/
theorem trace_from_polynomial (v : MonicWeight K) (p : ℂ[X])
    (hp : ∀ n, p.coeff n = v.coeff n) {d : ℕ} (a : Fin d → ℂ)
    (ha : p = ∏ i, (1 - C (a i) * X)) (j : ℕ) (hj : 1 ≤ j) :
    v.trace j = -(∑ i, (a i)^j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have H := monicSum_recurrence v (n+1)
    have E := Part47i.root_recurrence a p ha n
    simp_rw [hp] at E
    have translate (f : ℕ → ℂ) : (∑ k ∈ Icc 1 (n+1),f k) = ∑ k ∈ range (n+1), f (k+1) := by
      refine sum_bij' (fun k _ => k-1) (fun k _ => k+1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_range]; obtain ⟨_,_⟩ := mem_Icc.mp hk; omega
      · intro k hk; rw [mem_range] at hk; exact mem_Icc.mpr (by omega)
      · intro k hk; obtain ⟨_,_⟩ := mem_Icc.mp hk; omega
      · intro k _; omega
      · intro k hk; obtain ⟨_,_⟩ := mem_Icc.mp hk; congr 1; omega
    rw [translate] at H
    simp only [Nat.add_sub_add_right] at H
    rw [sum_range_succ] at H E
    have prior : (∑ k ∈ range n, v.trace (k+1)*v.coeff (n-k)) =
        ∑ k ∈ range n, (-(∑ i, (a i)^(k+1)))*v.coeff (n-k) := by
      apply sum_congr rfl
      intro k hk
      rw [ih (k+1) (by rw [mem_range] at hk; omega) (by omega)]
    rw [prior] at H
    simp only [Nat.sub_self,MonicWeight.coeff_zero,mul_one] at H E
    exact add_left_cancel (H.symm.trans E)

/-- The actual joint Hayes polynomial, not a modeled Euler series, has
reciprocal roots giving every prime-power trace. -/
theorem ray_reciprocal_traces {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k →* ℂ) (non : ∃ g, chi g ≠ 1) :
    ∃ a : Fin (rayPolynomial M k chi).natDegree → ℂ,
      rayPolynomial M k chi = ∏ i, (1 - C (a i) * X) ∧
      ∀ j : ℕ, 1 ≤ j → (rayWeight M k chi).trace j = -(∑ i, (a i)^j) := by
  have hc (n : ℕ) : (rayPolynomial M k chi).coeff n = (rayWeight M k chi).coeff n :=
    (coeff_rayPolynomial hm chi non n).trans (ray_coeff M k chi n).symm
  obtain ⟨a,ha⟩ := Part47i.factor_unit_constant _ _ rfl ((hc 0).trans (rayWeight M k chi).coeff_zero)
  exact ⟨a,ha,trace_from_polynomial _ _ hc a ha⟩

theorem norm_trace_le [CharP K 2] (v : MonicWeight K)
    (b : ∀ P (hP : P.Monic), ‖v.value P hP‖ ≤ 1) {j : ℕ} (hj : 1 ≤ j) :
    ‖v.trace j‖ ≤ (qK K : ℝ)^j := by
  classical
  calc
    _ ≤ ∑ d ∈ j.divisors, ‖∑ P ∈ monicIrredFinsetK K d, (d : ℂ) * (if hp : P.Monic then v.value P hp else 0)^(j/d)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ d ∈ j.divisors, ∑ _P ∈ monicIrredFinsetK K d, (d : ℝ) := by
      apply sum_le_sum
      intro d _
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro P hP
      rw [dite_eq_left (mem_monicIrredFinsetK.mp hP).1]
      rw [norm_mul, Complex.norm_natCast, norm_pow]
      apply mul_le_of_le_one_right (by positivity)
      apply pow_le_one₀ (norm_nonneg _)
      exact b _ _
    _ = (qK K : ℝ)^j := by
      have h := sum_divisors_mul_Iq_eq_pow (K := K) j hj
      simp only [sum_const, nsmul_eq_mul]
      change ∑ d ∈ j.divisors, (Iq K d : ℝ) * d = (qK K : ℝ)^j
      exact_mod_cast (by simpa only [mul_comm] using h :
        ∑ d ∈ j.divisors, Iq K d * d = qK K ^ j)

theorem norm_rayValue_le [CharP K 2] {M : K[X]} (hm : M.Monic) (k : ℕ)
    (chi : Ray M k →* ℂ) (P : K[X]) (hP : P.Monic) :
    ‖rayValue M k chi P hP‖ ≤ 1 := by
  let : Fintype (AdjoinRoot M) := Part46l4.residueFintype hm
  let : Fintype (Trunc K k) := Part46l4.residueFintype (monic_X.pow _)
  let : Fintype (Ray M k) := Fintype.ofFinite _
  unfold rayValue
  cases point M k P.natDegree ⟨P,hP,rfl⟩ with
  | none => simp
  | some g =>
    simp only [Option.elim_some]
    apply le_of_eq
    refine Complex.norm_eq_one_of_pow_eq_one ?_ (orderOf_pos g).ne'
    rw [←map_pow,pow_orderOf_eq_one,map_one]

theorem ray_spectral_radius [CharP K 2] {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k →* ℂ) {d : ℕ} (a : Fin d → ℂ)
    (ha : ∀ j : ℕ, 1 ≤ j → (rayWeight M k chi).trace j = -(∑ i, (a i)^j))
    (i : Fin d) : ‖a i‖ ≤ (qK K : ℝ) := by
  apply Part46l.reciprocal_norm_le_of_trace_bound (qK_cast_pos (K:=K)) a _ i
  intro n hn
  have H := norm_trace_le (rayWeight M k chi) (norm_rayValue_le hm k chi) hn
  simpa only [ha n hn,norm_neg] using H

omit [Fintype K] in
def MonicWeight.sq (v : MonicWeight K) : MonicWeight K where
  value := fun P h => (v.value P h)^2
  one := by rw [v.one,one_pow]
  mul := by intro _ _ h g; rw [v.mul h g,mul_pow]

private theorem three_four_one (w : ℂ) (hw : ‖w‖≤1) :
    0 ≤ 3 + 4*w.re + (w^2).re := by
  rw [sq,Complex.mul_re]
  have hsq := mul_self_le_mul_self (norm_nonneg w) hw
  have he := Complex.sq_norm w
  rw [Complex.normSq_apply] at he
  nlinarith only [he,hsq,sq_nonneg (1+w.re)]

theorem trace_positive [CharP K 2] (v : MonicWeight K)
    (b : ∀ P (hP : P.Monic), ‖v.value P hP‖ ≤ 1)
    (w : ℂ) (hw : ‖w‖=1) {n : ℕ} (hn : 0<n) :
    0 ≤ 3*(qK K:ℝ)^n + 4*(w^n * v.trace n).re +
      ((w^n)^2 * v.sq.trace n).re := by
  classical
  let a (P : K[X]) := if hP : P.Monic then v.value P hP else 0
  have v2 (P : K[X]) :
      (if hp : P.Monic then v.sq.value P hp else 0) = a P ^ 2 := by
    by_cases hP : P.Monic <;> simp [a,MonicWeight.sq,hP]
  have ab (P : K[X]) : ‖a P‖≤1 := by
    by_cases hP : P.Monic
    · simpa only [a,dite_eq_left hP] using b P hP
    · simp [a,hP]
  have term (d : ℕ) (P : K[X]) :
      0 ≤ 3*(d:ℝ) + 4*(w^n * ((d:ℂ)*(a P)^(n/d))).re +
        ((w^n)^2 * ((d:ℂ)*((a P)^2)^(n/d))).re := by
    let z := w^n*(a P)^(n/d)
    have hz : ‖z‖≤1 := by
      simp only [z,norm_mul,norm_pow,hw,one_pow,one_mul]
      exact pow_le_one₀ (norm_nonneg _) (ab P)
    have hsq : ((a P)^2)^(n/d)=((a P)^(n/d))^2 := by
      rw [←pow_mul,←pow_mul,Nat.mul_comm 2]
    rw [hsq, show w^n*((d:ℂ)*(a P)^(n/d))=(d:ℂ)*z by dsimp [z];ring,
      show (w^n)^2*((d:ℂ)*((a P)^(n/d))^2)=(d:ℂ)*z^2 by dsimp [z];ring]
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
  unfold MonicWeight.trace
  simp_rw [v2]
  simpa only [a,Finset.mul_sum,Complex.re_sum,Finset.sum_add_distrib] using sumpos

omit [Fintype K] in
private theorem weight_ext {v u : MonicWeight K} (h : v.value = u.value) : v = u := by
  cases v
  cases u
  cases h
  rfl

omit [Fintype K] in
theorem ray_square (M : K[X]) (k : ℕ) (chi : Ray M k →* ℂ) :
    (rayWeight M k chi).sq = rayWeight M k (chi^2) := by
  apply weight_ext
  funext P hP
  let pt := point M k P.natDegree ⟨P,hP,rfl⟩
  change (pt.elim (0 : ℂ) fun g => chi g)^2 =
    pt.elim (0 : ℂ) (fun g => (chi^2 : Ray M k →* ℂ) g)
  cases pt with
  | none => simp
  | some g => exact (MonoidHom.pow_apply chi 2 g).symm

theorem ray_trace_positive [CharP K 2] {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k →* ℂ) (w : ℂ) (hw : ‖w‖=1) {n : ℕ} (hn : 0 < n) :
    0 ≤ 3*(qK K:ℝ)^n + 4*(w^n * (rayWeight M k chi).trace n).re +
      ((w^n)^2 * (rayWeight M k (chi^2)).trace n).re := by
  simpa only [ray_square] using
    trace_positive (rayWeight M k chi) (norm_rayValue_le hm k chi) w hw hn

end
end SuperPolyChar2.Part53RayEuler
