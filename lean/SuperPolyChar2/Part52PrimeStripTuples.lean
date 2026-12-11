import SuperPolyChar2.Part52PrimeStripMass

/-! # Weighted two-prime and three-prime strip estimates -/
namespace SuperPolyChar2.Part52PrimeStripTuples

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part52LocalDensity Part52DyadicCoefficients Part52DyadicBrackets
open Part52DyadicPrimeGap Part52PrimeSieveError Part52PrimeStripMass
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private theorem count_le (n d : ℕ) (np : 0<n) (hd : n≤4*d) :
    (Iq K d:ℝ) ≤ 4*(qK K:ℝ)^d/(n:ℝ) := by
  have npos : (0:ℝ)<n := by exact_mod_cast np
  have hd' : (n:ℝ)≤4*(d:ℝ) := by exact_mod_cast hd
  have I := Iq_upper_bound (K:=K) (show 1≤d by omega)
  have I' : (d:ℝ)*(Iq K d:ℝ)≤(qK K:ℝ)^d := by exact_mod_cast I
  apply (le_div_iff₀ npos).mpr
  have H := mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α:=ℝ) (Iq K d))
  nlinarith only [H,I']

omit [CharP K 2] in
private theorem large_prime_unit {P Q h : K[X]} {d z : ℕ}
    (hp : P∈monicIrredFinsetK K d) (hq : Q∈densityPrimes h z) (dz : z<d) :
    IsCoprime P Q := by
  obtain ⟨_,pi,pd⟩ := mem_monicIrredFinsetK_iff.mp hp
  obtain ⟨j,hj,hQ⟩ := mem_biUnion.mp (mem_filter.mp hq).1
  have qd := (mem_monicIrredFinsetK_iff.mp hQ).2.2
  have hz := (mem_Icc.mp hj).2
  apply pi.coprime_iff_not_dvd.mpr
  intro e
  have hi := natDegree_le_of_dvd e (mem_monicIrredFinsetK_iff.mp hQ).1.ne_zero
  omega

noncomputable def stripConstant (h : K[X]) : ℝ :=
  8*Real.exp (Real.log ((max 2 (h.natDegree+1):ℕ):ℝ)+8)+4

omit [Fintype K] [CharP K 2] in
private theorem C0 (h : K[X]) : 0≤stripConstant h := by unfold stripConstant; positivity

private theorem last_on_scale {R T n m z k : ℕ}
    (rp : 0<R) (tp : 0<T) (np : 0<n) (mn : n≤4*m) (room : 6*R≤m)
    (support : 4*(k+2)*z≤R) (U : K[X]) {h : K[X]} (h0 : h≠0)
    (hz : max 2 (h.natDegree+1)≤z)
    (g : gapRate k≤1)
    (budget : scaledBudget K R T m ≤ (qK K:ℝ)^m/(z:ℝ))
    (unit : ∀ P∈densityPrimes h z, IsCoprime U P) :
    (∑ P∈monicIrredFinsetK K m, actual h z (deep k) (U*P+h)) ≤
      stripConstant h*(qK K:ℝ)^m/((n:ℝ)*(z:ℝ)) := by
  let D := Real.exp (Real.log ((max 2 (h.natDegree+1):ℕ):ℝ)+8)
  let q : ℝ := qK K
  have qp : 0<q := qK_cast_pos (K:=K)
  have zp : (0:ℝ)<z := by exact_mod_cast (show 0<z by omega)
  have np' : (0:ℝ)<n := by exact_mod_cast np
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have mn' : (n:ℝ)≤4*(m:ℝ) := by exact_mod_cast mn
  have hD : densityProduct h z≤D/(z:ℝ) := (density_bounds h0 hz).2
  have D0 : 0≤D := (Real.exp_pos _).le
  have gr0 : 0≤gapRate k := by unfold gapRate; positivity
  have model : densityProduct h z*(1+gapRate k)≤ D/(z:ℝ)*2 :=
    mul_le_mul hD (by linarith only [g]) (by linarith only [gr0]) (by positivity)
  have inv : (q^m/(z:ℝ))/(m:ℝ) ≤ 4*q^m/((n:ℝ)*(z:ℝ)) := by
    rw [div_div]
    apply (div_le_div_iff₀ (mul_pos zp mp) (mul_pos np' zp)).mpr
    have H := mul_le_mul_of_nonneg_left mn'
      (show 0≤q^m*(z:ℝ) by positivity)
    nlinarith only [H]
  have err := (div_le_div_of_nonneg_right budget mp.le).trans inv
  have H := last_prime_weight_le rp tp (by omega) room support U h unit
  refine H.trans ((add_le_add (mul_le_mul (count_le n m np mn) model
    (by have H0 := (density_bounds h0 hz).1
        exact mul_nonneg ((div_nonneg (Real.exp_pos _).le zp.le).trans H0)
          (by linarith only [gr0])) (by positivity)) err).trans_eq ?_)
  unfold stripConstant
  change 4*q^m/(n:ℝ)*(D/(z:ℝ)*2)+4*q^m/((n:ℝ)*(z:ℝ)) =
    (8*D+4)*q^m/((n:ℝ)*(z:ℝ))
  ring

/-- Ordered prime pairs in a degree strip, with no assumption on
distinctness of the primes. -/
theorem pair_strip {R T n z k : ℕ} (s : Finset ℕ)
    (rp : 0<R) (tp : 0<T) (np : 0<n) (support : 4*(k+2)*z≤R)
    {h : K[X]} (h0 : h≠0) (hz : max 2 (h.natDegree+1)≤z) (g : gapRate k≤1)
    (hd : ∀ d∈s, d≤n ∧ z<d ∧ n≤4*d ∧ n≤4*(n-d) ∧ 6*R≤n-d)
    (budget : ∀ d∈s, scaledBudget K R T (n-d)≤(qK K:ℝ)^(n-d)/(z:ℝ)) :
    (∑ d∈s, ∑ P∈monicIrredFinsetK K d, ∑ Q∈monicIrredFinsetK K (n-d),
      actual h z (deep k) (P*Q+h)) ≤
      (s.card:ℝ)*(4*stripConstant h*(qK K:ℝ)^n/((n:ℝ)^2*(z:ℝ))) := by
  let q : ℝ := qK K
  have q0 : 0≤q := Nat.cast_nonneg _
  have npos : (0:ℝ)<n := by exact_mod_cast np
  have zpos : (0:ℝ)<z := by exact_mod_cast (show 0<z by omega)
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro d ds
  obtain ⟨dn,zd,hd1,hd2,room⟩ := hd d ds
  have H := sum_le_sum (s:=monicIrredFinsetK K d) fun P hp =>
    last_on_scale rp tp np hd2 room support P h0 hz g (budget d ds)
      (fun _ hQ => large_prime_unit hp hQ zd)
  simp only [sum_const,nsmul_eq_mul] at H
  change _ ≤ (Iq K d:ℝ)*(stripConstant h*q^(n-d)/((n:ℝ)*(z:ℝ))) at H
  apply H.trans
  refine (mul_le_mul_of_nonneg_right (count_le n d np hd1)
    (div_nonneg (mul_nonneg (C0 h) (pow_nonneg q0 _)) (by positivity))).trans_eq ?_
  change 4*q^d/(n:ℝ)*(stripConstant h*q^(n-d)/((n:ℝ)*(z:ℝ))) =
    4*stripConstant h*q^n/((n:ℝ)^2*(z:ℝ))
  have e : q^n=q^d*q^(n-d) := by rw [←pow_add,Nat.add_sub_of_le dn]
  rw [e]
  ring

/-- Ordered prime triples in a degree strip. The first two degrees
parametrize the final degree; repeated primes are still included. -/
theorem triple_strip {R T n z k : ℕ} (s : Finset (ℕ×ℕ))
    (rp : 0<R) (tp : 0<T) (np : 0<n) (support : 4*(k+2)*z≤R)
    {h : K[X]} (h0 : h≠0) (hz : max 2 (h.natDegree+1)≤z) (g : gapRate k≤1)
    (hd : ∀ ab∈s, ab.1+ab.2≤n ∧ z<ab.1 ∧ z<ab.2 ∧
      n≤4*ab.1 ∧ n≤4*ab.2 ∧ n≤4*(n-(ab.1+ab.2)) ∧ 6*R≤n-(ab.1+ab.2))
    (budget : ∀ ab∈s, scaledBudget K R T (n-(ab.1+ab.2))≤
      (qK K:ℝ)^(n-(ab.1+ab.2))/(z:ℝ)) :
    (∑ ab∈s, ∑ P∈monicIrredFinsetK K ab.1, ∑ Q∈monicIrredFinsetK K ab.2,
      ∑ S∈monicIrredFinsetK K (n-(ab.1+ab.2)), actual h z (deep k) (P*Q*S+h)) ≤
      (s.card:ℝ)*(16*stripConstant h*(qK K:ℝ)^n/((n:ℝ)^3*(z:ℝ))) := by
  let q : ℝ := qK K
  have q0 : 0≤q := Nat.cast_nonneg _
  have npos : (0:ℝ)<n := by exact_mod_cast np
  have zpos : (0:ℝ)<z := by exact_mod_cast (show 0<z by omega)
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro ab hab
  obtain ⟨dn,z1,z2,h1,h2,h3,room⟩ := hd ab hab
  let m := n-(ab.1+ab.2)
  let D := stripConstant h*q^m/((n:ℝ)*(z:ℝ))
  have D0 : 0≤D := by
    dsimp [D]
    exact div_nonneg (mul_nonneg (C0 h) (pow_nonneg q0 _)) (by positivity)
  have H : (∑ P∈monicIrredFinsetK K ab.1, ∑ Q∈monicIrredFinsetK K ab.2,
      ∑ S∈monicIrredFinsetK K m, actual h z (deep k) (P*Q*S+h)) ≤
      ∑ _P∈monicIrredFinsetK K ab.1, ∑ _Q∈monicIrredFinsetK K ab.2, D := by
    apply sum_le_sum
    intro P hp
    apply sum_le_sum
    intro Q hq
    exact last_on_scale rp tp np h3 room support (P*Q) h0 hz g (budget ab hab)
      (fun _ hs => IsCoprime.mul_left (large_prime_unit hp hs z1) (large_prime_unit hq hs z2))
  apply H.trans
  simp only [sum_const,nsmul_eq_mul]
  change (Iq K ab.1:ℝ)*((Iq K ab.2:ℝ)*D) ≤ _
  have H1 := count_le (K:=K) n ab.1 np h1
  have H2 := mul_le_mul_of_nonneg_right (count_le (K:=K) n ab.2 np h2) D0
  refine (mul_le_mul H1 H2 (by positivity) (by positivity)).trans_eq ?_
  have e : q^n = q^ab.1*q^ab.2*q^m := by
    rw [←pow_add,←pow_add,show ab.1+ab.2+m=n from Nat.add_sub_of_le dn]
  rw [e]
  dsimp only [D]
  ring

end SuperPolyChar2.Part52PrimeStripTuples
#print axioms SuperPolyChar2.Part52PrimeStripTuples.pair_strip

#print axioms SuperPolyChar2.Part52PrimeStripTuples.triple_strip
