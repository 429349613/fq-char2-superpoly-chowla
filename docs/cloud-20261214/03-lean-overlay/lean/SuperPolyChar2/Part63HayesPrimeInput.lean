import SuperPolyChar2.Part53RayPrime
import SuperPolyChar2.Part33aSelberg1DApModQ
import SuperPolyChar2.Part63RayPlancherel

/-!
# Hayes rays: the precise reciprocal-root input and its consequences

This file does **not** prove the Weil–Rhin root bound. It is an explicit
hypothesis on the actual joint ray polynomial. All degrees, Euler traces,
proper-prime-power errors and extra exclusions below are then derived.
No primitivity, squarefree modulus or fixed conductor restriction is imposed.
-/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1
open Part53RaySeries Part53RayPolynomial Part53RayEuler Part53RayPrime
open scoped Classical
noncomputable section

/-- The analytic input has no global inhabitant here. The finite part is
monic (including `1`), the top length is arbitrary, and imprimitive roots
of reciprocal norm one are permitted. -/
structure HayesSqrtRoots (K : Type*) [Field K] [Fintype K] : Prop where
  nonprincipal : ∀ {M : K[X]}, M.Monic → ∀ {k : ℕ} (χ : Ray M k →* ℂ),
    (∃ g, χ g ≠ 1) → ∀ {z : ℂ}, (rayPolynomial M k χ).IsRoot z →
    ‖z⁻¹‖ ≤ Real.sqrt (qK K)

variable {K : Type*} [Field K] [Fintype K] {M : K[X]} {k : ℕ}

/-- The actual L polynomial has strictly fewer than deg M + k roots,
counted with multiplicity. This also rules out conductor budget zero. -/
theorem hayes_degree_lt (hm : M.Monic) (χ : Ray M k →* ℂ) (hnp : ∃ g, χ g ≠ 1) :
    (rayPolynomial M k χ).natDegree < M.natDegree + k := by
  have h0 : (rayPolynomial M k χ).coeff 0 = 1 := by
    rw [coeff_rayPolynomial hm χ hnp, ← ray_coeff, MonicWeight.coeff_zero]
  have hp : rayPolynomial M k χ ≠ 0 := by
    intro he
    rw [he, coeff_zero] at h0
    exact zero_ne_one h0
  by_contra! hs
  apply leadingCoeff_ne_zero.mpr hp
  rw [leadingCoeff, coeff_rayPolynomial hm χ hnp]
  exact coefficient_zero hm hs χ hnp

/-- Pass the root condition to the reciprocal factors obtained by Newton–Euler. -/
theorem HayesSqrtRoots.factor_bound (H : HayesSqrtRoots K) (hm : M.Monic)
    (χ : Ray M k →* ℂ) (hnp : ∃ g, χ g ≠ 1) {d : ℕ} (a : Fin d → ℂ)
    (ha : rayPolynomial M k χ = ∏ i, (1 - C (a i) * X)) (i : Fin d) :
    ‖a i‖ ≤ Real.sqrt (qK K) := by
  by_cases h : a i = 0
  · rw [h, norm_zero]
    exact Real.sqrt_nonneg _
  have hr : (rayPolynomial M k χ).IsRoot (a i)⁻¹ := by
    rw [IsRoot.def, ha, eval_prod]
    apply Finset.prod_eq_zero (mem_univ i)
    rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_inv_cancel₀ h, sub_self]
  simpa only [inv_inv] using H.nonprincipal hm χ hnp hr

/-- Uniform bound for the actual degree-j von Mangoldt trace. -/
theorem HayesSqrtRoots.trace_bound (H : HayesSqrtRoots K) (hm : M.Monic)
    (χ : Ray M k →* ℂ) (hnp : ∃ g, χ g ≠ 1) {j : ℕ} (hj : 0 < j) :
    ‖(rayWeight M k χ).trace j‖ ≤
      ((M.natDegree : ℝ) + k - 1) * (Real.sqrt (qK K))^j := by
  obtain ⟨a, ha, ht⟩ := ray_reciprocal_traces hm χ hnp
  rw [ht j hj, norm_neg]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _i : Fin (rayPolynomial M k χ).natDegree, (Real.sqrt (qK K))^j := by
      apply sum_le_sum
      intro i _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (H.factor_bound hm χ hnp a ha i) _
    _ ≤ _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [le_sub_iff_add_le]
      exact_mod_cast hayes_degree_lt hm χ hnp

/-- At top length zero every polynomial character in the Part 47
interface gives exactly a joint ray polynomial, not merely an estimate. -/
theorem hayes_dirichlet_polynomial (χ : Part47c.PolynomialCharacter M)
    (hnp : ¬ χ.IsPrincipal) :
    ∃ ψ : Ray M 0 →* ℂ, (∃ g, ψ g ≠ 1) ∧ χ.lPolynomial = rayPolynomial M 0 ψ := by
  choose rep hrep using (show ∀ g : AdjoinRoot M, ∃ F, AdjoinRoot.mk M F = g from
    AdjoinRoot.mk_surjective)
  let ψ : Ray M 0 →* ℂ :=
    { toFun := fun x => χ.value (rep (x.1 : AdjoinRoot M))
      map_one' := by
        change χ.value (rep (1 : AdjoinRoot M)) = 1
        apply Eq.trans _ (map_one χ.value)
        apply χ.periodic
        rw [← AdjoinRoot.mk_eq_mk, hrep, map_one]
      map_mul' := by
        intro x y
        change χ.value (rep ((x.1 : AdjoinRoot M) * y.1)) =
          χ.value (rep (x.1 : AdjoinRoot M)) * χ.value (rep (y.1 : AdjoinRoot M))
        rw [← map_mul]
        apply χ.periodic
        rw [← AdjoinRoot.mk_eq_mk, hrep, map_mul, hrep, hrep] }
  have hu (P : K[X]) (h : IsUnit (AdjoinRoot.mk M P))
      (z : Part53HayesUnits.oneUnits (K := K) 0) : ψ (h.unit,z) = χ.value P := by
    apply χ.periodic
    exact AdjoinRoot.mk_eq_mk.mp (hrep _ |>.trans h.unit_spec)
  refine ⟨ψ, ?_, ?_⟩
  · by_contra! h
    apply hnp
    intro P hp
    exact (hu P ((Part46l4.unit_mk_iff M P).mpr hp) 1).symm.trans (h _)
  · unfold Part47c.PolynomialCharacter.lPolynomial rayPolynomial
    rw [Nat.add_zero]
    apply sum_congr rfl
    intro d _
    congr 1
    unfold Part47c.PolynomialCharacter.monicSum coeffRay
    apply sum_congr rfl
    intro P _
    unfold point
    by_cases hp : IsUnit (AdjoinRoot.mk M P.val)
    · rw [dite_eq_left hp, Option.elim_some]
      exact (hu P.val hp _).symm
    · rw [dite_eq_right hp, Option.elim_none, ← norm_eq_zero, χ.norm_eq]
      exact ite_eq_right ((Part46l4.unit_mk_iff M P.val).not.mp hp)

/-- One explicit joint-ray hypothesis supplies the old finite-modulus
reciprocal-root interface as well; the converse is not assumed. -/
theorem HayesSqrtRoots.toWeil1948Inputs (H : HayesSqrtRoots K) :
    Part47c.Weil1948Inputs K := by
  constructor
  intro m hm _ χ hnp
  obtain ⟨ψ, hψ, eqp⟩ := hayes_dirichlet_polynomial χ hnp
  obtain ⟨a, ha, _⟩ := ray_reciprocal_traces hm ψ hψ
  exact ⟨_, a, hayes_degree_lt hm ψ hψ, eqp.trans ha, H.factor_bound hm ψ hψ a ha⟩

variable [CharP K 2]

/-- Direct transfer through the existing exceptional-root estimate,
with the exceptional set empty. There is no unknown exceptional sign. -/
theorem HayesSqrtRoots.prime_bound_basic (H : HayesSqrtRoots K) (hm : M.Monic)
    (χ : Ray M k →* ℂ) (hnp : ∃ g, χ g ≠ 1) {j : ℕ} (hj : 0 < j) :
    (j : ℝ) * ‖∑ P ∈ monicIrredFinsetK K j, valueOnMonics (rayWeight M k χ) P‖ ≤
      ((M.natDegree : ℝ) + k - 1 + j) * (Real.sqrt (qK K))^j := by
  obtain ⟨a, ha, ht⟩ := ray_reciprocal_traces hm χ hnp
  have hb := ray_prime_exceptional_error hm χ a ∅ ht
    (fun i _ => H.factor_bound hm χ hnp a ha i) hj
  simp only [sum_empty, add_zero, sdiff_empty, card_univ, Fintype.card_fin,
    norm_mul, Complex.norm_natCast] at hb
  apply hb.trans
  rw [add_mul]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [le_sub_iff_add_le]
  exact_mod_cast hayes_degree_lt hm χ hnp

private theorem sum_proper_powers (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (j : ℕ) : (∑ d ∈ j.properDivisors, (qK K : ℝ)^d) ≤
      2 * (Real.sqrt (qK K))^j := by
  have hq : (2 : ℝ) ≤ qK K := qK_cast_ge_two
  have geom (m : ℕ) : (∑ d ∈ range (m+1), (qK K : ℝ)^d) ≤ 2 * (qK K : ℝ)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, pow_succ]
      linarith only [ih, mul_le_mul_of_nonneg_left hq (show 0 ≤ (qK K : ℝ)^m by positivity)]
  have sub : j.properDivisors ⊆ range (j/2+1) := by
    intro d hd
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hd
    obtain ⟨l,rfl⟩ := dv
    have hl : 2 ≤ l := by
      by_contra! h
      interval_cases l <;> simp_all
    have := Nat.mul_le_mul_left d hl
    rw [mem_range]
    omega
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    ((geom (j/2)).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hq0 : (0 : ℝ) ≤ qK K := by positivity
  calc
    _ = (Real.sqrt (qK K))^(2*(j/2)) := by rw [pow_mul, Real.sq_sqrt hq0]
    _ ≤ _ := pow_le_pow_right₀ (Real.one_le_sqrt.mpr (by linarith)) (by omega)

/-- Summing the *geometric* cost over proper divisors replaces the
coarse factor j in the prime power error by the universal constant 2. -/
theorem hayes_proper_power_bound (hm : M.Monic) (χ : Ray M k →* ℂ)
    {j : ℕ} (hj : 0 < j) :
    ‖(rayWeight M k χ).trace j -
       (j : ℂ) * ∑ P ∈ monicIrredFinsetK K j, valueOnMonics (rayWeight M k χ) P‖ ≤
      2 * (Real.sqrt (qK K))^j := by
  let v := rayWeight M k χ
  let row (d : ℕ) := ∑ P ∈ monicIrredFinsetK K d,
    (d : ℂ) * (valueOnMonics v P)^(j/d)
  have er : v.trace j - j * ∑ P ∈ monicIrredFinsetK K j, valueOnMonics v P =
      ∑ d ∈ j.properDivisors, row d := by
    change (∑ d ∈ j.divisors, row d) - _ = _
    rw [← Nat.insert_self_properDivisors hj.ne', sum_insert Nat.self_notMem_properDivisors]
    simp only [Nat.div_self hj, pow_one, ← mul_sum, row]
    ring
  rw [er]
  apply (norm_sum_le ..).trans
  refine le_trans (sum_le_sum ?_) (sum_proper_powers K j)
  intro d hd
  have dp := Nat.pos_of_mem_properDivisors hd
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _P ∈ monicIrredFinsetK K d, (d : ℝ) := by
      apply sum_le_sum
      intro P hP
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      apply mul_le_of_le_one_right (by positivity)
      apply pow_le_one₀ (norm_nonneg _)
      have hp := (mem_monicIrredFinsetK.mp hP).1
      rw [valueOnMonics, dite_eq_left hp]
      exact norm_rayValue_le hm k χ P hp
    _ = d * (Iq K d : ℝ) := by simp only [sum_const, nsmul_eq_mul, Iq]; ring
    _ ≤ _ := by exact_mod_cast Iq_upper_bound (K := K) dp

/-- Sharp polynomial factor from the trace length plus the geometric tail. -/
theorem HayesSqrtRoots.prime_bound (H : HayesSqrtRoots K) (hm : M.Monic)
    (χ : Ray M k →* ℂ) (hnp : ∃ g, χ g ≠ 1) {j : ℕ} (hj : 0 < j) :
    (j : ℝ) * ‖∑ P ∈ monicIrredFinsetK K j, valueOnMonics (rayWeight M k χ) P‖ ≤
      ((M.natDegree : ℝ) + k + 1) * (Real.sqrt (qK K))^j := by
  let s := (j : ℂ) * ∑ P ∈ monicIrredFinsetK K j, valueOnMonics (rayWeight M k χ) P
  let t := (rayWeight M k χ).trace j
  rw [← Complex.norm_natCast (n := j), ← norm_mul]
  calc
    ‖s‖ = ‖t - (t - s)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖t‖ + ‖t - s‖ := norm_sub_le ..
    _ ≤ _ := by
      apply (add_le_add (H.trace_bound hm χ hnp hj)
        (hayes_proper_power_bound hm χ hj)).trans
      exact le_of_eq (by ring)

/-- Excluding all prime divisors of any nonzero polynomial costs
at most deg D / j; the displayed bound clears the denominator.
The polynomial D need not be monic or squarefree. -/
theorem hayes_deleted_prime_bound (hm : M.Monic) (χ : Ray M k →* ℂ)
    {D : K[X]} (hD : D ≠ 0) {j : ℕ} (hj : 0 < j) :
    (j : ℝ) * ‖∑ P ∈ (monicIrredFinsetK K j).filter (fun P => P ∣ D),
      valueOnMonics (rayWeight M k χ) P‖ ≤ D.natDegree := by
  let S := (monicIrredFinsetK K j).filter (fun P => P ∣ D)
  have hc : j * S.card ≤ D.natDegree := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hj).mp (Part33a.card_irred_dvd_le hD hj)
  calc
    _ ≤ (j : ℝ) * ∑ _P ∈ S, (1 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (norm_sum_le ..).trans
      apply sum_le_sum
      intro P hP
      have hp := (mem_monicIrredFinsetK.mp (mem_filter.mp hP).1).1
      rw [valueOnMonics, dite_eq_left hp]
      exact norm_rayValue_le hm k χ P hp
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hc

/-- Nonprincipal degree-j prime layer, with extra primes removed before
taking moments, in its exact (additive) deletion budget. -/
theorem HayesSqrtRoots.sifted_prime_bound (H : HayesSqrtRoots K) (hm : M.Monic)
    (χ : Ray M k →* ℂ) (hnp : ∃ g, χ g ≠ 1) {D : K[X]} (hD : D ≠ 0)
    {j : ℕ} (hj : 0 < j) :
    ‖∑ P ∈ (monicIrredFinsetK K j).filter (fun P => ¬ P ∣ D),
      valueOnMonics (rayWeight M k χ) P‖ ≤
      (((M.natDegree : ℝ) + k + 1) * (Real.sqrt (qK K))^j + D.natDegree) / j := by
  let f := valueOnMonics (rayWeight M k χ)
  let S := monicIrredFinsetK K j
  have split : (∑ P ∈ S.filter (fun P => ¬ P ∣ D), f P) =
      (∑ P ∈ S, f P) - (∑ P ∈ S.filter (fun P => P ∣ D), f P) := by
    rw [← sum_filter_add_sum_filter_not S (fun P => P ∣ D) f, add_sub_cancel_left]
  rw [le_div_iff₀ (by positivity : 0 < (j : ℝ)), mul_comm, split]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le ..) (Nat.cast_nonneg j)).trans
  rw [mul_add]
  exact add_le_add (H.prime_bound hm χ hnp hj) (hayes_deleted_prime_bound hm χ hD hj)

omit [Fintype K] [CharP K 2] in
/-- The same characters as in the finite-group Plancherel estimate,
coerced to the complex-valued homomorphisms of the Part 53 Euler identity. -/
def asHayesRay (χ : RayChar (Ray M k)) : Ray M k →* ℂ :=
  (Units.coeHom ℂ).comp χ

omit [Fintype K] [CharP K 2] in
theorem asHayesRay_nonprincipal {χ : RayChar (Ray M k)} (hne : χ ≠ 1) :
    ∃ g, asHayesRay χ g ≠ 1 := by
  by_contra! h
  apply hne
  apply MonoidHom.ext
  intro g
  apply Units.ext
  exact h g

/-- Witness product with an actual common exclusion polynomial D. -/
def hayesWitness {J : ℕ} (ρ : Fin J → ℕ) (D : K[X]) (χ : RayChar (Ray M k)) : ℂ :=
  ∏ i, ∑ P ∈ (monicIrredFinsetK K (ρ i)).filter (fun P => ¬ P ∣ D),
    valueOnMonics (rayWeight M k (asHayesRay χ)) P

/-- If the total degree budget is at most C times each witness degree
then the norm is at most C^J times the square root of the product length.
No restriction on the conductors is hidden in a constant. -/
theorem HayesSqrtRoots.witness_bound (H : HayesSqrtRoots K) (hm : M.Monic)
    {D : K[X]} (hD : D ≠ 0) {J : ℕ} (ρ : Fin J → ℕ) (hρ : ∀ i, 0 < ρ i)
    {C : ℝ} (hbudget : ∀ i, (M.natDegree : ℝ) + k + 1 + D.natDegree ≤ C * ρ i)
    (χ : RayChar (Ray M k)) (hne : χ ≠ 1) :
    ‖hayesWitness ρ D χ‖ ≤ C^J * (Real.sqrt (qK K))^(∑ i, ρ i) := by
  rw [hayesWitness, norm_prod]
  calc
    _ ≤ ∏ i, C * (Real.sqrt (qK K))^(ρ i) := by
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      apply (H.sifted_prime_bound hm (asHayesRay χ) (asHayesRay_nonprincipal hne)
        hD (hρ i)).trans
      have hj := hρ i
      rw [div_le_iff₀ (by positivity : 0 < (ρ i : ℝ))]
      have hq : (1 : ℝ) ≤ Real.sqrt (qK K) :=
        Real.one_le_sqrt.mpr (by linarith [qK_cast_ge_two (K := K)])
      have h1 := one_le_pow₀ hq (n := ρ i)
      have h2 := mul_le_mul_of_nonneg_right (hbudget i) (zero_le_one.trans h1)
      linarith only [h2, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) D.natDegree)]
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum]

/-- The nonprincipal witness estimate plugged directly into the joint
bucket second moment. B is the residual vector, L a true fibre bound. -/
theorem HayesSqrtRoots.witness_bessel (H : HayesSqrtRoots K) (hm : M.Monic)
    [Fintype (Ray M k)] {D : K[X]} (hD : D ≠ 0) {J : ℕ} (ρ : Fin J → ℕ)
    (hρ : ∀ i, 0 < ρ i)
    {C : ℝ} (hbudget : ∀ i, (M.natDegree : ℝ) + k + 1 + D.natDegree ≤ C * ρ i)
    {X : Type*} (s : Finset X) (label : X → Ray M k)
    (I : Finset (RayChar (Ray M k))) (hnp : ∀ χ ∈ I, χ ≠ 1)
    (B : RayChar (Ray M k) → ℂ) (L : ℕ)
    (hsize : ∀ y, (s.filter fun x => label x = y).card ≤ L) :
    (∑ x ∈ s, ‖∑ χ ∈ I, (hayesWitness ρ D χ * B χ) * charVal χ (label x)‖^2) ≤
      (L : ℝ) * ((Fintype.card (Ray M k) : ℝ) *
        ((C^J)^2 * (qK K : ℝ)^(∑ i, ρ i) * ∑ χ ∈ I, ‖B χ‖^2)) := by
  have hb := ray_bucket_bessel s label I (hayesWitness ρ D) B L
    (C^J * (Real.sqrt (qK K))^(∑ i, ρ i)) (by
      intro y
      convert hsize y using 1
      congr 2)
    (fun χ h => H.witness_bound hm hD ρ hρ hbudget χ (hnp χ h))
  rw [mul_pow, pow_right_comm (Real.sqrt (qK K)), Real.sq_sqrt (by positivity)] at hb
  exact hb

end
end SuperPolyChar2.Part63

#print axioms SuperPolyChar2.Part63.hayes_degree_lt
#print axioms SuperPolyChar2.Part63.HayesSqrtRoots.factor_bound
#print axioms SuperPolyChar2.Part63.HayesSqrtRoots.trace_bound
#print axioms SuperPolyChar2.Part63.hayes_dirichlet_polynomial
#print axioms SuperPolyChar2.Part63.HayesSqrtRoots.toWeil1948Inputs
#print axioms SuperPolyChar2.Part63.HayesSqrtRoots.prime_bound_basic
#print axioms SuperPolyChar2.Part63.hayes_proper_power_bound
#print axioms SuperPolyChar2.Part63.HayesSqrtRoots.prime_bound
#print axioms SuperPolyChar2.Part63.hayes_deleted_prime_bound
#print axioms SuperPolyChar2.Part63.HayesSqrtRoots.sifted_prime_bound
#print axioms SuperPolyChar2.Part63.asHayesRay_nonprincipal
#print axioms SuperPolyChar2.Part63.HayesSqrtRoots.witness_bound
#print axioms SuperPolyChar2.Part63.HayesSqrtRoots.witness_bessel
