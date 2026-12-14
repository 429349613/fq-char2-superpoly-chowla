import SuperPolyChar2.Part63RayBucketVariance
import SuperPolyChar2.Part63HayesPrimeInput
import SuperPolyChar2.Part63PrincipalRayCount
import SuperPolyChar2.Part63S85FrozenModulus
import SuperPolyChar2.Part63WitnessDegrees
import SuperPolyChar2.Part36b2a1GeneralOffDiagSteps

/-!
# Compact long axis: arithmetic witness counts in the joint ray estimate

Each witness is excluded at the **whole** product s Q Δ, not merely at
the reduced modulus R.  The determinant is not made monic.  Only the
finite ray modulus is normalized, and the corresponding scalar acts
on the whole short box.  The character formula below is an identity
for divisibility of the affine conductor, not a Fourier hypothesis.
-/

namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1
open Part36b1b Part53RayPrime Part53RayEuler Part53RayPolynomial Part53RaySeries
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

section Characters

variable {G : Type*} [CommGroup G] [Fintype G]

@[instance_reducible] def axisDualFintype (G : Type*) [CommGroup G] [Fintype G] :
    Fintype (RayChar G) := by
  letI : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  exact Fintype.ofEquiv G
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ).some.toEquiv.symm

/-- Orthogonality in the dual variable of the full joint group. -/
theorem compact_axis_orthogonal [Fintype (RayChar G)] (x y : G) :
    (∑ χ : RayChar G, charVal χ x * star (charVal χ y)) =
      if x = y then (Nat.card G : ℂ) else 0 := by
  let : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let e := (CommGroup.monoidHomMonoidHomEquiv G ℂ).symm
  have he : e (x*y⁻¹) = 1 ↔ x = y := by rw [map_eq_one_iff e e.injective, mul_inv_eq_one]
  have hc : Fintype.card (RayChar G) = Nat.card G :=
    (Nat.card_eq_fintype_card.symm).trans
      (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ)
  calc
    _ = ∑ χ : RayChar G, charVal (e (x*y⁻¹)) χ := by
      apply sum_congr rfl
      intro χ _
      rw [conj_charVal_eq]
      change (χ x : ℂ) * ((χ y)⁻¹ : ℂˣ).val = (χ (x*y⁻¹) : ℂ)
      rw [map_mul, map_inv, Units.val_mul]
    _ = _ := by rw [sum_charVal, he, hc]

end Characters

variable {K : Type*} [Field K] [Fintype K] {J t w m δ : ℕ}
  {D B R g : K[X]} {c : K}

/-- Ordered, separately prescribed prime layers with the same exclusions. -/
def axisTuples (ρ : Fin J → ℕ) (D : K[X]) : Finset (Fin J → K[X]) :=
  Fintype.piFinset (fun i => (monicIrredFinsetK K (ρ i)).filter fun P => ¬ P ∣ D)

/-- The arithmetic weight is defined on the original conductor. -/
def axisDivisorCount (ρ : Fin J → ℕ) (D F : K[X]) : ℂ :=
  ∑ p ∈ axisTuples ρ D, if (∏ i, p i) ∣ F then 1 else 0

theorem axisTuple_stats {ρ : Fin J → ℕ} {p : Fin J → K[X]} (hp : p ∈ axisTuples ρ D) :
    (∀ i, (p i).Monic ∧ Irreducible (p i) ∧ (p i).natDegree = ρ i ∧ ¬ p i ∣ D) ∧
    (∏ i, p i).Monic ∧ (∏ i, p i).natDegree = ∑ i, ρ i ∧ IsCoprime (∏ i, p i) D := by
  have hs (i : Fin J) := mem_filter.mp ((Fintype.mem_piFinset.mp hp) i)
  have h (i : Fin J) : (p i).Monic ∧ Irreducible (p i) ∧ (p i).natDegree = ρ i := by
    obtain ⟨hm,hd,hi⟩ := mem_monicIrredFinsetK.mp (hs i).1
    exact ⟨hm,hi,hd⟩
  have hmon : ∀ i ∈ univ, (p i).Monic := fun i _ => (h i).1
  refine ⟨fun i => ⟨(h i).1,(h i).2.1,(h i).2.2,(hs i).2⟩,
    monic_prod_of_monic univ p hmon, ?_, IsCoprime.prod_left fun i _ =>
      (h i).2.1.coprime_iff_not_dvd.mpr (hs i).2⟩
  rw [natDegree_prod_of_monic univ p hmon]
  exact sum_congr rfl fun i _ => (h i).2.2

/-- For distinct degrees this is precisely the original weight defined by
individual prime divisibility, not an extra squarefree requirement on F. -/
theorem axisDivisorCount_eq_card {ρ : Fin J → ℕ} (hρ : Function.Injective ρ) (D F : K[X]) :
    axisDivisorCount ρ D F =
      (((axisTuples ρ D).filter (fun p => ∀ i, p i ∣ F)).card : ℂ) := by
  rw [axisDivisorCount, sum_boole]
  congr 2
  ext p
  rw [mem_filter, mem_filter]
  refine and_congr_right fun hp => ⟨fun hd i => (dvd_prod_of_mem p (mem_univ i)).trans hd, ?_⟩
  have h := (axisTuple_stats hp).1
  refine fun hd => Fintype.prod_dvd_of_coprime ?_ hd
  intro i j hij
  apply (h i).2.1.coprime_iff_not_dvd.mpr
  intro dv
  have he := eq_of_monic_of_associated (h i).1 (h j).1
    ((h i).2.1.associated_of_dvd (h j).2.1 dv)
  exact hij (hρ ((h i).2.2.1.symm.trans ((congrArg natDegree he).trans (h j).2.2.1)))

omit [Fintype K] in
private theorem axis_value_prod {ι : Type*} (S : Finset ι) (f : ι → K[X])
    (hf : ∀ i ∈ S, (f i).Monic) (v : MonicWeight K) :
    valueOnMonics v (∏ i ∈ S, f i) = ∏ i ∈ S, valueOnMonics v (f i) := by
  induction S using Finset.induction_on with
  | empty => simpa [valueOnMonics] using v.one
  | @insert i S hi ih =>
    have hi' := hf i (mem_insert_self i S)
    have hS : ∀ j ∈ S, (f j).Monic := fun j hj => hf j (mem_insert_of_mem hj)
    have hT := monic_prod_of_monic S f hS
    rw [prod_insert hi, prod_insert hi, ← ih hS]
    simpa only [valueOnMonics, dite_eq_left hi', dite_eq_left hT,
      dite_eq_left (hi'.mul hT)] using v.mul hi' hT

/-- The coefficient in Hayes' bound is the exact transform of the retained tuples. -/
theorem hayesWitness_eq_axisTuples (ρ : Fin J → ℕ) (D : K[X])
    (χ : RayChar (ResidualRay R δ)) :
    hayesWitness ρ D χ = ∑ p ∈ axisTuples ρ D,
      valueOnMonics (rayWeight R δ (asHayesRay χ)) (∏ i, p i) := by
  unfold hayesWitness axisTuples
  rw [prod_univ_sum]
  apply sum_congr rfl
  intro p hp
  exact (axis_value_prod univ p (fun i _ => ((axisTuple_stats hp).1 i).1) _).symm

omit [Fintype K] in
private theorem axis_ray_detect [Fintype (ResidualRay R δ)] [Fintype (RayChar (ResidualRay R δ))]
    {L : ℕ} (P : MonicDegK K L) (y : ResidualRay R δ) :
    (∑ χ : RayChar (ResidualRay R δ),
      valueOnMonics (rayWeight R δ (asHayesRay χ)) P.val * star (charVal χ y)) =
      if axisRayData R δ P = (y.1.val,y.2) then (Nat.card (ResidualRay R δ) : ℂ) else 0 := by
  by_cases hu : IsUnit (AdjoinRoot.mk R P.val)
  · let x : ResidualRay R δ := (hu.unit,Part53HayesUnits.reverseUnit δ P.property.1)
    have hx : axisRayData R δ P = (y.1.val,y.2) ↔ x = y := by
      constructor
      · intro e
        exact Prod.ext (Units.ext (Prod.mk.inj e).1) (Prod.mk.inj e).2
      · rintro rfl; rfl
    refine Eq.trans (b := ∑ χ : RayChar (ResidualRay R δ), charVal χ x * star (charVal χ y)) ?_ ?_
    swap
    · by_cases h : x = y <;> simpa only [hx, h, ↓reduceIte] using compact_axis_orthogonal x y
    apply sum_congr rfl
    intro χ _
    simp only [valueOnMonics, dite_eq_left P.property.1, rayWeight, rayValue,
      point, dite_eq_left hu, Option.elim_some]
    rfl
  · have hx : axisRayData R δ P ≠ (y.1.val,y.2) := by
      intro e
      have hf : AdjoinRoot.mk R P.val = y.1.val := (Prod.mk.inj e).1
      exact hu (hf.symm ▸ y.1.isUnit)
    rw [ite_eq_right hx]
    apply sum_eq_zero
    intro χ _
    simp only [valueOnMonics, dite_eq_left P.property.1, rayWeight, rayValue,
      point, dite_eq_right hu, Option.elim_none, zero_mul]

omit [Fintype K] in
def axisResidualProduct (hB : B.Monic) (hdB : B.natDegree = t)
    (V : ResidualMonic R w) : MonicDegK K (t+w) :=
  ⟨B * V.val.val, hB.mul V.val.property.1,
   by rw [hB.natDegree_mul V.val.property.1, hdB, V.val.property.2]⟩

omit [Fintype K] in
private theorem axis_residual_transform (hB : B.Monic) (hdB : B.natDegree = t)
    (V : ResidualMonic R w) (χ : RayChar (ResidualRay R δ)) :
    valueOnMonics (rayWeight R δ (asHayesRay χ)) (axisResidualProduct hB hdB V).val =
      valueOnMonics (rayWeight R δ (asHayesRay χ)) B * charVal χ (residualPoint δ V) := by
  let v := rayWeight R δ (asHayesRay χ)
  have hv : v.value V.val.val V.val.property.1 = charVal χ (residualPoint δ V) := by
    simp only [v, rayWeight, rayValue, point, dite_eq_left V.property, Option.elim_some]
    rfl
  rw [← hv]
  change valueOnMonics v (B * V.val.val) = valueOnMonics v B * _
  unfold valueOnMonics
  rw [dite_eq_left (hB.mul V.val.property.1), dite_eq_left hB]
  exact v.mul hB V.val.property.1

omit [Fintype K] in
/-- A kernel translation stays in the same degree and the same unit ray. -/
private theorem axis_lift_stats (hR : R.Monic) (hlen : t+w = R.natDegree + m + δ)
    (P : MonicDegK K (t+w)) (hu : IsUnit (AdjoinRoot.mk R P.val))
    (z : degreeLT K m) :
    (P.val + R*z.val).Monic ∧ (P.val + R*z.val).natDegree = t+w ∧
    IsUnit (AdjoinRoot.mk R (P.val + R*z.val)) := by
  have hlt : (R*z.val).degree < P.val.degree := by
    by_cases hz : z.val = 0
    · rw [hz, mul_zero, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (by simpa [degree_eq_bot] using P.property.1.ne_zero)
    rw [degree_eq_natDegree (mul_ne_zero hR.ne_zero hz), degree_eq_natDegree P.property.1.ne_zero,
      P.property.2, natDegree_mul hR.ne_zero hz]
    have hz' := natDegree_lt_of_mem_degreeLTK z.property hz
    exact_mod_cast (show R.natDegree + z.val.natDegree < t+w by omega)
  exact ⟨P.property.1.add_of_left hlt, (natDegree_add_eq_left_of_degree_lt hlt).trans
    P.property.2, by rwa [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]⟩

/-- Count the original affine divisibility event for one retained product B.
The bijection changes the box coordinate by the leading scalar; the finite
modulus may be constant, non-squarefree, or meet the removed gcd. -/
theorem compact_axis_divisor_count (hR : R.Monic) (hg : g.Monic)
    (hmod : g*R = D*C c) (hlen : t+w = R.natDegree + m + δ)
    (P : MonicDegK K (t+w)) (y : ResidualRay R δ)
    (hy : axisRayData R δ P = (y.1.val,y.2))
    (hB : B.Monic) (hdB : B.natDegree = t) (hcop : IsCoprime B D) :
    (∑ z : degreeLT K m, if B ∣ g * P.val + D * z.val then (1:ℂ) else 0) =
      ∑ V : ResidualMonic R w, if axisRayData R δ (axisResidualProduct hB hdB V) =
        (y.1.val,y.2) then (1:ℂ) else 0 := by
  have hz : D * C c ≠ 0 := by rw [← hmod]; exact (hg.mul hR).ne_zero
  have hD := (mul_ne_zero_iff.mp hz).1
  have hc : c ≠ 0 := fun e => hz (by rw [e,map_zero,mul_zero])
  have hcop' : IsCoprime B g := by
    have hu : IsUnit (C c) := (isUnit_iff_ne_zero.mpr hc).map C
    exact hcop.of_isCoprime_of_dvd_right (hu.dvd_mul_right.mp ⟨R,hmod.symm⟩)
  let lhs := fun z : degreeLT K m => g * P.val + D * z.val
  let rhs := fun V : ResidualMonic R w => g * (B * V.val.val)
  have hcast (z : degreeLT K m) :
      lhs z = g * (P.val + R * (c⁻¹ • z.val)) := by
    unfold lhs
    rw [mul_add, ← mul_assoc, hmod, mul_assoc, Polynomial.smul_eq_C_mul, ← mul_assoc (C c),
      ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  have hr (V : ResidualMonic R w) :
      axisRayData R δ (axisResidualProduct hB hdB V) = (y.1.val,y.2) ↔
      ∃ z : degreeLT K m, lhs z = rhs V := by
    rw [← hy, axisRayData_eq_iff hR.ne_zero hlen]
    change (∃ z : degreeLT K m, B * V.val.val - P.val = R * z.val) ↔ _
    constructor
    · rintro ⟨z,he⟩
      refine ⟨c • z, ?_⟩
      change g * P.val + D * (c • z.val) = g * (B * V.val.val)
      rw [Polynomial.smul_eq_C_mul, ← mul_assoc D, ← hmod, mul_assoc g R,
        ← mul_add, ← he, add_sub_cancel]
    · rintro ⟨z,he⟩
      rw [hcast] at he
      have heq := mul_left_cancel₀ hg.ne_zero he
      refine ⟨c⁻¹ • z, ?_⟩
      exact sub_eq_iff_eq_add'.mpr heq.symm
  have hu : IsUnit (AdjoinRoot.mk R P.val) := by
    have hf : AdjoinRoot.mk R P.val = y.1.val := (Prod.mk.inj hy).1
    rw [hf]
    exact y.1.isUnit
  have hl (z : degreeLT K m) (hd : B ∣ lhs z) :
      ∃ V : ResidualMonic R w, lhs z = rhs V := by
    rw [hcast] at hd
    obtain ⟨V,hV⟩ := hcop'.dvd_of_dvd_mul_left hd
    obtain ⟨hF,hdF,huF⟩ := axis_lift_stats hR hlen P hu (c⁻¹ • z)
    change (P.val + R * (c⁻¹ • z.val)).Monic at hF
    change (P.val + R * (c⁻¹ • z.val)).natDegree = t + w at hdF
    change IsUnit (AdjoinRoot.mk R (P.val + R * (c⁻¹ • z.val))) at huF
    rw [hV] at hF hdF huF
    have hv := Monic.of_mul_monic_left hB hF
    rw [hB.natDegree_mul hv, hdB] at hdF
    rw [map_mul, IsUnit.mul_iff] at huF
    refine ⟨⟨⟨V,hv,Nat.add_left_cancel hdF⟩,huF.2⟩, ?_⟩
    rw [hcast,hV]
  let T := (univ : Finset (degreeLT K m)).filter (fun z => B ∣ lhs z)
  have hchoose (z) (hz : z ∈ T) := hl z (mem_filter.mp hz).2
  choose f hf using hchoose
  rw [sum_boole, sum_boole]
  apply congrArg (Nat.cast : ℕ → ℂ)
  refine card_bij f ?_ ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, (hr _).mpr ⟨z,hf z hz⟩⟩
  · intro z hz z' hz' he
    have h := (hf z hz).trans ((congrArg rhs he).trans (hf z' hz').symm)
    exact Subtype.ext (mul_left_cancel₀ hD (add_left_cancel h))
  · intro V hV
    obtain ⟨z,hz⟩ := (hr V).mp (mem_filter.mp hV).2
    have hzt : z ∈ T := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [hz]
      exact dvd_mul_of_dvd_right (dvd_mul_right B _) _
    exact ⟨z,hzt,Subtype.ext (Subtype.ext (mul_left_cancel₀ hB.ne_zero
      (mul_left_cancel₀ hg.ne_zero ((hf z hzt).symm.trans hz))))⟩

/-- Exact Fourier formula on the actual affine conductor, prior to
normalization. The residual term is over monics coprime to R, not to D. -/
theorem compact_axis_fourier [Fintype (ResidualRay R δ)] [Fintype (RayChar (ResidualRay R δ))]
    (hR : R.Monic) (hg : g.Monic) (hmod : g*R = D*C c)
    (hlen : t+w = R.natDegree + m + δ) (P : MonicDegK K (t+w)) (y : ResidualRay R δ)
    (hy : axisRayData R δ P = (y.1.val,y.2)) (ρ : Fin J → ℕ) (ht : (∑ i, ρ i) = t) :
    (∑ z : degreeLT K m, axisDivisorCount ρ D (g * P.val + D * z.val)) *
        (Nat.card (ResidualRay R δ) : ℂ) =
      ∑ χ : RayChar (ResidualRay R δ),
        (hayesWitness ρ D χ * residualSum w χ) * star (charVal χ y) := by
  simp only [axisDivisorCount, hayesWitness_eq_axisTuples, sum_mul]
  rw [sum_comm, sum_comm (s := univ) (t := axisTuples ρ D)
    (f := fun χ p => valueOnMonics (rayWeight R δ (asHayesRay χ)) (∏ i, p i) *
      residualSum w χ * star (charVal χ y))]
  apply sum_congr rfl
  intro p hp
  obtain ⟨_,hB,hd,hcop⟩ := axisTuple_stats hp
  have hdB := hd.trans ht
  rw [← sum_mul, compact_axis_divisor_count hR hg hmod hlen P y hy hB hdB hcop,
    sum_mul]
  simp only [residualSum, mul_sum, sum_mul]
  rw [sum_comm (s := (univ : Finset (RayChar (ResidualRay R δ))))]
  apply sum_congr rfl
  intro V _
  simp_rw [← axis_residual_transform hB hdB]
  rw [axis_ray_detect, ite_mul, one_mul, zero_mul]

/-- The principal coefficient counts all retained witness tuples. In
particular primes whose only contribution to D went into g stay deleted. -/
theorem compact_axis_principal_witness (ρ : Fin J → ℕ) (hdiv : R ∣ D) (δ : ℕ) :
    hayesWitness ρ D (1 : RayChar (ResidualRay R δ)) = ((axisTuples ρ D).card : ℂ) := by
  rw [hayesWitness_eq_axisTuples]
  calc
    _ = ∑ _p ∈ axisTuples ρ D, (1 : ℂ) := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨_,hB,_,hc⟩ := axisTuple_stats hp
      have hu := (Part46l4.unit_mk_iff _ _).mpr (hc.of_isCoprime_of_dvd_right hdiv)
      simp only [valueOnMonics, dite_eq_left hB, rayWeight, rayValue, point,
        dite_eq_left hu, Option.elim_some]
      rfl
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]

/-- The reference density uses the original layers, including before the Δ cut. -/
def compactWitnessDensity (ρ : Fin J → ℕ) (D : K[X]) : ℝ :=
  ((axisTuples ρ D).card : ℝ) / (qK K : ℝ)^(∑ i, ρ i)

theorem compactWitnessDensity_eq (ρ : Fin J → ℕ) (D : K[X]) :
    compactWitnessDensity ρ D = ∏ i,
      ((((monicIrredFinsetK K (ρ i)).filter fun P => ¬ P ∣ D).card : ℝ) /
        (qK K : ℝ)^(ρ i)) := by
  rw [compactWitnessDensity, axisTuples, Fintype.card_piFinset, Nat.cast_prod,
    prod_div_distrib, prod_pow_eq_pow_sum]

/-- Exact arithmetic principal term, including the finite-unit density
of the remaining monic polynomial. -/
def compactAxisPrincipal (ρ : Fin J → ℕ) (D R : K[X]) (δ m w : ℕ) : ℂ :=
  ((axisTuples ρ D).card : ℂ) * (Fintype.card (ResidualMonic R w) : ℂ) /
    ((qK K : ℂ)^m * Nat.card (ResidualRay R δ))

theorem compact_axis_principal_error (hR : R.Monic)
    (hlen : t+w = R.natDegree + m + δ) (ρ : Fin J → ℕ) (ht : (∑ i, ρ i) = t) (D : K[X]) :
    ‖compactAxisPrincipal ρ D R δ m w - (compactWitnessDensity ρ D : ℂ)‖ ≤
      ((axisTuples ρ D).card : ℝ) * (monicDivisorsK R).card /
        ((qK K : ℝ)^m * Nat.card (ResidualRay R δ)) := by
  let := residualRayFintype hR δ
  have h := principal_ray_normalized hR w δ m t ((axisTuples ρ D).card : ℂ) (by omega)
  rw [principal_ray_value, Complex.norm_natCast] at h
  simpa only [compactAxisPrincipal, compactWitnessDensity, ht, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_pow, Nat.card_eq_fintype_card] using h

/-- Subtract the actual principal coefficient, not its asymptotic
replacement. No error hypothesis on the affine count is made here. -/
theorem compact_axis_nonprincipal [Fintype (ResidualRay R δ)] [Fintype (RayChar (ResidualRay R δ))]
    (hR : R.Monic) (hg : g.Monic) (hmod : g*R = D*C c)
    (hlen : t+w = R.natDegree + m + δ) (P : MonicDegK K (t+w)) (y : ResidualRay R δ)
    (hy : axisRayData R δ P = (y.1.val,y.2)) (ρ : Fin J → ℕ) (ht : (∑ i, ρ i) = t) :
    (∑ z : degreeLT K m, axisDivisorCount ρ D (g * P.val + D * z.val)) /
      (qK K : ℂ)^m - compactAxisPrincipal ρ D R δ m w =
      (∑ χ ∈ (univ : Finset (RayChar (ResidualRay R δ))).erase 1,
        (hayesWitness ρ D χ * residualSum w χ) * star (charVal χ y)) /
        ((qK K : ℂ)^m * Nat.card (ResidualRay R δ)) := by
  have h := compact_axis_fourier hR hg hmod hlen P y hy ρ ht
  have hc : c ≠ 0 := fun he => (hg.mul hR).ne_zero (by rw [hmod,he,map_zero,mul_zero])
  have hu : IsUnit (C c) := (isUnit_iff_ne_zero.mpr hc).map C
  have hd : R ∣ D := hu.dvd_mul_right.mp (hmod ▸ dvd_mul_left R g)
  have hsize : (Nat.card (ResidualRay R δ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  rw [sum_erase_eq_sub (mem_univ _), ← h, compact_axis_principal_witness ρ hd,
    principal_ray_value, sub_div, mul_div_mul_right _ _ hsize]
  simp [charVal, compactAxisPrincipal]

variable [CharP K 2]
variable {s Q h Δ : K[X]} {r k l d b n z : ℕ} {Γ : Type*}

/-- The actual moving-axis mask (S68 P2).  This is not a restriction on
the input box: the coprimality gate on A remains in the outer weight. -/
def compactAxisWeight (ρ : Fin J → ℕ) (r : ℕ) (s Q h e X₀ : K[X]) : ℂ :=
  (∑ π ∈ longAxisWitnessSet (monicIrredFinsetK K r) (s^2 * Q)
      (s^2 * Q * X₀ + e) h, axisDivisorCount ρ (s^2 * Q)
        (longConductor π s Q e (Part32a.axisD π X₀))) /
    ((Iq K r : ℂ) * (compactWitnessDensity ρ (s^2 * Q) : ℂ))

/-- On the original sample the axis mask is exactly π ∤ DFh; the original
full axis count, not a restricted number of axes, stays in the denominator. -/
theorem compactAxisWeight_eq (ρ : Fin J → ℕ) (r : ℕ) (s Q h e X₀ : K[X]) :
    compactAxisWeight ρ r s Q h e X₀ =
      (∑ π ∈ monicIrredFinsetK K r, if π ∣ (s^2 * Q) * (s^2 * Q * X₀ + e) * h then 0
        else axisDivisorCount ρ (s^2 * Q)
          (Part32a.axisD (π * Q) (s^2 * Q * X₀ + e))) /
        ((Iq K r : ℂ) * (compactWitnessDensity ρ (s^2 * Q) : ℂ)) := by
  unfold compactAxisWeight longAxisWitnessSet lowDiagonalWitnessSet
  rw [sum_filter, sum_filter]
  congr 1
  apply sum_congr rfl
  intro π hπ
  have hp := (mem_monicIrredFinsetK.mp hπ).2.2.prime
  rw [longConductor_eq_axisD]
  by_cases h₁ : π ∣ s^2 * Q * (s^2 * Q * X₀ + e) <;> by_cases h₂ : π ∣ h <;>
    simp only [hp.dvd_mul (a := s^2 * Q * (s^2 * Q * X₀ + e)), h₁, h₂,
      not_true_eq_false, not_false_eq_true, or_true, true_or, false_or, ↓reduceIte]

/-- Only geometric data for retained rows, after discarding the bad
axes and before reintroducing the exceptional π ∣ F terms.  Neither a
Fourier formula nor bounds on characters, multiplicities, or variance
are fields. The same row is used for every M at a given ordered axis. -/
structure CompactAxisGeometry (s Q h Δ g : K[X]) (r k m l t : ℕ) (Γ : Type*)
    (S : Finset (RayLabel Δ r Γ)) where
  R : K[X]
  c : K
  δ : ℕ
  w : ℕ
  hR : R.Monic
  hg : g.Monic
  hδ : Δ.natDegree + δ = r-1
  hmod : g * R = s * Q * Δ * C c
  hlen : t+w = R.natDegree + m + δ
  row : RayAxis Δ r → (Γ × degreeLT K m ≃ MonicDegK K k)
  hrow : ∀ b i z, (row b (i,z)).val = (row b (i,0)).val + Δ * z.val
  a : K[X] → K[X]
  e : K[X] → K[X]
  hm : ∀ i ∈ S, IsMonicOfDegree i.2.1 l
  hc : ∀ i ∈ S, IsCoprime i.1.val.1 i.2.1
  hπ : ∀ i ∈ S, ¬ i.1.val.1 ∣ s^2 * Q * h
  hM : ∀ i ∈ S, IsCoprime (s^2 * Q * i.2.1) h
  hlift : ∀ i ∈ S, i.2.1 * e i.2.1 = s^2 * Q * a i.2.1 + h
  quotient : ∀ i ∈ S, ∃ P : ResidualMonic R (t+w),
    longConductor i.1.val.1 s Q (e i.2.1) (row i.1 (i.2.2,0)).val = g * P.val.val

namespace CompactAxisGeometry
variable {S : Finset (RayLabel Δ r Γ)}

/-- This is a spatial error: an actual sum of divisor counts on the
complete row less the principal count, with no dual sum in its definition. -/
def error (B : CompactAxisGeometry s Q h Δ g r k m l t Γ S)
    (ρ : Fin J → ℕ) (i : RayLabel Δ r Γ) : ℂ :=
  (∑ z : degreeLT K m, axisDivisorCount ρ (s * Q * Δ)
    (longConductor i.1.val.1 s Q (B.e i.2.1) (B.row i.1 (i.2.2,z)).val)) /
      (qK K : ℂ)^m - compactAxisPrincipal ρ (s * Q * Δ) B.R B.δ m B.w

/-- Uniform factor bound from the integer budgets. In particular one can
use 4J rather than postulate a constant for arbitrary ray conductors. -/
theorem hayes_budget (B : CompactAxisGeometry s Q h Δ g r k m l t Γ S)
    (hr : 0 < r) (hd : d+r ≤ t) (hD : Q.natDegree + 2*s.natDegree = d)
    {v : ℕ} (hv : t < 2*(J*v)) :
    (B.R.natDegree : ℝ) + B.δ + 1 + (s*Q*Δ).natDegree ≤ (4*(J:ℝ))*v := by
  have hn : s * Q * Δ * C B.c ≠ 0 := by rw [← B.hmod]; exact (B.hg.mul B.hR).ne_zero
  obtain ⟨hn',hc⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hsQ,hΔ⟩ := mul_ne_zero_iff.mp hn'
  obtain ⟨hs,hQ⟩ := mul_ne_zero_iff.mp hsQ
  have he := congrArg natDegree B.hmod
  rw [natDegree_mul B.hg.ne_zero B.hR.ne_zero, natDegree_mul hn' hc, natDegree_C] at he
  have hf : (s * Q * Δ).natDegree = s.natDegree + Q.natDegree + Δ.natDegree := by
    rw [natDegree_mul hsQ hΔ, natDegree_mul hs hQ]
  have hδ := B.hδ
  have hnum : B.R.natDegree + B.δ + 1 + (s*Q*Δ).natDegree ≤ 4*(J*v) := by omega
  rw [mul_assoc (4:ℝ) (J:ℝ) (v:ℝ)]
  exact_mod_cast hnum

/-- Build the joint Bessel input from the physical row and the original
Hayes hypothesis. The ray label and the Fourier expansion are both derived. -/
def toAxisRayBucket (B : CompactAxisGeometry s Q h Δ g r k m l t Γ S)
    (H : HayesSqrtRoots K) (ρ : Fin J → ℕ) (ht : (∑ i, ρ i) = t)
    (hρ : ∀ i, 0 < ρ i ∧ t < 2*(J*ρ i))
    (hr : 0 < r) (hd : d+r ≤ t) (hD : Q.natDegree + 2*s.natDegree = d) :
    AxisRayBucket s Q h Δ g r k m l t Γ S (B.error ρ) (((4*(J:ℝ))^J)^2) := by
  letI := residualRayFintype B.hR B.δ
  letI := axisDualFintype (ResidualRay B.R B.δ)
  let y (i : RayLabel Δ r Γ) : ResidualRay B.R B.δ :=
    if hi : i ∈ S then residualPoint B.δ (B.quotient i hi).choose else 1
  have hl (i) (hi : i ∈ S) :
      ∃ P : MonicDegK K (t+B.w),
        longConductor i.1.val.1 s Q (B.e i.2.1) (B.row i.1 (i.2.2,0)).val = g * P.val ∧
        axisRayData B.R B.δ P = ((y i).1.val,(y i).2) := by
    refine ⟨(B.quotient i hi).choose.val, (B.quotient i hi).choose_spec, ?_⟩
    unfold y
    rw [dite_eq_left hi]
    rfl
  refine {
    R := B.R, c := B.c, δ := B.δ, w := B.w, hR := B.hR, hg := B.hg, hδ := B.hδ,
    hmod := B.hmod, hlen := B.hlen, row := B.row, hrow := B.hrow,
    a := B.a, e := B.e, label := y, hm := B.hm, hc := B.hc, hπ := ?_,
    hlift := B.hlift, hlabel := hl, I := univ.erase 1, hn := fun _ hχ => (mem_erase.mp hχ).1,
    A := hayesWitness ρ (s * Q * Δ), U := (4*(J:ℝ))^J * (Real.sqrt (qK K))^t,
    hA := ?_, hU := ?_, hE := ?_ }
  · intro i hi
    have hπ := i.1.property.2.1.coprime_iff_not_dvd.mpr (B.hπ i hi)
    exact hπ.of_mul_right_left.of_mul_right_right.symm
  · intro χ hχ
    have hn : s * Q * Δ * C B.c ≠ 0 := by rw [← B.hmod]; exact (B.hg.mul B.hR).ne_zero
    have hbound := H.witness_bound B.hR (mul_ne_zero_iff.mp hn).1 ρ
      (fun i => (hρ i).1) (fun i => B.hayes_budget hr hd hD (hρ i).2) χ
      (mem_erase.mp hχ).1
    rwa [ht] at hbound
  · rw [mul_pow, pow_right_comm (Real.sqrt (qK K)), Real.sq_sqrt (by positivity)]
  · intro i hi
    obtain ⟨P,hP,hy⟩ := hl i hi
    have hz (z : degreeLT K m) :
        longConductor i.1.val.1 s Q (B.e i.2.1) (B.row i.1 (i.2.2,z)).val =
        g * P.val + s * Q * Δ * z.val := by
      rw [B.hrow, ← hP]
      unfold longConductor
      ring
    unfold error
    simp_rw [hz]
    exact compact_axis_nonprincipal B.hR B.hg B.hmod B.hlen P (y i) hy ρ ht

end CompactAxisGeometry

section Joint

variable (S : ∀ Δ : degreeLT K r, Finset (RayLabel Δ.val r Γ))
    (f : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → K[X])
    (data : ∀ Δ, ∀ a ∈ (S Δ).image (f Δ),
       CompactAxisGeometry s Q h Δ.val a r k m l t Γ ((S Δ).filter fun i => f Δ i = a))

/-- Spatial errors on the retained sets.  The artificial outside value 0
is never counted. The determinants range over the full vector space. -/
def compactAxisJointError (ρ : Fin J → ℕ) (Δ : degreeLT K r) (i : RayLabel Δ.val r Γ) : ℂ :=
  if hi : i ∈ S Δ then
    (data Δ (f Δ i) (mem_image_of_mem _ hi)).error ρ i else 0

theorem compactAxisJointError_on (ρ : Fin J → ℕ) (Δ : degreeLT K r)
    (a : K[X]) (ha : a ∈ (S Δ).image (f Δ))
    (i : RayLabel Δ.val r Γ) (hi : i ∈ (S Δ).filter fun i => f Δ i = a) :
    compactAxisJointError S f data ρ Δ i = (data Δ a ha).error ρ i := by
  obtain ⟨his,rfl⟩ := mem_filter.mp hi
  unfold compactAxisJointError
  rw [dite_eq_left his]

/-- Joint nonprincipal estimate for the true arithmetic rows of §2.4.
The density in the denominator is the original p(s²Q), not the pruned
p(sQΔ) used when estimating a single principal term.  The only analytic
hypothesis here is the explicitly stated Hayes reciprocal-root input. -/
theorem compact_axis_joint_saving
    (H : HayesSqrtRoots K) (ρ : Fin J → ℕ) (ht : (∑ i, ρ i) = t)
    (hρ : ∀ i, 0 < ρ i ∧ t < 2*(J*ρ i))
    (hr : 0 < r) (hd : d+r ≤ t)
    (hs : s*Q ≠ 0) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d)
    (hI : 0 < Iq K r) (hp : 0 < compactWitnessDensity ρ (s^2 * Q))
    (hm : 2*m + d + l + r = n+1)
    (hsmall : 2*b ≤ z) (hmLower : z ≤ m) (hgap : 3*d + z ≤ l+n+r+1) :
    (∑ Δ, ∑ i ∈ S Δ, ‖compactAxisJointError S f data ρ Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^(r-1) * (qK K : ℝ)^l *
          (compactWitnessDensity ρ (s^2 * Q))^2) ≤
      (((qK K : ℝ)^r / Iq K r)^2 * ((b+r : ℕ) : ℝ) * ((4*(J:ℝ))^J)^2 /
        (compactWitnessDensity ρ (s^2 * Q))^2) / (qK K : ℝ)^(z/2) := by
  refine joint_ray_bucket_variance_saving (k := k) (t := t) S f
    (compactAxisJointError S f data ρ) ?_ hs hsq hh hb hD (sq_nonneg _) hI hp n z hm
    hsmall hmLower hgap
  intro Δ a ha
  let B := (data Δ a ha).toAxisRayBucket H ρ ht hρ hr hd (by rwa [hb])
  exact { B with hE := fun i hi =>
    (compactAxisJointError_on S f data ρ Δ a ha i hi).trans (B.hE i hi) }

end Joint

/-- Uniform lower bound in each prime layer, subtracting the actual
degree-j factors of the excluded polynomial rather than assuming a
positive number of survivors. -/
theorem compact_axis_layer_lower (hD : D ≠ 0) {j : ℕ} (hj : 0 < j)
    (hsize : 4 * D.natDegree ≤ qK K ^ j) :
    qK K ^ j ≤ 4 * (j * ((monicIrredFinsetK K j).filter fun P => ¬ P ∣ D).card) := by
  let A := monicIrredFinsetK K j
  have hlow := Iq_lower_bound (K := K) hj
  have hbad := witnessDivisorDegreeBudget A D j hD (by
    intro P hP
    obtain ⟨hm,hd,hi⟩ := mem_monicIrredFinsetK.mp hP
    exact ⟨hm,hi,hd⟩)
  have hsplit : (A.filter (fun P => P ∣ D)).card + (A.filter (fun P => ¬ P ∣ D)).card =
      Iq K j := card_filter_add_card_filter_not _
  rw [← hsplit, Nat.mul_add] at hlow
  rw [Nat.mul_comm _ j] at hbad
  change qK K ^ j ≤ 4 * (j * (A.filter fun P => ¬ P ∣ D).card)
  omega

/-- The normalization loss is polynomial: for n ≥ 4 one pays at most
n^(2J) for one inverse density. -/
theorem compact_axis_density_lower (hD : D ≠ 0) (hn : 4 ≤ n)
    (ρ : Fin J → ℕ) (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ n ∧ 4 * D.natDegree ≤ qK K ^ ρ i) :
    1 ≤ compactWitnessDensity ρ D * (n:ℝ)^(2*J) := by
  have hn' : 4*n ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hn
  have hl (i : Fin J) : qK K ^ (ρ i) ≤
      ((monicIrredFinsetK K (ρ i)).filter (fun P => ¬ P ∣ D)).card * n^2 := by
    refine (compact_axis_layer_lower hD (hρ i).1 (hρ i).2.2).trans ?_
    rw [← Nat.mul_assoc, Nat.mul_comm _ (n^2)]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (hρ i).2.1).trans hn')
  have hcard : qK K ^ (∑ i, ρ i) ≤ (axisTuples ρ D).card * n^(2*J) := by
    have hh := Finset.prod_le_prod (s := univ) (fun i _ => hl i)
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum] at hh
    rwa [axisTuples, Fintype.card_piFinset, pow_mul]
  rw [compactWitnessDensity, div_mul_eq_mul_div, le_div_iff₀ (by
    exact pow_pos (qK_cast_pos (K := K)) _), one_mul]
  exact_mod_cast hcard

/-- Inverse powers from an exact finite log budget. This elementary step
keeps the original axis and density losses; it has no asymptotic input. -/
theorem compact_axis_inverse_budget {p : ℝ} {u A : ℕ}
    (hn : 4 ≤ n) (hr : 0 < r) (hbr : b+r ≤ n) (hJ : 4*J ≤ n)
    (hp : 1 ≤ p * (n:ℝ)^(2*J)) (hu : n ≤ qK K ^ u)
    (hz : u*(6*J+5+A) ≤ z/2) :
    (((qK K : ℝ)^r / Iq K r)^2 * ((b+r : ℕ) : ℝ) * ((4*(J:ℝ))^J)^2 /
      p^2) / (qK K : ℝ)^(z/2) ≤ 1 / (n:ℝ)^A := by
  have hq := qK_cast_pos (K := K)
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hc : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hi := Iq_lower_bound (K := K) hr
  have hi' : 0 < (Iq K r : ℝ) := by
    have hq' : 0 < qK K ^ r := pow_pos Fintype.card_pos _
    exact_mod_cast Nat.pos_of_ne_zero (fun he : Iq K r = 0 => by
      rw [he, Nat.mul_zero, Nat.mul_zero] at hi; omega)
  have hratio : (qK K : ℝ)^r / Iq K r ≤ (n:ℝ)^2 := by
    rw [div_le_iff₀ hi']
    have hle : 2*r ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    rw [← Nat.mul_assoc] at hi
    exact_mod_cast hi.trans (Nat.mul_le_mul_right _ hle)
  have hp' : 1 / p ≤ (n:ℝ)^(2*J) := (div_le_iff₀ hc).mpr (by rwa [mul_comm _ p])
  have hb' : ((b+r : ℕ) : ℝ) ≤ (n:ℝ) := by exact_mod_cast hbr
  have hJ' : 4*(J:ℝ) ≤ (n:ℝ) := by exact_mod_cast hJ
  have he : (n:ℝ)^(6*J+5+A) ≤ (qK K : ℝ)^(z/2) := by
    have hq1 : 1 ≤ (qK K : ℝ) := by linarith [qK_cast_ge_two (K := K)]
    refine (pow_le_pow_left₀ hnp.le (by exact_mod_cast hu : (n:ℝ) ≤ (qK K : ℝ)^u) _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ hq1 hz
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine le_trans ?_ he
  rw [div_eq_mul_one_div _ (p^2), ← one_pow 2, ← div_pow]
  calc
    _ ≤ ((n:ℝ)^2)^2 * n * ((n:ℝ)^J)^2 * ((n:ℝ)^(2*J))^2 * (n:ℝ)^A := by
      gcongr
    _ = _ := by
      rw [← pow_mul, ← pow_mul, ← pow_mul,
        show 6*J+5+A = 2*2+1+J*2+2*J*2+A by omega]
      simp only [pow_add, pow_one]

/-- The prescribed strictly increasing witness degrees and all finite
normalizers yield arbitrary inverse powers on the retained nonprincipal
rows.  For the S94 compact route take A = 10 (before Cauchy), or increase
it to absorb further polynomial moments. No asymptotic choice of n is
hidden: the two inequalities in u are exactly the logarithmic budget. -/
theorem compact_axis_joint_inverse {u A : ℕ}
    (S : ∀ Δ : degreeLT K r, Finset (RayLabel Δ.val r Γ))
    (f : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → K[X])
    (data : ∀ Δ, ∀ a ∈ (S Δ).image (f Δ),
       CompactAxisGeometry s Q h Δ.val a r k m l t Γ ((S Δ).filter fun i => f Δ i = a))
    (H : HayesSqrtRoots K)
    (hJ : 0 < J) (hn : 4*J ≤ n)
    (ht : J*J + J ≤ t) (hmJ : 9*t ≤ 2*(J*m)) (hrJ : 3*t ≤ J*r)
    (hr : 0 < r) (hd : d+r ≤ t)
    (hs : s*Q ≠ 0) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d)
    (hm : 2*m + d + l + r = n+1)
    (hsmall : 2*b ≤ z) (hmLower : z ≤ m) (hgap : 3*d + z ≤ l+n+r+1)
    (hu : n ≤ qK K ^ u) (htu : 2*(J*(u+1)) ≤ t) (hz : u*(6*J+5+A) ≤ z/2) :
    (∑ Δ, ∑ i ∈ S Δ, ‖compactAxisJointError S f data (witnessDegree J t) Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^(r-1) * (qK K : ℝ)^l *
          (compactWitnessDensity (witnessDegree J t) (s^2 * Q))^2) ≤ 1 / (n:ℝ)^A := by
  obtain ⟨_,_,hsum,hdeg⟩ := longAxis_witnessDegrees_of_budget hJ ht hmJ hrJ
  have hρ (i : Fin J) := (hdeg i).2.1
  have hq : 2 ≤ qK K := by exact_mod_cast (qK_cast_ge_two (K := K))
  have hsize (i : Fin J) : 4 * (s^2*Q).natDegree ≤ qK K ^ witnessDegree J t i := by
    have hmin : u+2 ≤ witnessDegree J t i := by
      have hlt := htu.trans_lt (hρ i)
      exact Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left hlt))
    have h4 : 4 ≤ qK K ^ 2 := (show 4 = (2:ℕ)^2 by decide).le.trans
      (Nat.pow_le_pow_left hq _)
    have hD' : (s^2*Q).natDegree ≤ n := by
      rw [natDegree_mul (pow_ne_zero _ (mul_ne_zero_iff.mp hs).1) (mul_ne_zero_iff.mp hs).2,
        natDegree_pow, hb]
      omega
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < qK K) hmin)
    rw [pow_add, Nat.mul_comm (qK K ^ u)]
    exact Nat.mul_le_mul h4 (hD'.trans hu)
  have hne := mul_ne_zero (pow_ne_zero 2 (mul_ne_zero_iff.mp hs).1) (mul_ne_zero_iff.mp hs).2
  have hp := compact_axis_density_lower (n := n) hne (by omega) (witnessDegree J t)
    (fun i => ⟨(hdeg i).1, by have := (hdeg i).2.2.2.1; omega, hsize i⟩)
  have hpos := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hI : 0 < Iq K r := Nat.pos_of_ne_zero (fun he => by
    have hh' := Iq_lower_bound (K := K) hr
    rw [he, Nat.mul_zero, Nat.mul_zero] at hh'
    exact (pow_pos (by omega : 0 < qK K) r).not_ge hh')
  have hbr : b+r ≤ n := by
    have hmp : 0 < m := by
      by_contra! hm'
      rw [show m = 0 by omega, Nat.mul_zero] at hmJ
      omega
    omega
  exact (compact_axis_joint_saving S f data H (witnessDegree J t) hsum
    (fun i => ⟨(hdeg i).1,hρ i⟩) hr hd hs hsq hh hb hD hI hpos hm hsmall hmLower hgap).trans
    (compact_axis_inverse_budget (by omega) hr hbr hn hp hu hz)

open Char2Chowla.Part29b

/-- A moving intercept is allowed up to (but not including) the degree
of the unperturbed product. No zero or small-degree restriction is put
on the intercept itself. -/
theorem compact_axis_conductor_degree {π e : K[X]}
    (hs : s.Monic) (hQ : Q.Monic) (hπ : IsMonicOfDegree π r)
    (U : MonicDegK K k) {a : ℕ} (hk : r+a = 2*k+1)
    (he : e.degree < ((2*s.natDegree + Q.natDegree + a : ℕ) : WithBot ℕ)) :
    IsMonicOfDegree (longConductor π s Q e U.val) (s.natDegree + Q.natDegree + k) := by
  let F := s * Q * U.val
  have hF : F.Monic := (hs.mul hQ).mul U.property.1
  have hd : F.natDegree = s.natDegree + Q.natDegree + k := by
    unfold F
    rw [(hs.mul hQ).natDegree_mul U.property.1, hs.natDegree_mul hQ, U.property.2]
  let V := Part32a.axisD (π * Q) e
  have hlt : V.degree < F.degree := by
    by_cases hV : V = 0
    · rw [hV, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (by simpa [degree_eq_bot] using hF.ne_zero)
    have he' : e ≠ 0 := by
      intro he₀
      exact hV (by simp [V,Part32a.axisD,he₀])
    have hπQ := hπ.monic.mul hQ
    have hder := degree_derivative_lt (mul_ne_zero hπQ.ne_zero he')
    rw [derivative_eq_split1K_sq] at hder
    change (V^2).degree < (π * Q * e).degree at hder
    rw [degree_eq_natDegree (pow_ne_zero _ hV),
      degree_eq_natDegree (mul_ne_zero hπQ.ne_zero he'), natDegree_pow,
      natDegree_mul hπQ.ne_zero he', hπ.monic.natDegree_mul hQ, hπ.natDegree_eq,
      Nat.cast_lt] at hder
    rw [degree_eq_natDegree he', Nat.cast_lt] at he
    rw [degree_eq_natDegree hV, degree_eq_natDegree hF.ne_zero, hd, Nat.cast_lt]
    omega
  exact ⟨(natDegree_add_eq_left_of_degree_lt hlt).trans hd, hF.add_of_left hlt⟩

omit [Fintype K] [CharP K 2] in
private theorem compact_axis_gcd_split {F H : K[X]} (hF : F.Monic) (hH : H.Monic)
    (hx : monicGcdK F H = g) :
    g.Monic ∧ (H /ₘ g).Monic ∧ g * (H /ₘ g) = H ∧
      (F /ₘ g).Monic ∧ F = g * (F /ₘ g) ∧ IsUnit (AdjoinRoot.mk (H /ₘ g) (F /ₘ g)) := by
  subst g
  obtain ⟨hg,hA,hB,hC,hcop⟩ := Part36b2a.coprime_quotient_by_monicGcdK (b := H) hF
  exact ⟨hg, Monic.of_mul_monic_left hg (hC ▸ hH), hC.symm, hA, hB,
    (Part46l4.unit_mk_iff _ _).mpr hcop⟩

/-- Construct every geometric field of a retained nonempty gcd bucket
from the matched rows, the unperturbed degree relation and ordinary gcds.
There is no input asserting a ray lift exists or that any two labels are
independent.  Δ may have arbitrary nonzero leading coefficient. -/
theorem compact_axis_geometry_of_rows
    (S : Finset (RayLabel Δ r Γ)) (hne : S.Nonempty)
    (row : RayAxis Δ r → (Γ × degreeLT K m ≃ MonicDegK K k))
    (hrow : ∀ b i z, (row b (i,z)).val = (row b (i,0)).val + Δ * z.val)
    (a e : K[X] → K[X]) (hs : s.Monic) (hQ : Q.Monic)
    (hΔ : Δ ≠ 0) (hdeg : Δ.natDegree < r)
    {u : ℕ} (hk : r+u = 2*k+1) (hrm : r+2*m = u+1)
    (ht : t+g.natDegree ≤ s.natDegree + Q.natDegree + k)
    (hm : ∀ i ∈ S, IsMonicOfDegree i.2.1 l)
    (hc : ∀ i ∈ S, IsCoprime i.1.val.1 i.2.1)
    (hπ : ∀ i ∈ S, ¬ i.1.val.1 ∣ s^2 * Q * h)
    (hM : ∀ i ∈ S, IsCoprime (s^2 * Q * i.2.1) h)
    (hlift : ∀ i ∈ S, i.2.1 * e i.2.1 = s^2 * Q * a i.2.1 + h)
    (he : ∀ i ∈ S, (e i.2.1).degree <
      ((2*s.natDegree + Q.natDegree + u : ℕ) : WithBot ℕ))
    (hgcd : ∀ i ∈ S, monicGcdK
      (longConductor i.1.val.1 s Q (e i.2.1) (row i.1 (i.2.2,0)).val)
      (s * Q * Δ * C (s * Q * Δ).leadingCoeff⁻¹) = g) :
    ∃ G : CompactAxisGeometry s Q h Δ g r k m l t Γ S,
      G.row = row ∧ G.e = e ∧ G.R = (s * Q * Δ * C (s * Q * Δ).leadingCoeff⁻¹) /ₘ g ∧
      G.δ = r-1-Δ.natDegree ∧ G.w = s.natDegree + Q.natDegree + k - g.natDegree - t := by
  let D := s * Q * Δ
  let H := D * C D.leadingCoeff⁻¹
  let R := H /ₘ g
  let F (i : RayLabel Δ r Γ) :=
    longConductor i.1.val.1 s Q (e i.2.1) (row i.1 (i.2.2,0)).val
  have hn : D ≠ 0 := mul_ne_zero (hs.mul hQ).ne_zero hΔ
  have hH : H.Monic := monic_mul_leadingCoeff_inv hn
  have hHdeg : H.natDegree = s.natDegree + Q.natDegree + Δ.natDegree := by
    have hC : C D.leadingCoeff⁻¹ ≠ 0 := (mul_ne_zero_iff.mp hH.ne_zero).2
    unfold H
    rw [natDegree_mul hn hC, natDegree_C, Nat.add_zero]
    unfold D
    rw [natDegree_mul (hs.mul hQ).ne_zero hΔ, hs.natDegree_mul hQ]
  have hf (i : RayLabel Δ r Γ) (hi : i ∈ S) :
      IsMonicOfDegree (F i) (s.natDegree + Q.natDegree + k) :=
    compact_axis_conductor_degree hs hQ i.1.property.1 (row i.1 (i.2.2,0)) hk (he i hi)
  obtain ⟨i₀,hi₀⟩ := hne
  obtain ⟨hg,hR,hmod,_⟩ := compact_axis_gcd_split (hf i₀ hi₀).monic hH (hgcd i₀ hi₀)
  have hr : g.natDegree + R.natDegree = H.natDegree :=
    (hg.natDegree_mul hR).symm.trans (congrArg natDegree hmod)
  let δ := r-1-Δ.natDegree
  let w := s.natDegree + Q.natDegree + k - g.natDegree - t
  refine ⟨{
    R := R, c := D.leadingCoeff⁻¹, δ := δ, w := w,
    hR := hR, hg := hg, hδ := by unfold δ; omega, hmod := hmod,
    hlen := by unfold w δ; omega, row := row, hrow := hrow, a := a, e := e,
    hm := hm, hc := hc, hπ := hπ, hM := hM, hlift := hlift, quotient := ?_ },rfl,rfl,rfl,rfl,rfl⟩
  intro i hi
  obtain ⟨_,_,_,hY,heq,hu⟩ := compact_axis_gcd_split (hf i hi).monic hH (hgcd i hi)
  have hdegY : (F i /ₘ g).natDegree = t+w := by
    have hsum : g.natDegree + (F i /ₘ g).natDegree = s.natDegree + Q.natDegree + k :=
      (hg.natDegree_mul hY).symm.trans ((congrArg natDegree heq.symm).trans (hf i hi).natDegree_eq)
    unfold w
    omega
  exact ⟨⟨⟨F i /ₘ g,hY,hdegY⟩,hu⟩, heq⟩

section Lift

omit [Fintype K] [CharP K 2] in
theorem compact_axis_lift_exists {M : K[X]} (hM : M.Monic) (hc : IsCoprime D M) (h : K[X]) :
    ∃ p : K[X] × K[X], p.1.degree < M.degree ∧ M*p.2 = D*p.1 + h := by
  obtain ⟨u,v,hu⟩ := hc
  have hq := modByMonic_add_div (-u*h) M
  refine ⟨((-u*h) %ₘ M, v*h-D*((-u*h) /ₘ M)),degree_modByMonic_lt _ hM,?_⟩
  dsimp only
  linear_combination h*hu - D*hq

/-- Choose one lift per M, independently of the ordered pair and the row.
Off the permitted support the value is immaterial. -/
def compactAxisLift (D h M : K[X]) : K[X] × K[X] :=
  if h' : M.Monic ∧ IsCoprime D M then
    (compact_axis_lift_exists h'.1 h'.2 h).choose else (0,0)

omit [Fintype K] [CharP K 2] in
theorem compact_axis_lift_stats {M : K[X]} {u : ℕ} (hD : D.Monic)
    (hM : IsMonicOfDegree M l) (hc : IsCoprime D M)
    (hh : h.degree < ((D.natDegree+l+u : ℕ) : WithBot ℕ)) :
    (compactAxisLift D h M).1.degree < M.degree ∧
    M * (compactAxisLift D h M).2 = D * (compactAxisLift D h M).1 + h ∧
    (compactAxisLift D h M).2.degree < ((D.natDegree+u : ℕ) : WithBot ℕ) := by
  have hlt := compact_axis_lift_exists hM.monic hc h
  let p := compactAxisLift D h M
  have hp : p.1.degree < M.degree ∧ M*p.2 = D*p.1 + h := by
    unfold p compactAxisLift
    rw [dite_eq_left (show M.Monic ∧ IsCoprime D M from ⟨hM.monic,hc⟩)]
    exact hlt.choose_spec
  obtain ⟨ha,he⟩ := hp
  refine ⟨ha,he,?_⟩
  change p.2.degree < _
  by_cases h₂ : p.2 = 0
  · simp [h₂]
  have h₁ : (D*p.1).degree < ((D.natDegree+l+u : ℕ) : WithBot ℕ) := by
    by_cases hi : p.1 = 0
    · simp [hi]
    rw [degree_eq_natDegree hi, degree_eq_natDegree hM.monic.ne_zero,
      hM.natDegree_eq, Nat.cast_lt] at ha
    rw [degree_eq_natDegree (mul_ne_zero hD.ne_zero hi), natDegree_mul hD.ne_zero hi,
      Nat.cast_lt]
    omega
  have h₂' : (M*p.2).degree < ((D.natDegree+l+u : ℕ) : WithBot ℕ) := by
    rw [he]
    exact (degree_add_le _ _).trans_lt (max_lt h₁ hh)
  rw [degree_eq_natDegree (mul_ne_zero hM.monic.ne_zero h₂),
    natDegree_mul hM.monic.ne_zero h₂, hM.natDegree_eq, Nat.cast_lt] at h₂'
  rw [degree_eq_natDegree h₂, Nat.cast_lt]
  omega

omit [Fintype K] [CharP K 2] in
/-- The exact affine change and its unchanged outer unit gate. In particular
the mask is not folded into a congruence restriction on the short box. -/
theorem compact_axis_lift_gate {M : K[X]} (hM : M.Monic) (hc : IsCoprime D M)
    (h X₀ : K[X]) :
    let A := (compactAxisLift D h M).1 + M*X₀
    D*A+h = M*(D*X₀+(compactAxisLift D h M).2) ∧
    (IsCoprime (D*A) h ↔ IsCoprime D h ∧ IsCoprime A h) := by
  have he : M*(compactAxisLift D h M).2 = D*(compactAxisLift D h M).1+h := by
    unfold compactAxisLift
    rw [dite_eq_left (show M.Monic ∧ IsCoprime D M from ⟨hM,hc⟩)]
    exact (compact_axis_lift_exists hM hc h).choose_spec.2
  intro A
  refine ⟨?_,fun h' => ⟨h'.of_mul_left_left,h'.of_mul_left_right⟩,
    fun h' => h'.1.mul_left h'.2⟩
  unfold A
  rw [mul_add M _ (compactAxisLift D h M).2, he]
  ring

end Lift

/-- Full ordered axis space at the specified determinant. Even though
all polynomials are infinite, projection to the first prime is injective
for this *particular* Δ. -/
@[instance_reducible] def compactRayAxisFintype (Δ : K[X]) (r : ℕ) :
    Fintype (RayAxis Δ r) :=
  Fintype.ofInjective
    (fun b : RayAxis Δ r =>
      (⟨b.val.1,b.property.1.monic,b.property.1.natDegree_eq⟩ : MonicDegK K r))
    (fun _ _ he => rayAxis_fst_injective Δ r (congrArg Subtype.val he))

abbrev CompactAxisLabel (Δ : K[X]) (r : ℕ) :=
  RayLabel Δ r (degreeLT K (r-1))

abbrev CompactAxisRows (K : Type*) [Field K] [Fintype K] [CharP K 2] (r k m : ℕ) :=
    ∀ Δ : degreeLT K r, RayAxis Δ.val r →
      (degreeLT K (r-1) × degreeLT K m ≃ MonicDegK K k)

/-- The genuine row equivalences come with a common matched sample for
each nonzero Δ.  The zero determinant has no retained points. -/
theorem compact_axis_rows_exist {u : ℕ} (hr : 0 < r) (hrm : r + 2*m = u + 1)
    (hk : r + u = 2*k+1) :
    ∃ row : CompactAxisRows K r k m, ∀ Δ, Δ.val ≠ 0 →
      (∀ b i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val * z.val) ∧
      ∃ E : RayAxis Δ.val r →
          (degreeLT K (r-1) × degreeLT K m × degreeLT K m ≃ MonicDegK K u),
        ∀ b i x y, Part32a.axisD b.val.1 (E b (i,x,y)).val = (row Δ b (i,x)).val := by
  have hcard : Fintype.card (degreeLT K (r-1) × degreeLT K m) =
      Fintype.card (MonicDegK K k) := by
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, card_monicDegK,
      ← pow_add, show r-1+m=k by omega]
  have hex (Δ : degreeLT K r) (hd : Δ.val ≠ 0) := rayLabel_rows hd hr hrm hk
  let row : CompactAxisRows K r k m := fun Δ =>
    if hd : Δ.val ≠ 0 then (hex Δ hd).choose else fun _ => Fintype.equivOfCardEq hcard
  refine ⟨row, ?_⟩
  intro Δ hd
  unfold row
  rw [dite_eq_left hd]
  obtain ⟨E,hE,hrow⟩ := (hex Δ hd).choose_spec
  exact ⟨hrow,E,hE⟩

section Actual

/-- The actual gcd at the origin of one translated row. Only the modulus
is normalized. Neither the row origin nor its direction is rescaled. -/
def compactAxisGcd (s Q h : K[X]) (row : CompactAxisRows K r k m)
    (Δ : degreeLT K r) (i : CompactAxisLabel Δ.val r) : K[X] :=
  monicGcdK
    (longConductor i.1.val.1 s Q (compactAxisLift (s^2*Q) h i.2.1).2
      (row Δ i.1 (i.2.2,0)).val)
    (s*Q*Δ.val*C (s*Q*Δ.val).leadingCoeff⁻¹)

/-- Explicit support of the retained nonprincipal estimate, after dropping
the π ∣ F terms. Bad axes, the diagonal, and large gcds are not estimated by
this bound. Both axes are prime; neither can divide the moving target. -/
structure CompactRetainedConditions (s Q h : K[X]) (row : CompactAxisRows K r k m)
    (Δ : degreeLT K r) (i : CompactAxisLabel Δ.val r) : Prop where
  nonzero : Δ.val ≠ 0
  prime : Irreducible i.1.val.2
  distinct : i.1.val.1 ≠ i.1.val.2
  good₁ : ¬ i.1.val.1 ∣ s^2*Q*h
  good₂ : ¬ i.1.val.2 ∣ s^2*Q*h
  cop₁ : IsCoprime i.1.val.1 i.2.1
  cop₂ : IsCoprime i.1.val.2 i.2.1
  lift : IsCoprime (s^2*Q) i.2.1
  target : IsCoprime (s^2*Q*i.2.1) h
  small : 4 * (compactAxisGcd s Q h row Δ i).natDegree ≤ m

/-- No user-supplied set of privileged tuples: take every ordered axis,
every monic M of degree l and every label in the matched box, subject to
the stated arithmetic cuts. -/
def compactRetained (s Q h : K[X]) (l : ℕ) (row : CompactAxisRows K r k m)
    (Δ : degreeLT K r) : Finset (CompactAxisLabel Δ.val r) :=
  letI := compactRayAxisFintype Δ.val r
  ((univ : Finset (RayAxis Δ.val r)) ×ˢ
    ((univ : Finset (MonicDegK K l)).image Subtype.val ×ˢ
      (univ : Finset (degreeLT K (r-1))))).filter (CompactRetainedConditions s Q h row Δ)

theorem compactRetained_mem {row : CompactAxisRows K r k m}
    {Δ : degreeLT K r} {i : CompactAxisLabel Δ.val r} :
    i ∈ compactRetained s Q h l row Δ ↔
      IsMonicOfDegree i.2.1 l ∧ CompactRetainedConditions s Q h row Δ i := by
  unfold compactRetained
  rw [mem_filter, mem_product, mem_product]
  simp only [mem_univ, true_and, and_true]
  apply and_congr_left
  intro _
  constructor
  · intro hi
    obtain ⟨M,_,hv⟩ := mem_image.mp hi
    rw [← hv]
    exact ⟨M.property.2,M.property.1⟩
  · intro hi
    exact mem_image.mpr ⟨⟨i.2.1,hi.monic,hi.natDegree_eq⟩,mem_univ _,rfl⟩

/-- Physical row average minus its true principal character contribution.
No choice of a gcd-bucket geometry or Fourier data enters this expression. -/
def compactPhysicalError (s Q h : K[X]) (row : CompactAxisRows K r k m)
    (ρ : Fin J → ℕ) (Δ : degreeLT K r) (i : CompactAxisLabel Δ.val r) : ℂ :=
  let g := compactAxisGcd s Q h row Δ i
  let R := (s*Q*Δ.val*C (s*Q*Δ.val).leadingCoeff⁻¹) /ₘ g
  let w := s.natDegree + Q.natDegree + k - g.natDegree - ∑ j, ρ j
  (∑ z : degreeLT K m, axisDivisorCount ρ (s * Q * Δ.val)
    (longConductor i.1.val.1 s Q (compactAxisLift (s^2*Q) h i.2.1).2
      (row Δ i.1 (i.2.2,z)).val)) / (qK K : ℂ)^m -
      compactAxisPrincipal ρ (s * Q * Δ.val) R (r-1-Δ.val.natDegree) m w

/-- Every nonempty bucket of the explicit retained set has the matching
geometry required by the joint estimate. Its errors are the physical ones. -/
theorem compact_axis_retained_geometry {a : ℕ}
    (row : CompactAxisRows K r k m)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val * z.val)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : h.degree < (((s^2*Q).natDegree+l+a : ℕ) : WithBot ℕ))
    (hrm : r+2*m = a+1) (hk : r+a = 2*k+1)
    (ht : t + m/4 ≤ s.natDegree + Q.natDegree + k)
    (Δ : degreeLT K r) (g : K[X])
    (hg : g ∈ (compactRetained s Q h l row Δ).image (compactAxisGcd s Q h row Δ)) :
    let S := (compactRetained s Q h l row Δ).filter fun i => compactAxisGcd s Q h row Δ i = g
    ∃ G : CompactAxisGeometry s Q h Δ.val g r k m l t (degreeLT K (r-1)) S,
      ∀ ρ : Fin J → ℕ, (∑ j, ρ j) = t → ∀ i ∈ S,
        G.error ρ i = compactPhysicalError s Q h row ρ Δ i := by
  intro S
  obtain ⟨i₀,hi₀,he⟩ := mem_image.mp hg
  have h₀ := (compactRetained_mem.mp hi₀).2
  have hΔ := h₀.nonzero
  have hgsmall := h₀.small
  rw [he] at hgsmall
  have spec (i) (hi : i ∈ S) := compactRetained_mem.mp (mem_filter.mp hi).1
  have stats (i) (hi : i ∈ S) :=
    compact_axis_lift_stats ((hs.pow 2).mul hQ) (spec i hi).1 (spec i hi).2.lift hh
  have hex := compact_axis_geometry_of_rows (h := h) (t := t) (l := l) (g := g) S
    ⟨i₀,mem_filter.mpr ⟨hi₀,he⟩⟩ (row Δ) (hrow Δ hΔ)
    (fun M => (compactAxisLift (s^2*Q) h M).1) (fun M => (compactAxisLift (s^2*Q) h M).2)
    hs hQ hΔ (natDegree_lt_of_mem_degreeLTK Δ.property hΔ) hk hrm (by omega)
    (fun i hi => (spec i hi).1) (fun i hi => (spec i hi).2.cop₁)
    (fun i hi => (spec i hi).2.good₁) (fun i hi => (spec i hi).2.target)
    (fun i hi => (stats i hi).2.1)
    (fun i hi => by
      have H := (stats i hi).2.2
      rw [(hs.pow 2).natDegree_mul hQ, natDegree_pow] at H
      exact H)
    (fun _ hi => (mem_filter.mp hi).2)
  obtain ⟨G,hR,he',hmod,hδ,hw⟩ := hex
  refine ⟨G,?_⟩
  intro ρ hsum i hi
  unfold CompactAxisGeometry.error compactPhysicalError
  simp only [hR,he',hmod,hδ,hw,(mem_filter.mp hi).2,hsum]

set_option maxHeartbeats 1600000 in
/-- Actual compact-box joint Bessel estimate. The variable M is the
short modulus of degree l and a = n - d - l is the monic sample length.
Every admitted axis pair, M and label is counted.  No row system, ray
lift, multiplicity, moment estimate, denominator lower bound or Fourier
decomposition is an input.  The result concerns the pruned nonprincipal
part only; the principal difference and deleted terms are separate. -/
theorem compact_axis_retained_inverse {a u A : ℕ}
    (H : HayesSqrtRoots K)
    (hJ : 0 < J) (hn : 4*J ≤ n)
    (ht : J*J + J ≤ t) (hmJ : 9*t ≤ 2*(J*m)) (hrJ : 3*t ≤ J*r)
    (hr : 0 < r) (hd : d+r ≤ t)
    (hs : s.Monic) (hQ : Q.Monic) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hhdeg : h.degree < (n : WithBot ℕ)) (hb : s.natDegree = b)
    (hD : Q.natDegree + 2*b = d)
    (ha : d+l+a = n) (hrm : r+2*m = a+1) (hk : r+a = 2*k+1)
    (hfit : t + m/4 + b ≤ d+k)
    (hsmall : 2*b ≤ z) (hmLower : z ≤ m) (hgap : 3*d + z ≤ l+n+r+1)
    (hu : n ≤ qK K ^ u) (htu : 2*(J*(u+1)) ≤ t) (hz : u*(6*J+5+A) ≤ z/2) :
    ∃ row : CompactAxisRows K r k m,
      (∀ Δ : degreeLT K r, Δ.val ≠ 0 →
        (∀ b i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val * z.val) ∧
        ∃ E : RayAxis Δ.val r →
            (degreeLT K (r-1) × degreeLT K m × degreeLT K m ≃ MonicDegK K a),
          ∀ b i x y, Part32a.axisD b.val.1 (E b (i,x,y)).val = (row Δ b (i,x)).val) ∧
      (∑ Δ, ∑ i ∈ compactRetained s Q h l row Δ,
        ‖compactPhysicalError s Q h row (witnessDegree J t) Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^(r-1) * (qK K : ℝ)^l *
          (compactWitnessDensity (witnessDegree J t) (s^2 * Q))^2) ≤ 1 / (n:ℝ)^A := by
  obtain ⟨row,hrow⟩ := compact_axis_rows_exist (K := K) hr hrm hk
  refine ⟨row,hrow,?_⟩
  have hdeg : (s^2*Q).natDegree + l + a = n := by
    rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow]
    omega
  have hdeg' : h.degree < (((s^2*Q).natDegree+l+a : ℕ) : WithBot ℕ) := by
    rwa [hdeg]
  have geom := compact_axis_retained_geometry (J := J) (t := t) row
    (fun Δ hΔ => (hrow Δ hΔ).1) hs hQ hdeg' hrm hk (by omega)
  choose data hdata using geom
  have hsum := (longAxis_witnessDegrees_of_budget hJ ht hmJ hrJ).2.2.1
  refine (le_of_eq ?_).trans (compact_axis_joint_inverse
    (compactRetained s Q h l row) (compactAxisGcd s Q h row) data H hJ hn ht hmJ hrJ
    hr hd (hs.mul hQ).ne_zero hsq hh hb hD (by omega) hsmall hmLower hgap hu htu hz)
  apply congrArg (fun x : ℝ => x /
    ((Iq K r : ℝ)^2 * (qK K : ℝ)^(r-1) * (qK K : ℝ)^l *
      (compactWitnessDensity (witnessDegree J t) (s^2 * Q))^2))
  refine sum_congr rfl fun Δ _ => sum_congr rfl fun i hi => ?_
  have hg := mem_image_of_mem (compactAxisGcd s Q h row Δ) hi
  have href : i ∈ (compactRetained s Q h l row Δ).filter
      (fun j => compactAxisGcd s Q h row Δ j = compactAxisGcd s Q h row Δ i) :=
    mem_filter.mpr ⟨hi,rfl⟩
  rw [compactAxisJointError_on _ _ data _ Δ _ hg i href,
    hdata Δ _ hg _ hsum i href]


/-- Instantiate the finite witness and ray budgets from a compact margin
z and a small positive witness surplus v (zero is allowed for Bessel).
For the paper take z near εn/3, v near εn/100 and J at least 64/ε.
The choice of r,k,m is uniform in D and h. -/
theorem compact_axis_choose_lengths {u v A : ℕ}
    (hl : l ≤ d) (hroom : 4*z + 4 + 2*d ≤ n) (hJ : 0 < J)
    (hbig : 16 + J*J + J ≤ z) (hJn : 9*n ≤ J*z)
    (hlog : u*(6*J+5+A) ≤ z/2) (hv : 16*v ≤ z) :
    ∃ r k m : ℕ, let t := d+r+v
      z ≤ r ∧ z ≤ m ∧ 3*d+z ≤ l+n+r+1 ∧ d+l+(n-d-l) = n ∧
      r+2*m = n-d-l+1 ∧ r+(n-d-l) = 2*k+1 ∧ 4*J ≤ n ∧
      J*J+J ≤ t ∧ 9*t ≤ 2*(J*m) ∧ 3*t ≤ J*r ∧ 2*(J*(u+1)) ≤ t ∧
      (∀ b, 2*b ≤ z → t+m/4+b ≤ d+k) ∧
      ∀ b c, 2*b ≤ z → 4*c ≤ m → m ≤ 8*(d+k-b-c-t) := by
  obtain ⟨r₀,m₀,hr,hm,hml,hgap,hra⟩ :=
    exists_axis_with_slack n d l z (by omega) (by omega) (by omega)
  let r := r₀.toNat
  let m := m₀.toNat
  have hr' : z ≤ r := by unfold r; omega
  have hm' : z ≤ m := by unfold m; omega
  have hmr : J*z ≤ J*r := Nat.mul_le_mul_left J hr'
  have hmm : J*z ≤ J*m := Nat.mul_le_mul_left J hm'
  have hJu : 2*(J*(u+1)) ≤ z := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm J u]
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm u 6, Nat.mul_assoc] at hlog
    by_cases h : u = 0
    · rw [h, Nat.zero_mul]
      have := Nat.le_mul_of_pos_left J hJ
      omega
    · have := Nat.le_mul_of_pos_left J (by omega : 0 < u)
      omega
  refine ⟨r,r+m-1,m,?_⟩
  dsimp only
  unfold r m at *
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,?_,?_⟩
  · intro b hb
    omega
  · intro b c hb hc
    omega

open Part33a Part46l5 Part47e Char2Chowla.Part27b2A

omit [CharP K 2] in
private theorem compact_axis_prime_power_unit {P : K[X]} (hm : P.Monic)
    (hi : Irreducible P) {e : ℕ} (he : 0 < e) :
    qK K ^ (P^e).natDegree ≤ residueUnitCount (P^e) * (e+1) := by
  let N := (P^e).natDegree
  have hdeg : P.natDegree ≤ N := by
    unfold N
    rw [natDegree_pow]
    exact Nat.le_mul_of_pos_left _ he
  have hunit (x : degreeLT K N) : IsCoprime x.val (P^e) ↔ ¬P ∣ x.val := by
    rw [IsCoprime.pow_right_iff he,isCoprime_comm]
    exact hi.coprime_iff_not_dvd
  have htotal := card_filter_add_card_filter_not (s := univ) (fun x : degreeLT K N => P ∣ x.val)
  have hcount := card_degreeLTK_ap_dvd (K:=K) (N:=N) (Q:=1) (C:=0)
    hm isCoprime_one_left hdeg
  simp only [one_mul,add_zero] at hcount
  rw [hcount,card_univ,card_degreeLTK] at htotal
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  have hmin : 2 ≤ qK K ^ P.natDegree :=
    hq.trans ((pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) hi.natDegree_pos))
  have htwice : qK K^(N-P.natDegree) * 2 ≤ qK K^N := by
    refine (Nat.mul_le_mul_left _ hmin).trans ?_
    rw [← pow_add, Nat.sub_add_cancel hdeg]
  change qK K^N ≤ (univ.filter (fun x : degreeLT K N => IsCoprime x.val (P^e))).card * (e+1)
  simp_rw [hunit]
  exact le_trans (by omega) (Nat.mul_le_mul_left _ (by omega : 2 ≤ e+1))

omit [CharP K 2] in
private theorem compact_axis_unit_support (S : Finset K[X]) (e : K[X] → ℕ)
    (hs : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ 0 < e P) :
    qK K ^ (∏ P ∈ S, P ^ e P).natDegree ≤
      residueUnitCount (∏ P ∈ S, P ^ e P) * ∏ P ∈ S, (e P + 1) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty,residueUnitCount,filter_true_of_mem (fun _ _ => isCoprime_one_right),
      card_univ,card_degreeLTK,mul_one]
  | @insert P S hn ih =>
    obtain ⟨hp,hi,hpos⟩ := hs P (mem_insert_self ..)
    have ht Q (hq : Q ∈ S) := hs Q (mem_insert_of_mem hq)
    have hm := monic_prod_of_monic S (fun Q => Q ^ e Q) (fun Q hq => (ht Q hq).1.pow _)
    have hc : IsCoprime (P^e P) (∏ Q ∈ S, Q ^ e Q) := by
      apply IsCoprime.prod_right
      intro Q hq
      apply IsCoprime.pow_right
      apply IsCoprime.pow_left
      refine hi.coprime_iff_not_dvd.mpr (fun hd => hn ?_)
      rwa [monic_prime_dvd_prime_eq hp (ht Q hq).1 hi.prime (ht Q hq).2.1.prime hd]
    rw [prod_insert hn,prod_insert hn,(hp.pow _).natDegree_mul hm,pow_add,
      residue_unit_mul (hp.pow _) hm hc, mul_mul_mul_comm]
    exact Nat.mul_le_mul (compact_axis_prime_power_unit hp hi hpos) (ih ht)

omit [CharP K 2] in
/-- Even with arbitrary repeated factors the inverse unit density costs
at most the divisor count (not its square). -/
theorem compact_axis_unit_lower (hR : R.Monic) :
    qK K ^ R.natDegree ≤ Nat.card (AdjoinRoot R)ˣ * (monicDivisorsK R).card := by
  have ht := compact_axis_unit_support (irredSuppK R) (multK R) (fun _ hp =>
    ⟨monic_of_mem_irredSuppK hp,irreducible_of_mem_irredSuppK hp,
      multK_pos_of_mem_irredSuppK hp⟩)
  rw [← monic_eq_prod_irredSuppK hR,residue_unit_count_eq_card_units hR,
    ← card_monicDivisorsK_eq_prod hR] at ht
  exact ht

omit [CharP K 2] in
/-- The same unit lower bound at the exact infinity depth. -/
theorem compact_axis_ray_unit (hR : R.Monic) (hlen : t+w = R.natDegree + m + δ) :
    (qK K : ℝ)^(t+w) ≤
      ((qK K : ℝ)^m * Nat.card (ResidualRay R δ)) * (monicDivisorsK R).card := by
  let := residualRayFintype hR δ
  have hq : 0 < (qK K : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have htot : (qK K : ℝ)^R.natDegree ≤ (Nat.card (AdjoinRoot R)ˣ : ℝ) *
      (monicDivisorsK R).card := by exact_mod_cast compact_axis_unit_lower hR
  have hge : 1 ≤ ((Nat.card (AdjoinRoot R)ˣ : ℝ)/(qK K : ℝ)^R.natDegree) *
      (monicDivisorsK R).card := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
    exact htot
  rw [Nat.card_eq_fintype_card, principal_ray_card hR, ← mul_assoc, ← pow_add,
    show m+(R.natDegree+δ) = t+w by omega, mul_assoc]
  exact le_mul_of_one_le_right (by positivity) hge

omit [CharP K 2] in
/-- The exact principal discrepancy is at most p' τ(R)^2 q^(-w), where
p' is the witness density after the determinant cut. -/
theorem compact_axis_principal_tau (hR : R.Monic) (hlen : t+w = R.natDegree + m + δ)
    (ρ : Fin J → ℕ) (ht : (∑ i, ρ i) = t) (D : K[X]) :
    ‖compactAxisPrincipal ρ D R δ m w - (compactWitnessDensity ρ D : ℂ)‖ ≤
      compactWitnessDensity ρ D * ((monicDivisorsK R).card : ℝ)^2 / (qK K : ℝ)^w := by
  apply (compact_axis_principal_error hR hlen ρ ht D).trans
  have hq : 0 < (qK K : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  let := residualRayFintype hR δ
  have hpos : 0 < (Nat.card (ResidualRay R δ) : ℝ) := by
    rw [Nat.card_eq_fintype_card]; positivity
  rw [compactWitnessDensity, ht, div_mul_eq_mul_div, div_div, ← pow_add,
    div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left (compact_axis_ray_unit hR hlen) (by positivity)).trans ?_
  exact le_of_eq (by ring)

omit [CharP K 2] in
/-- The cut at the full determinant can only lower the initial density.
No coprimality of s and Q, or of Δ and Q, is needed. -/
theorem compact_axis_pruned_density (ρ : Fin J → ℕ) (s Q Δ : K[X]) :
    compactWitnessDensity ρ (s*Q*Δ) ≤ compactWitnessDensity ρ (s^2*Q) := by
  have hs : axisTuples ρ (s*Q*Δ) ⊆ axisTuples ρ (s^2*Q) := by
    intro p hp
    refine Fintype.mem_piFinset.mpr (fun i => ?_)
    obtain ⟨hmem,hnot⟩ := mem_filter.mp ((Fintype.mem_piFinset.mp hp) i)
    have hpr := (mem_monicIrredFinsetK.mp hmem).2.2.prime
    refine mem_filter.mpr ⟨hmem, fun hdiv => hnot (dvd_mul_of_dvd_left ?_ _)⟩
    rcases hpr.dvd_mul.mp hdiv with hd | hd
    · exact dvd_mul_of_dvd_left (hpr.dvd_of_dvd_pow hd) _
    · exact dvd_mul_of_dvd_right hd _
  unfold compactWitnessDensity
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hs) (by positivity)

/-- Summing over *all* determinant buckets never introduces a factor
q^r in a uniform per-label error. The full determinant is recovered from
the ordered prime pair. -/
theorem compact_retained_card (s Q h : K[X]) (l : ℕ) (row : CompactAxisRows K r k m) :
    (∑ Δ, (compactRetained s Q h l row Δ).card) ≤
      (Iq K r)^2 * qK K^(r-1) * qK K^l := by
  let P := monicIrredFinsetK K r
  let V := (univ : Finset (MonicDegK K l)).image Subtype.val
  let S := (univ : Finset (degreeLT K r)).sigma (compactRetained s Q h l row)
  let T := (P ×ˢ P) ×ˢ (V ×ˢ (univ : Finset (degreeLT K (r-1))))
  let f : (Σ Δ : degreeLT K r, CompactAxisLabel Δ.val r) →
      (K[X] × K[X]) × K[X] × degreeLT K (r-1) := fun p => (p.2.1.val,p.2.2)
  have hinj : Function.Injective f := by
    rintro ⟨Δ,i⟩ ⟨Δ',i'⟩ he
    have hx : i.1.val = i'.1.val := (Prod.mk.inj he).1
    have hd : Δ = Δ' := by
      apply Subtype.ext
      rw [← i.1.property.2.2.2, ← i'.1.property.2.2.2, hx]
    subst Δ'
    exact congrArg (Sigma.mk Δ) (Prod.ext (Subtype.ext hx) (Prod.mk.inj he).2)
  have hmap : Set.MapsTo f S T := by
    rintro ⟨Δ,i⟩ hi
    have hmem : i ∈ compactRetained s Q h l row Δ := (mem_sigma.mp hi).2
    obtain ⟨hM,hi'⟩ := compactRetained_mem.mp hmem
    obtain ⟨hπ,hπ',hτ,_⟩ := i.1.property
    exact mem_product.mpr ⟨mem_product.mpr
      ⟨mem_monicIrredFinsetK.mpr ⟨hπ.monic,hπ.natDegree_eq,hπ'⟩,
        mem_monicIrredFinsetK.mpr ⟨hτ.monic,hτ.natDegree_eq,hi'.prime⟩⟩,
      mem_product.mpr ⟨mem_image.mpr ⟨⟨i.2.1,hM.monic,hM.natDegree_eq⟩,mem_univ _,rfl⟩,
        mem_univ _⟩⟩
  have hcard : S.card = ∑ Δ, (compactRetained s Q h l row Δ).card := by
    unfold S
    rw [card_sigma]
  rw [← hcard]
  refine (card_le_card_of_injOn f hmap hinj.injOn).trans_eq ?_
  unfold T V
  rw [card_product,card_product,card_product,card_image_of_injective _ Subtype.val_injective,
    card_univ,card_univ,card_monicDegK,card_degreeLTK]
  change Iq K r * Iq K r * (qK K ^ l * qK K ^ (r-1)) = _
  ring

/-- Uniform destruction of the τ² loss. The constant depends only on
the field and the fixed number J of witness layers. -/
theorem compact_axis_tau_decay (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0 < J) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (R : K[X]) (n z w : ℕ), R.Monic → R.natDegree ≤ n →
      9*n ≤ J*z → z ≤ 8*w →
      ((monicDivisorsK R).card : ℝ)^2 / (qK K : ℝ)^w ≤ C₀^2 / (qK K : ℝ)^(z/16) := by
  have hJ' : 0 < (J:ℝ) := by exact_mod_cast hJ
  let ε : ℝ := 1/(8*J)
  have hp : 0 < ε := by unfold ε; positivity
  obtain ⟨C₀,hC,hτ⟩ := tauK_le_const_mul_rpow (K := K) hp
  refine ⟨C₀,hC,?_⟩
  intro R n z w hR hRn hJn hw
  have hq : 0 < (qK K : ℝ) := qK_cast_pos (K:=K)
  have hq1 : 1 ≤ (qK K : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hdeg : ε * (R.natDegree:ℝ) ≤ (z:ℝ) / 72 := by
    have hh : 9*(R.natDegree:ℝ) ≤ (J:ℝ)*z := by
      exact_mod_cast (Nat.mul_le_mul_left 9 hRn).trans hJn
    unfold ε
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hfl : 16*(((z/16 : ℕ)):ℝ) ≤ (z:ℝ) := by
    exact_mod_cast (show 16*(z/16) ≤ z by omega)
  have hw' : (z:ℝ) ≤ 8*w := by exact_mod_cast hw
  have hpow : ((qK K:ℝ)^(ε * (R.natDegree:ℝ)))^2 * (qK K:ℝ)^(z/16) ≤ (qK K:ℝ)^w := by
    rw [sq, ← Real.rpow_add hq, ← Real.rpow_natCast _ (z/16), ← Real.rpow_add hq,
      ← Real.rpow_natCast _ w]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith [Nat.cast_nonneg (α:=ℝ) z])
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hτ R hR) 2)
    (by positivity)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Retained spatial average centered at its pruned density, rather than
at a character sum. -/
def compactCenteredError (s Q h : K[X]) (row : CompactAxisRows K r k m)
    (ρ : Fin J → ℕ) (Δ : degreeLT K r) (i : CompactAxisLabel Δ.val r) : ℂ :=
  (∑ z : degreeLT K m, axisDivisorCount ρ (s * Q * Δ.val)
    (longConductor i.1.val.1 s Q (compactAxisLift (s^2*Q) h i.2.1).2
      (row Δ i.1 (i.2.2,z)).val)) / (qK K : ℂ)^m - compactWitnessDensity ρ (s*Q*Δ.val)

/-- Uniform per-row principal correction, in units of the original
density.  The harmless factor τ(R)^2 has been absorbed in the exponent. -/
theorem compact_axis_centering {C₀ : ℝ} {row : CompactAxisRows K r k m}
    {Δ : degreeLT K r} {i : CompactAxisLabel Δ.val r}
    (hi : i ∈ compactRetained s Q h l row Δ)
    (ρ : Fin J → ℕ) (ht : (∑ i, ρ i) = t)
    (hs : s.Monic) (hQ : Q.Monic) (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d)
    (hkr : k+1 = r+m) (hlarge : d+r ≤ n)
    (hfit : t+m/4+b ≤ d+k)
    (hw : ∀ c : ℕ, 4*c ≤ m → z ≤ 8*(d+k-b-c-t))
    (hτ : ∀ (R : K[X]) (w : ℕ), R.Monic → R.natDegree ≤ n → z ≤ 8*w →
      ((monicDivisorsK R).card : ℝ)^2 / (qK K : ℝ)^w ≤ C₀^2 / (qK K : ℝ)^(z/16)) :
    ‖compactCenteredError s Q h row ρ Δ i - compactPhysicalError s Q h row ρ Δ i‖ ≤
      compactWitnessDensity ρ (s^2*Q) * (C₀^2 / (qK K:ℝ)^(z/16)) := by
  let g := compactAxisGcd s Q h row Δ i
  let H := s*Q*Δ.val*C (s*Q*Δ.val).leadingCoeff⁻¹
  let R := H /ₘ g
  let w := s.natDegree+Q.natDegree+k-g.natDegree-t
  have hΔ := (compactRetained_mem.mp hi).2.nonzero
  have hsml : 4*g.natDegree ≤ m := (compactRetained_mem.mp hi).2.small
  have hd := natDegree_lt_of_mem_degreeLTK Δ.property hΔ
  have hH' : s*Q*Δ.val ≠ 0 := mul_ne_zero (hs.mul hQ).ne_zero hΔ
  have hH : H.Monic := monic_mul_leadingCoeff_inv hH'
  have hg : g.Monic := monicGcdK_monic _ _
  have hmul : g*R = H := by
    have hg' : g ∣ H := monicGcdK_dvd_right (Or.inr hH.ne_zero)
    obtain ⟨U,hU⟩ := hg'
    unfold R
    rw [hU, mul_divByMonic_cancel_left U hg]
  have hR := Monic.of_mul_monic_left hg (show (g*R).Monic by rwa [hmul])
  have hsum : g.natDegree+R.natDegree = s.natDegree+Q.natDegree+Δ.val.natDegree := by
    have hC : C (s*Q*Δ.val).leadingCoeff⁻¹ ≠ 0 := (mul_ne_zero_iff.mp hH.ne_zero).2
    rw [← hg.natDegree_mul hR,hmul]
    unfold H
    rw [natDegree_mul hH' hC,natDegree_C,Nat.add_zero,natDegree_mul (hs.mul hQ).ne_zero hΔ,
      hs.natDegree_mul hQ]
  have hlen : t+w = R.natDegree + m + (r-1-Δ.val.natDegree) := by unfold w; omega
  have hwd : z ≤ 8*w := by
    have := hw g.natDegree hsml
    unfold w
    omega
  unfold compactCenteredError compactPhysicalError
  dsimp only
  rw [ht,sub_sub_sub_cancel_left]
  apply (compact_axis_principal_tau hR hlen ρ ht (s*Q*Δ.val)).trans
  rw [mul_div_assoc]
  exact mul_le_mul (compact_axis_pruned_density ρ s Q Δ.val) (hτ R w hR (by omega) hwd)
    (by positivity) (by unfold compactWitnessDensity; positivity)

/-- A perturbation bounded by p·E per retained label costs at most
2E² on the original scale, and not a factor for the number of buckets. -/
theorem compact_axis_adjust {X : Type*} [Fintype X] {Y : X → Type*}
    (S : ∀ x, Finset (Y x)) (f g : ∀ x, Y x → ℂ) {p W E : ℝ}
    (hW : (∑ x, ((S x).card : ℝ)) ≤ W)
    (h : ∀ x, ∀ i ∈ S x, ‖f x i - g x i‖ ≤ p*E) :
    (∑ x, ∑ i ∈ S x, ‖f x i‖^2) / (W*p^2) ≤
      2*((∑ x, ∑ i ∈ S x, ‖g x i‖^2) / (W*p^2)) + 2*E^2 := by
  have hW' : 0 ≤ W := le_trans (by positivity) hW
  have hsum : (∑ x, ∑ i ∈ S x, ‖f x i‖^2) ≤
      2*(∑ x, ∑ i ∈ S x, ‖g x i‖^2) + (∑ x, ((S x).card : ℝ))*(2*(p*E)^2) := by
    rw [mul_sum,sum_mul,← sum_add_distrib]
    refine sum_le_sum (fun x _ => ?_)
    rw [mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    refine sum_le_sum (fun i hi => ?_)
    have hnorm := (norm_le_norm_sub_add (f x i) (g x i)).trans
      (add_le_add_left (h x i hi) ‖g x i‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by nlinarith [sq_nonneg (p*E-‖g x i‖)])
  by_cases hd : W*p^2 = 0
  · rw [hd,div_zero,div_zero,mul_zero,zero_add]
    positivity
  rw [← mul_div_assoc,div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hd)),add_mul,
    div_mul_cancel₀ _ hd]
  refine hsum.trans (add_le_add_right ?_ _)
  exact (mul_le_mul_of_nonneg_right hW (by positivity)).trans_eq (by ring)

omit [CharP K 2] in
private theorem compact_axis_log_decay {C₀ : ℝ} {u A : ℕ}
    (hn : 0 < n) (hu : n ≤ qK K ^ u) (hlog : u*A ≤ z/16) :
    2*(1 / (n:ℝ)^A) + 2*(C₀^2 / (qK K:ℝ)^(z/16))^2 ≤
      (2 + 2*C₀^4) / (n:ℝ)^A := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq : 1 ≤ (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hpow : (n:ℝ)^A ≤ ((qK K:ℝ)^(z/16))^2 := by
    refine (pow_le_pow_left₀ hpos.le (by exact_mod_cast hu : (n:ℝ) ≤ (qK K:ℝ)^u) A).trans ?_
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ hq (by omega)
  rw [add_div, mul_div_assoc, div_pow, ← pow_mul,show 2*2 = (4:ℕ) by decide]
  have hcc := div_le_div_of_nonneg_left (show 0 ≤ C₀^4 by positivity) (pow_pos hpos A) hpow
  rw [← mul_div_assoc, mul_one]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hcc zero_le_two) _

set_option maxHeartbeats 2000000 in
/-- The actual centered retained-row estimate, including the principal
error.  The constant depends on K,J alone and the lengths work for all
admissible D,h.  The predicates retain all marked axes, not a chosen subset
of rays.  Centering here is by p(sQΔ), still before restoring the witnesses
dividing Δ.  This is not yet the complete insertion estimate for W. -/
theorem compact_axis_centered_inverse (H : HayesSqrtRoots K) (hJ : 0 < J) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {n d l z u v A : ℕ}, l ≤ d → 4*z+4+2*d ≤ n →
      16+J*J+J ≤ z → 9*n ≤ J*z → n ≤ qK K^u →
      u*(6*J+5+A) ≤ z/2 → u*A ≤ z/16 → 16*v ≤ z →
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k+1 = r+m ∧ d+l+(n-d-l) = n ∧
      r+2*m = n-d-l+1 ∧ r+(n-d-l) = 2*k+1 ∧
    ∀ (s Q h : K[X]), s.Monic → Q.Monic → Squarefree Q → IsCoprime Q h →
      h.degree < (n : WithBot ℕ) → Q.natDegree+2*s.natDegree = d → 2*s.natDegree ≤ z →
    ∃ row : CompactAxisRows K r k m,
      (∀ Δ : degreeLT K r, Δ.val ≠ 0 →
        (∀ b i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val * z.val) ∧
        ∃ E : RayAxis Δ.val r →
            (degreeLT K (r-1) × degreeLT K m × degreeLT K m ≃ MonicDegK K (n-d-l)),
          ∀ b i x y, Part32a.axisD b.val.1 (E b (i,x,y)).val = (row Δ b (i,x)).val) ∧
      (∑ Δ, ∑ i ∈ compactRetained s Q h l row Δ,
        ‖compactCenteredError s Q h row (witnessDegree J (d+r+v)) Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^(r-1) * (qK K : ℝ)^l *
          (compactWitnessDensity (witnessDegree J (d+r+v)) (s^2 * Q))^2) ≤ C₁ / (n:ℝ)^A := by
  obtain ⟨C₀,hC₀,hτ⟩ := compact_axis_tau_decay K hJ
  refine ⟨2+2*C₀^4,by positivity,?_⟩
  intro n d l z u v A hl hroom hbig hJn hu hlog hlogA hv
  obtain ⟨r,k,m,hr,hm,hgap,ha,hrm,hk,hn,ht,hmJ,hrJ,htu,hfit,hw⟩ :=
    compact_axis_choose_lengths hl hroom hJ hbig hJn hlog hv
  have hkr : k+1 = r+m := by omega
  refine ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,?_⟩
  intro s Q h hs hQ hsq hh hhdeg hD hsmall
  obtain ⟨row,hrow,hmain⟩ := compact_axis_retained_inverse H hJ hn ht hmJ hrJ
    (by omega) (by omega) hs hQ hsq hh hhdeg rfl hD ha hrm hk (hfit _ hsmall)
    hsmall hm hgap hu htu hlog
  refine ⟨row,hrow,?_⟩
  let ρ := witnessDegree J (d+r+v)
  have hsum : (∑ j, ρ j) = d+r+v := (longAxis_witnessDegrees_of_budget hJ ht hmJ hrJ).2.2.1
  have hc : (∑ Δ, ((compactRetained s Q h l row Δ).card : ℝ)) ≤
      (Iq K r:ℝ)^2 * (qK K : ℝ)^(r-1) * (qK K : ℝ)^l := by
    exact_mod_cast compact_retained_card s Q h l row
  have he := compact_axis_adjust (compactRetained s Q h l row)
    (compactCenteredError s Q h row ρ) (compactPhysicalError s Q h row ρ) hc
    (p := compactWitnessDensity ρ (s^2*Q)) (E := C₀^2 / (qK K:ℝ)^(z/16))
    (fun _ _ hi => compact_axis_centering hi ρ hsum hs hQ rfl hD hkr (by omega)
      (hfit _ hsmall) (fun c hc => hm.trans (hw _ _ hsmall hc))
      (fun R w hR hRn => hτ R n z w hR hRn hJn))
  exact he.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hmain (by positivity)) _).trans
    (compact_axis_log_decay (C₀ := C₀) (by omega) hu hlogA))


private theorem compact_axis_sq_exp {u : ℕ} (hu : 6 ≤ u) : (u+1)^2 ≤ 2^u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    rw [pow_succ 2 u]
    nlinarith

/-- A direct all-large-degree schedule: the Θ(n) margin is floor(16n/J).
The square root of n is used only to *verify* a growth inequality, not
as a witness degree or as an entropy loss in the proof. -/
theorem compact_axis_schedule {A v q : ℕ} (hq : 2 ≤ q) (hJ : 0 < J)
    (hn : (J*(16+J*J+J) + J*(16*(6*J+5+A)) + 6)^2 ≤ n)
    (hd : 68*n ≤ J*(n-2*d)) (hv : J*v ≤ n) :
    let z := 16*n/J
    4*z+4+2*d ≤ n ∧ 16+J*J+J ≤ z ∧ 9*n ≤ J*z ∧ n ≤ q^n.sqrt ∧
      n.sqrt*(6*J+5+A) ≤ z/2 ∧ n.sqrt*A ≤ z/16 ∧ 16*v ≤ z := by
  intro z
  have hl := Nat.le_sqrt'.mpr hn
  have hsn := Nat.sqrt_le_self n
  have hsn' := Nat.sqrt_le n
  have hjn := Nat.le_mul_of_pos_right J (show 0 < 16+J*J+J by omega)
  have hj : J ≤ n := by omega
  have hdiv : J*z ≤ 16*n := Nat.mul_div_le _ _
  have hsum : 16*n%J + J*z = 16*n := Nat.mod_add_div _ _
  have hmod := Nat.mod_lt (16*n) hJ
  have hmin : 9*n ≤ J*z := by omega
  have hlarge : 16+J*J+J ≤ z :=
    Nat.le_of_mul_le_mul_left (by omega : J*(16+J*J+J) ≤ J*z) hJ
  have hleft : 4*z+4 ≤ n-2*d := by
    apply Nat.le_of_mul_le_mul_left _ hJ
    rw [Nat.mul_add,Nat.mul_left_comm J 4 z]
    omega
  have hp : n ≤ q^n.sqrt := by
    refine (show n ≤ (n.sqrt+1)^2 by simpa [sq] using (Nat.lt_succ_sqrt n).le).trans ?_
    exact (compact_axis_sq_exp (by omega)).trans (Nat.pow_le_pow_left hq _)
  have hu : 16*(n.sqrt*(6*J+5+A)) ≤ z := by
    apply Nat.le_of_mul_le_mul_left _ hJ
    rw [← Nat.mul_assoc 16, Nat.mul_comm 16, Nat.mul_assoc, Nat.mul_left_comm J]
    have hbound := Nat.mul_le_mul_left n.sqrt
      (show J*(16*(6*J+5+A)) ≤ n.sqrt by omega)
    omega
  have hu' := Nat.mul_le_mul_left n.sqrt (show A ≤ 6*J+5+A by omega)
  have hv' : 16*v ≤ z := by
    apply (Nat.le_div_iff_mul_le hJ).mpr
    rw [Nat.mul_assoc, Nat.mul_comm v]
    exact Nat.mul_le_mul_left 16 hv
  exact ⟨by omega,hlarge,hmin,hp,by omega,by omega,hv'⟩

set_option maxHeartbeats 1800000 in
/-- Uniform compact estimate in its all-large-degree form.  For fixed
J, the chosen r,k,m are common to *every* h of degree below n and every
D in the indicated squarepart range.  Both principal and nonprincipal
rays are paid here. Large-gcd, diagonal and removed-witness contributions
are still outside the indicated finite sum. -/
theorem compact_axis_centered_uniform (H : HayesSqrtRoots K) (hJ : 0 < J) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ A : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ d l v : ℕ, l ≤ d → 68*n ≤ J*(n-2*d) → J*v ≤ n →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k+1 = r+m ∧ d+l+(n-d-l) = n ∧
      r+2*m = n-d-l+1 ∧ r+(n-d-l) = 2*k+1 ∧
    ∀ (s Q h : K[X]), s.Monic → Q.Monic → Squarefree Q → IsCoprime Q h →
      h.degree < (n : WithBot ℕ) → Q.natDegree+2*s.natDegree = d → 2*s.natDegree ≤ z →
    ∃ row : CompactAxisRows K r k m,
      (∀ Δ : degreeLT K r, Δ.val ≠ 0 →
        (∀ b i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val * z.val) ∧
        ∃ E : RayAxis Δ.val r →
            (degreeLT K (r-1) × degreeLT K m × degreeLT K m ≃ MonicDegK K (n-d-l)),
          ∀ b i x y, Part32a.axisD b.val.1 (E b (i,x,y)).val = (row Δ b (i,x)).val) ∧
      (∑ Δ, ∑ i ∈ compactRetained s Q h l row Δ,
        ‖compactCenteredError s Q h row (witnessDegree J (d+r+v)) Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^(r-1) * (qK K : ℝ)^l *
          (compactWitnessDensity (witnessDegree J (d+r+v)) (s^2 * Q))^2) ≤ C₁ / (n:ℝ)^A := by
  obtain ⟨C₁,hC,h⟩ := compact_axis_centered_inverse H hJ
  refine ⟨C₁,hC,fun A => ⟨(J*(16+J*J+J) + J*(16*(6*J+5+A)) + 6)^2,?_⟩⟩
  intro n hn d l v hl hd hv
  obtain ⟨hroom,hbig,hJn,hu,hlog,hlogA,hv'⟩ :=
    compact_axis_schedule (show 2 ≤ qK K from Fintype.one_lt_card) hJ hn hd hv
  exact h hl hroom hbig hJn hu hlog hlogA hv'

end Actual

end
end SuperPolyChar2.Part63

#print axioms SuperPolyChar2.Part63.compact_axis_divisor_count
#print axioms SuperPolyChar2.Part63.compact_axis_fourier
#print axioms SuperPolyChar2.Part63.compact_axis_principal_error
#print axioms SuperPolyChar2.Part63.compact_axis_nonprincipal
#print axioms SuperPolyChar2.Part63.compactAxisWeight_eq
#print axioms SuperPolyChar2.Part63.CompactAxisGeometry.toAxisRayBucket
#print axioms SuperPolyChar2.Part63.compact_axis_joint_saving

#print axioms SuperPolyChar2.Part63.compact_axis_layer_lower
#print axioms SuperPolyChar2.Part63.compact_axis_density_lower
#print axioms SuperPolyChar2.Part63.compact_axis_inverse_budget

#print axioms SuperPolyChar2.Part63.compact_axis_joint_inverse

#print axioms SuperPolyChar2.Part63.compact_axis_conductor_degree
#print axioms SuperPolyChar2.Part63.compact_axis_geometry_of_rows

#print axioms SuperPolyChar2.Part63.compact_axis_lift_stats
#print axioms SuperPolyChar2.Part63.compact_axis_lift_gate
#print axioms SuperPolyChar2.Part63.compact_axis_rows_exist

#print axioms SuperPolyChar2.Part63.compactRetained_mem
#print axioms SuperPolyChar2.Part63.compact_axis_retained_geometry

#print axioms SuperPolyChar2.Part63.compact_axis_retained_inverse

#print axioms SuperPolyChar2.Part63.compact_axis_choose_lengths
#print axioms SuperPolyChar2.Part63.compact_axis_unit_lower

#print axioms SuperPolyChar2.Part63.compact_axis_ray_unit
#print axioms SuperPolyChar2.Part63.compact_axis_principal_tau
#print axioms SuperPolyChar2.Part63.compact_axis_pruned_density

#print axioms SuperPolyChar2.Part63.compact_retained_card
#print axioms SuperPolyChar2.Part63.compact_axis_tau_decay

#print axioms SuperPolyChar2.Part63.compact_axis_centering
#print axioms SuperPolyChar2.Part63.compact_axis_adjust

#print axioms SuperPolyChar2.Part63.compact_axis_centered_inverse

#print axioms SuperPolyChar2.Part63.compact_axis_schedule
#print axioms SuperPolyChar2.Part63.compact_axis_centered_uniform
