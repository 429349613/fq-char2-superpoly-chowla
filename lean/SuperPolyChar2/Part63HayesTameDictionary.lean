import SuperPolyChar2.Part63NormFiber
import SuperPolyChar2.Part63HayesTraceRootCensus
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.FieldTheory.Finite.GaloisField

namespace SuperPolyChar2.Part63
open Polynomial Finset Part53HayesUnits
open scoped Classical
noncomputable section

/-!
# Finite coordinates of the split Hayes norm

A finite centre of multiplicity m + 1 contributes the entire Taylor jet
modulo U^(m+1), not just its constant term. Distinct centres are used only
for the CRT equivalence. The normative calculation is for the relative
extension E/F with centres already in F; it does not silently identify the
absolute Frobenius of a smaller field with the relative Frobenius.
-/

section Jets

variable {K : Type*} [Field K]

/-- Substitute T = c + U, keeping the first k + 1 coefficients. -/
def tameJet (c : K) (k : ℕ) : K[X] →+* Trunc K k :=
  (AdjoinRoot.mk (powerMod k)).comp (taylorAlgHom c).toRingHom

theorem tameJet_apply (c : K) (k : ℕ) (P : K[X]) :
    tameJet c k P = AdjoinRoot.mk (powerMod k) (taylor c P) := rfl

theorem tameJet_constant (c : K) (k : ℕ) (P : K[X]) :
    constant k (tameJet c k P) = P.eval c := by
  rw [tameJet_apply, constant_mk, taylor_coeff_zero]

theorem tameJet_eq_zero_iff (c : K) (k : ℕ) (P : K[X]) :
    tameJet c k P = 0 ↔ (X - C c) ^ (k+1) ∣ P := by
  rw [tameJet_apply, AdjoinRoot.mk_eq_zero]
  constructor
  · intro h
    have h' := map_dvd (taylorAlgHom (-c)).toRingHom h
    change taylor (-c) ((X : K[X]) ^ (k+1)) ∣ taylor (-c) (taylor c P) at h'
    simpa only [taylor_taylor, neg_add_cancel, taylor_zero, taylor_X_pow,
      map_neg, sub_eq_add_neg] using h'
  · intro h
    have h' := map_dvd (taylorAlgHom c).toRingHom h
    change taylor c ((X - C c) ^ (k+1)) ∣ taylor c P at h'
    rwa [taylor_pow, taylor_X_sub_C] at h'

theorem tameJet_isUnit_iff (c : K) (k : ℕ) (P : K[X]) :
    IsUnit (tameJet c k P) ↔ P.eval c ≠ 0 := by
  constructor
  · intro h
    simpa only [tameJet_constant] using (h.map (constant k)).ne_zero
  · intro h
    have hc : (C (P.eval c)⁻¹ * taylor c P).coeff 0 = 1 := by
      rw [coeff_C_mul, taylor_coeff_zero, inv_mul_cancel₀ h]
    have hu := mk_isUnit k hc
    rw [map_mul, IsUnit.mul_iff] at hu
    exact hu.2

variable {ι : Type*} [Fintype ι] {M : K[X]} (γ : ι → K) (m : ι → ℕ)

/-- Reduction modulo the full split modulus, including repeated factors. -/
def tameResidueHom (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) :
    AdjoinRoot M →+* ((i : ι) → Trunc K (m i)) :=
  RingHom.pi (f := fun i => Trunc K (m i)) fun i =>
    Ideal.Quotient.lift (Ideal.span {M}) (tameJet (γ i) (m i)) (by
      intro P hP
      apply (tameJet_eq_zero_iff (γ i) (m i) P).2
      have hd : M ∣ P := Ideal.mem_span_singleton.mp hP
      rw [hM] at hd
      exact (dvd_prod_of_mem (fun j => (X - C (γ j)) ^ (m j+1)) (mem_univ i)).trans hd)

theorem tameResidueHom_mk (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1))
    (P : K[X]) (i : ι) :
    tameResidueHom γ m hM (AdjoinRoot.mk M P) i = tameJet (γ i) (m i) P := rfl

theorem tameResidueHom_bijective (hγ : Function.Injective γ)
    (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) :
    Function.Bijective (tameResidueHom γ m hM) := by
  let D := fun i => (X - C (γ i)) ^ (m i+1)
  have hc : Pairwise (Function.onFun IsCoprime D) :=
    fun _ _ hij => (pairwise_coprime_X_sub_C hγ hij).pow
  constructor
  · intro x y h
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [AdjoinRoot.mk_eq_mk, hM]
    apply Fintype.prod_dvd_of_coprime hc
    intro i
    apply (tameJet_eq_zero_iff (γ i) (m i) (P-Q)).1
    rw [map_sub, sub_eq_zero]
    exact congrFun h i
  · intro y
    choose U hU using fun i => AdjoinRoot.mk_surjective (y i)
    let I := fun i => (Ideal.span {D i} : Ideal K[X])
    have hcI : Pairwise (Function.onFun IsCoprime I) :=
      fun i j hij => (Ideal.isCoprime_span_singleton_iff (D i) (D j)).2 (hc hij)
    obtain ⟨z, hz⟩ := Ideal.quotientInfToPiQuotient_surj hcI
      (fun i => Ideal.Quotient.mk (I i) (taylor (-γ i) (U i)))
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨AdjoinRoot.mk M P, ?_⟩
    funext i
    have he : AdjoinRoot.mk (D i) P = AdjoinRoot.mk (D i) (taylor (-γ i) (U i)) :=
      congrFun hz i
    have h := (tameJet_eq_zero_iff (γ i) (m i) _).2 (AdjoinRoot.mk_eq_mk.mp he)
    rw [map_sub, sub_eq_zero] at h
    rw [tameResidueHom_mk, h, tameJet_apply, taylor_taylor, add_neg_cancel,
      taylor_zero, hU]

/-- The empty product (M = 1) is allowed. -/
def tameResidueEquiv (hγ : Function.Injective γ)
    (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) :
    AdjoinRoot M ≃+* ((i : ι) → Trunc K (m i)) :=
  RingEquiv.ofBijective (tameResidueHom γ m hM) (tameResidueHom_bijective γ m hγ hM)

/-- The finite coordinate of the actual ray group, not its reduction mod rad M. -/
def tameUnitsEquiv (hγ : Function.Injective γ)
    (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) :
    (AdjoinRoot M)ˣ ≃* ((i : ι) → (Trunc K (m i))ˣ) :=
  (Units.mapEquiv (tameResidueEquiv γ m hγ hM).toMulEquiv).trans MulEquiv.piUnits

theorem tameUnitsEquiv_val (hγ : Function.Injective γ)
    (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) (u : (AdjoinRoot M)ˣ) (i : ι) :
    (tameUnitsEquiv γ m hγ hM u i).val = tameResidueHom γ m hM u.val i := rfl

/-- The complete ray has the same label count as the split Lang box.
No coprimality hypothesis on the modulus itself is imposed. -/
def tameRayEquiv (hγ : Function.Injective γ)
    (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) (k : ℕ) :
    Part53RaySeries.Ray M k ≃* SplitFiberBox K m k :=
  (tameUnitsEquiv γ m hγ hM).prodCongr (MulEquiv.refl _)

/-- Recover the required finite presentation from splitting, with no
arbitrary choice of centres or assumption of simple roots. -/
theorem tameSplitPresentation (hM : M.Monic) (hs : M.Splits) :
    M = ∏ z : M.roots.toFinset, (X - C (z : K)) ^ ((rootMultiplicity z.val M - 1)+1) := by
  calc
    M = ∏ z : M.roots.toFinset, (X - C (z : K)) ^ rootMultiplicity z.val M := by
      rw [prod_coe_sort M.roots.toFinset (fun x => (X - C x) ^ rootMultiplicity x M),
        ← prod_multiset_root_eq_finset_root]
      exact hs.eq_prod_roots_of_monic hM
    _ = _ := by
      apply prod_congr rfl
      intro z _
      have hz := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp z.property)
      rw [count_roots] at hz
      rw [Nat.sub_add_cancel hz]

end Jets

section Relative

variable (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Finite E]
  [Algebra F E]

omit [Fintype F] [Finite E] in
theorem tameJet_incl (c : F) (k : ℕ) (P : F[X]) :
    truncFiberIncl F E k (tameJet c k P) =
      tameJet (algebraMap F E c) k (P.map (algebraMap F E)) := by
  rw [tameJet_apply, truncFiberIncl_mk, Polynomial.map_taylor, tameJet_apply]

/-- A linear factor in one split local ring above a good point. -/
def tameLinear (c : F) (k : ℕ) (x : E) (hx : algebraMap F E c ≠ x) : (Trunc E k)ˣ :=
  ((tameJet_isUnit_iff (algebraMap F E c) k (X-C x)).2 (by
    rw [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr hx)).unit

omit [Fintype F] [Finite E] in
theorem tameLinear_val (c : F) (k : ℕ) (x : E) (hx : algebraMap F E c ≠ x) :
    (tameLinear F c k x hx).val = tameJet (algebraMap F E c) k (X-C x) :=
  IsUnit.unit_spec _

omit [Fintype F] [Finite E] in
theorem tameJet_linear (c : F) (k : ℕ) (x : E) :
    tameJet (algebraMap F E c) k (X-C x) = AdjoinRoot.root (powerMod k) +
      AdjoinRoot.of (powerMod k) (algebraMap F E c) - AdjoinRoot.of (powerMod k) x := by
  rw [tameJet_apply, map_sub, taylor_X, taylor_C, map_sub, map_add]
  rfl

theorem tameLinear_iterate (c : F) (k : ℕ) (x : E) (hx : algebraMap F E c ≠ x) (i : ℕ) :
    ((Units.map (truncFiberFrob F E k).toMonoidHom)^[i] (tameLinear F c k x hx)).val =
      tameJet (algebraMap F E c) k
        (X - C ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i) x)) := by
  induction i with
  | zero => exact tameLinear_val F c k x hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    change truncFiberFrob F E k
      (((Units.map (truncFiberFrob F E k).toMonoidHom)^[i] (tameLinear F c k x hx)).val) = _
    rw [ih, pow_succ', tameJet_linear, tameJet_linear, map_sub, map_add,
      truncFiberFrob_of, truncFiberFrob_of, AlgEquiv.commutes]
    simp [truncFiberFrob]

/-- Relative norm of the genuine linear jet, including the nilpotent slots. -/
theorem tameLinear_norm (c : F) (k : ℕ) (x : E) (hx : algebraMap F E c ≠ x) :
    (normFiberPrefix (truncFiberFrob F E k) (tameLinear F c k x hx)
      (Module.finrank F E)).val =
    tameJet (algebraMap F E c) k (∏ i ∈ range (Module.finrank F E),
      (X - C ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i) x))) := by
  unfold normFiberPrefix
  rw [Units.coe_prod, _root_.map_prod]
  apply prod_congr rfl
  intro i _
  exact tameLinear_iterate F c k x hx i

/-- The full Frobenius product has the correct multiplicity for points
defined over proper subfields as well. -/
theorem tameFrobenius_product (x : E) :
    (∏ i ∈ range (Module.finrank F E),
      (X - C ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i) x))) =
    ((minpoly F x) ^ (Module.finrank F E / (minpoly F x).natDegree)).map
      (algebraMap F E) := by
  let : Fintype E := Fintype.ofFinite E
  let G := Gal(E/F)
  let O := MulAction.orbit G x
  let H := MulAction.stabilizer G x
  let p := minpoly F x
  let P := p.map (algebraMap F E)
  have hi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hp : p.Monic := minpoly.monic hi
  have hP : P.Monic := hp.map _
  have hs : P.Splits := Normal.splits inferInstance x
  have hn : P.roots.Nodup := nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable F x))
  let S : Finset E := ⟨P.roots, hn⟩
  have horb : (S : Set E) = O := by
    ext y
    change y ∈ P.roots ↔ y ∈ MulAction.orbit Gal(E/F) x
    rw [mem_roots hP.ne_zero, IsRoot.def, ← Normal.minpoly_eq_iff_mem_orbit,
      eq_comm (a := minpoly F y), minpoly.eq_iff_aeval_eq_zero (minpoly.irreducible hi) hp]
    exact iff_of_eq (congrArg (· = 0) (eval_map_algebraMap p y))
  have ho : (∏ z : O, (X - C (z : E))) = P := by
    calc
      _ = ∏ z ∈ S, (X - C z) :=
        (prod_subtype S (p := fun y => y ∈ O) (Set.ext_iff.mp horb) (fun y => X - C y)).symm
      _ = P := (hs.eq_prod_roots_of_monic hP).symm
  have hpow : (∏ i ∈ range (Module.finrank F E),
      (X - C ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i) x))) =
      P ^ Fintype.card H := by
    calc
      _ = ∏ σ : Gal(E/F), (X - C (σ x)) := by
        rw [prod_range]
        exact Fintype.prod_bijective _
          (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E) _ _ (fun _ => rfl)
      _ = ∏ z : O × H, (X - C (z.1 : E)) :=
        Fintype.prod_equiv (MulAction.orbitProdStabilizerEquivGroup G x).symm _ _ (fun _ => rfl)
      _ = P ^ Fintype.card H := by
        rw [Fintype.prod_prod_type]
        simp only [prod_const, card_univ, Finset.prod_pow, ho]
  have hdeg := congrArg natDegree hpow
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _), natDegree_pow,
    show P.natDegree = p.natDegree from hp.natDegree_map _] at hdeg
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one] at hdeg
  have he : Module.finrank F E / (minpoly F x).natDegree = Fintype.card H := by
    rw [hdeg]
    exact Nat.mul_div_cancel _ (minpoly.natDegree_pos hi)
  rw [hpow, he, Polynomial.map_pow]

omit [Fintype F] in
/-- The good-point test for the actual (possibly nonsquarefree) polynomial modulus. -/
theorem tameNormUnit (M : F[X]) (x : E) (hx : aeval x M ≠ 0) :
    IsUnit (AdjoinRoot.mk M ((minpoly F x) ^
      (Module.finrank F E / (minpoly F x).natDegree))) := by
  rw [map_pow]
  apply IsUnit.pow
  apply (Part46l4.unit_mk_iff _ _).2
  apply (minpoly.irreducible (Algebra.IsIntegral.isIntegral x :
    IsIntegral F x)).coprime_iff_not_dvd.2
  rintro ⟨P, rfl⟩
  exact hx (by rw [map_mul, minpoly.aeval, zero_mul])

variable {ι : Type*} [Fintype ι] {M : F[X]} (γ : ι → F) (m : ι → ℕ)

omit [Fintype F] [Finite E] in
theorem tameGood_iff (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) (x : E) :
    aeval x M ≠ 0 ↔ ∀ i, algebraMap F E (γ i) ≠ x := by
  rw [hM, _root_.map_prod, prod_ne_zero_iff]
  simp only [map_pow, map_sub, aeval_X, aeval_C, mem_univ, forall_true_left,
    pow_ne_zero_iff (Nat.succ_ne_zero _), sub_ne_zero]
  exact forall_congr' fun _ => ne_comm

/-- The finite coordinate of the actual base-field ray label maps via CRT
and coefficient extension to the relative norm of every linear local jet. -/
theorem tameNorm_finite_coordinate (hγ : Function.Injective γ)
    (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) (x : E) (hx : aeval x M ≠ 0) (i : ι) :
    Units.map (truncFiberIncl F E (m i)).toMonoidHom
      (tameUnitsEquiv γ m hγ hM (tameNormUnit F M x hx).unit i) =
    normFiberPrefix (truncFiberFrob F E (m i))
      (tameLinear F (γ i) (m i) x ((tameGood_iff F γ m hM x).mp hx i))
      (Module.finrank F E) := by
  apply Units.ext
  change truncFiberIncl F E (m i)
    (tameUnitsEquiv γ m hγ hM (tameNormUnit F M x hx).unit i).val = _
  rw [tameUnitsEquiv_val, IsUnit.unit_spec, tameResidueHom_mk, tameJet_incl,
    tameLinear_norm, tameFrobenius_product]

/-- The actual relative ray label of a good point, before pullback to
a smaller nonsplit coefficient field. -/
def tameNormRay (M : F[X]) (k : ℕ) (x : E) (hx : aeval x M ≠ 0) :
    Part53RaySeries.Ray M k :=
  ((tameNormUnit F M x hx).unit, reverseUnit k
    ((minpoly.monic (Algebra.IsIntegral.isIntegral x : IsIntegral F x)).pow
      (Module.finrank F E / (minpoly F x).natDegree)))

theorem tameNormRay_finite (hγ : Function.Injective γ)
    (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) (k : ℕ)
    (x : E) (hx : aeval x M ≠ 0) (i : ι) :
    Units.map (truncFiberIncl F E (m i)).toMonoidHom
      ((tameRayEquiv γ m hγ hM k (tameNormRay F M k x hx)).1 i) =
    normFiberPrefix (truncFiberFrob F E (m i))
      (tameLinear F (γ i) (m i) x ((tameGood_iff F γ m hM x).mp hx i))
      (Module.finrank F E) :=
  tameNorm_finite_coordinate F γ m hγ hM x hx i

omit [Fintype F] in
/-- Nonunits are exactly the deleted centres, including when M has
multiple factors. Positivity of the exponent matters in this direction. -/
theorem tameNormUnit_iff (M : F[X]) (x : E) :
    IsUnit (AdjoinRoot.mk M ((minpoly F x) ^
      (Module.finrank F E / (minpoly F x).natDegree))) ↔ aeval x M ≠ 0 := by
  refine ⟨fun hu h => ?_, tameNormUnit F M x⟩
  have hi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have he : 0 < Module.finrank F E / (minpoly F x).natDegree :=
    Nat.div_pos (minpoly.natDegree_le x) (minpoly.natDegree_pos hi)
  rw [map_pow, isUnit_pow_iff he.ne', Part46l4.unit_mk_iff,
    (minpoly.irreducible hi).coprime_iff_not_dvd] at hu
  exact hu (minpoly.dvd F x h)

omit [Fintype F] in
private theorem tameValue_pow (v : Part53RayEuler.MonicWeight F)
    {P : F[X]} (hp : P.Monic) (e : ℕ) :
    v.value (P^e) (hp.pow e) = v.value P hp ^ e := by
  induction e with
  | zero => simpa using v.one
  | succ e ih =>
    have h := congrArg (fun z : {Q : F[X] // Q.Monic} => v.value z.val z.property)
      (Subtype.ext (pow_succ P e) :
        (⟨P^(e+1), hp.pow (e+1)⟩ : {Q : F[X] // Q.Monic}) =
          ⟨P^e * P, (hp.pow e).mul hp⟩)
    rw [pow_succ (v.value P hp) e]
    exact h.trans ((v.mul (hp.pow e) hp).trans (by rw [ih]))

omit [Fintype F] in
/-- Exactly the pointwise summand in the Euler-trace census. Good points
use the genuine label; bad points contribute zero, never a dummy class. -/
theorem tameNormRay_summand (M : F[X]) (k : ℕ) (χ : Part53RaySeries.Ray M k →* ℂ)
    (x : E) :
    (if hp : (minpoly F x).Monic then
        (Part53RayEuler.rayWeight M k χ).value (minpoly F x) hp else 0) ^
        (Module.finrank F E / (minpoly F x).natDegree) =
    if hx : aeval x M ≠ 0 then χ (tameNormRay F M k x hx) else 0 := by
  have hp := minpoly.monic (Algebra.IsIntegral.isIntegral x : IsIntegral F x)
  rw [dite_eq_left hp, ← tameValue_pow]
  change Part53RayPolynomial.rayValue M k χ ((minpoly F x) ^
    (Module.finrank F E / (minpoly F x).natDegree)) (hp.pow _) = _
  unfold Part53RayPolynomial.rayValue Part53RaySeries.point
  by_cases hx : aeval x M ≠ 0
  · rw [dite_eq_left hx, dite_eq_left (tameNormUnit F M x hx)]
    rfl
  · rw [dite_eq_right hx, dite_eq_right ((tameNormUnit_iff F M x).not.mpr hx)]
    rfl

end Relative

section Descent

variable (K : Type*) [Field K] {F : Type*} [Field F] [Finite F] [Algebra K F]

/-- Descend the polynomial product *before* reducing it. This avoids
choosing a representative fixed by Frobenius in a nonreduced quotient.
In particular, automorphisms act on the centres as well as on the digits. -/
theorem tamePolyNorm_exists (P : F[X]) :
    ∃ A : K[X], A.map (algebraMap K F) = ∏ σ : Gal(F/K), P.map σ.toRingHom := by
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  intro n
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).2
  intro τ
  have he : (∏ σ : Gal(F/K), P.map σ.toRingHom).map τ.toRingHom =
      (∏ σ : Gal(F/K), P.map σ.toRingHom) := by
    rw [Polynomial.map_prod]
    apply Fintype.prod_equiv (Equiv.mulLeft τ)
    intro σ
    rw [Polynomial.map_map]
    rfl
  have hc := congrArg (fun Q : F[X] => Q.coeff n) he
  rw [coeff_map] at hc
  exact hc

def tamePolyNorm (P : F[X]) : K[X] := (tamePolyNorm_exists K P).choose

theorem tamePolyNorm_map (P : F[X]) :
    (tamePolyNorm K P).map (algebraMap K F) = ∏ σ : Gal(F/K), P.map σ.toRingHom :=
  (tamePolyNorm_exists K P).choose_spec

theorem tamePolyNorm_monic {P : F[X]} (hp : P.Monic) : (tamePolyNorm K P).Monic := by
  apply (Polynomial.monic_map_iff (f := algebraMap K F)).1
  rw [tamePolyNorm_map]
  exact monic_prod_of_monic _ _ fun σ _ => hp.map σ.toRingHom

theorem tamePolyNorm_one :
    tamePolyNorm K (1 : F[X]) = 1 := by
  apply Polynomial.map_injective (algebraMap K F) (algebraMap K F).injective
  simp [tamePolyNorm_map]

theorem tamePolyNorm_mul (P Q : F[X]) :
    tamePolyNorm K (P * Q) = tamePolyNorm K P * tamePolyNorm K Q := by
  apply Polynomial.map_injective (algebraMap K F) (algebraMap K F).injective
  simp only [tamePolyNorm_map, Polynomial.map_mul, prod_mul_distrib]

/-- Congruence is preserved modulo M itself, not just its radical. -/
theorem tamePolyNorm_congr (M : K[X]) {P Q : F[X]}
    (h : AdjoinRoot.mk (M.map (algebraMap K F)) P =
      AdjoinRoot.mk (M.map (algebraMap K F)) Q) :
    AdjoinRoot.mk M (tamePolyNorm K P) = AdjoinRoot.mk M (tamePolyNorm K Q) := by
  rw [AdjoinRoot.mk_eq_mk, ← Polynomial.map_dvd_map' (algebraMap K F),
    Polynomial.map_sub, tamePolyNorm_map, tamePolyNorm_map, ← AdjoinRoot.mk_eq_mk,
    _root_.map_prod, _root_.map_prod]
  apply prod_congr rfl
  intro σ _
  rw [AdjoinRoot.mk_eq_mk, ← Polynomial.map_sub]
  have hc : σ.toRingHom.comp (algebraMap K F) = algebraMap K F := by
    ext a
    exact σ.commutes a
  have hd := map_dvd (Polynomial.mapRingHom σ.toRingHom) (AdjoinRoot.mk_eq_mk.mp h)
  simpa only [coe_mapRingHom, Polynomial.map_map, hc] using hd

variable (F)

/-- The finite-component norm on residues over a possibly nonsplit base.
No assertion of norm surjectivity is used. -/
def tameResidueNorm (M : K[X]) :
    AdjoinRoot (M.map (algebraMap K F)) →* AdjoinRoot M := by
  let R := AdjoinRoot (M.map (algebraMap K F))
  let lift := fun z : R => (AdjoinRoot.mk_surjective z).choose
  have hl (z : R) : AdjoinRoot.mk (M.map (algebraMap K F)) (lift z) = z :=
    (AdjoinRoot.mk_surjective z).choose_spec
  refine { toFun := fun z => AdjoinRoot.mk M (tamePolyNorm K (lift z))
           map_one' := ?_
           map_mul' := ?_ }
  · have h := tamePolyNorm_congr K M (P := lift 1) (Q := (1 : F[X]))
      (by rw [hl, map_one])
    rwa [tamePolyNorm_one, map_one] at h
  · intro z w
    have h := tamePolyNorm_congr K M (P := lift (z*w)) (Q := lift z * lift w)
      (by rw [hl, map_mul, hl, hl])
    rwa [tamePolyNorm_mul, map_mul] at h

theorem tameResidueNorm_mk (M : K[X]) (P : F[X]) :
    tameResidueNorm K F M (AdjoinRoot.mk (M.map (algebraMap K F)) P) =
      AdjoinRoot.mk M (tamePolyNorm K P) :=
  tamePolyNorm_congr K M (AdjoinRoot.mk_surjective
    (AdjoinRoot.mk (M.map (algebraMap K F)) P)).choose_spec

end Descent

section Tower

variable (K F : Type*) [Field K] [Fintype K] [Field F] [Fintype F] [Algebra K F]
  {E : Type*} [Field E] [Finite E] [Algebra F E] [Algebra K E] [IsScalarTower K F E]

theorem tamePolyNorm_map_frob (P : F[X]) :
    (tamePolyNorm K P).map (algebraMap K F) =
    ∏ i ∈ range (Module.finrank K F),
      P.map (FiniteField.frobeniusAlgEquivOfAlgebraic K F ^ i).toRingHom := by
  rw [tamePolyNorm_map, prod_range]
  exact (Fintype.prod_bijective _
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K F)
    _ (fun σ => P.map σ.toRingHom) (fun _ => rfl)).symm

omit [IsScalarTower K F E] in
theorem tameFrob_map_lift (P : F[X]) (i : ℕ) :
    (P.map (FiniteField.frobeniusAlgEquivOfAlgebraic K F ^ i).toRingHom).map
      (algebraMap F E) =
    (P.map (algebraMap F E)).map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ i).toRingHom := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext a
  change algebraMap F E ((FiniteField.frobeniusAlgEquivOfAlgebraic K F ^ i) a) =
    (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ i) (algebraMap F E a)
  rw [AlgEquiv.coe_pow, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, map_pow]

omit [IsScalarTower K F E] in
theorem tameFrob_tower (x : E) (i j : ℕ) :
    (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ i)
      ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ j) x) =
    (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ (Module.finrank K F * j + i)) x := by
  simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  rw [Module.card_eq_pow_finrank (K := K) (V := F), pow_add, pow_mul, pow_mul]

private theorem tameRange_prod {R : Type*} [CommMonoid R] (g : ℕ → R) (s r : ℕ) :
    (∏ i ∈ range s, ∏ j ∈ range r, g (s * j + i)) = ∏ u ∈ range (s * r), g u := by
  rw [prod_comm]
  induction r with
  | zero => simp
  | succ r ih => rw [prod_range_succ, ih, Nat.mul_succ, prod_range_add]

/-- Norm composition for every point x of E, even when x lies in a proper
subfield. The two fields need not be chosen minimally. -/
theorem tamePolyNorm_minpoly_tower (x : E) :
    tamePolyNorm K ((minpoly F x) ^ (Module.finrank F E / (minpoly F x).natDegree)) =
    (minpoly K x) ^ (Module.finrank K E / (minpoly K x).natDegree) := by
  apply Polynomial.map_injective (algebraMap K F) (algebraMap K F).injective
  apply Polynomial.map_injective (algebraMap F E) (algebraMap F E).injective
  have hc : (algebraMap F E).comp (algebraMap K F) = algebraMap K E :=
    (IsScalarTower.algebraMap_eq K F E).symm
  rw [tamePolyNorm_map_frob, Polynomial.map_map, hc, ← tameFrobenius_product K x,
    ← Module.finrank_mul_finrank K F E, ← tameRange_prod, Polynomial.map_prod]
  apply prod_congr rfl
  intro i _
  rw [tameFrob_map_lift, ← tameFrobenius_product F x, Polynomial.map_prod]
  apply prod_congr rfl
  intro j _
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  exact congrArg (fun a : E => X - C a) (tameFrob_tower K F x i j)

omit [Fintype K] [Fintype F] [Finite E] in
/-- Input to the larger split group may be tested with the original
modulus. No extra bad points are introduced on scalar extension. -/
theorem tameGood_tower (M : K[X]) (x : E) :
    aeval x (M.map (algebraMap K F)) = aeval x M := by
  rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq, aeval_def]

/-- N₀ of the finite part of the relative ray label is exactly the finite
part of the absolute label. The identity works over arbitrary monic M and
retains all nilpotent coordinates, also at centres moved by Frobenius. -/
theorem tameNormRay_tower_fst (M : K[X]) (k : ℕ) (x : E) (hx : aeval x M ≠ 0) :
    Units.map (tameResidueNorm K F M)
      (tameNormRay F (M.map (algebraMap K F)) k x (by rwa [tameGood_tower])).1 =
    (tameNormRay K M k x hx).1 := by
  apply Units.ext
  change tameResidueNorm K F M
    (tameNormUnit F (M.map (algebraMap K F)) x (by rwa [tameGood_tower])).unit.val = (tameNormUnit K M x hx).unit.val
  rw [IsUnit.unit_spec, IsUnit.unit_spec, tameResidueNorm_mk, tamePolyNorm_minpoly_tower]

end Tower

section Census

variable (K E : Type*) [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]

/-- The Euler trace is the sum over good extension-field points, with
the exact original ray value, not its radical or a single component. -/
theorem tameNormRay_trace (M : K[X]) (k : ℕ) (χ : Part53RaySeries.Ray M k →* ℂ) :
    (Part53RayEuler.rayWeight M k χ).trace (Module.finrank K E) =
    ∑ x : {x : E // aeval x M ≠ 0}, χ (tameNormRay K M k x.val x.property) := by
  rw [hayes_euler_trace_eq_minpoly_power_sum (E := E) _ Module.finrank_pos.ne'
    (Module.natCard_eq_pow_finrank (K := K) (V := E))]
  simp_rw [tameNormRay_summand K M k χ]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x : E => aeval x M ≠ 0)]
  have hn (x : {x : E // ¬ aeval x M ≠ 0}) :
      (if hx : aeval x.val M ≠ 0 then χ (tameNormRay K M k x.val hx) else 0) = 0 :=
    dite_eq_right x.property
  simp_rw [hn]
  rw [sum_const_zero, add_zero]
  exact sum_congr rfl fun x _ => dite_eq_left x.property

omit [Fintype K] in
/-- A uniform deficit bound over all extensions. Repeated centres are
discarded as points only once. -/
theorem tameGood_card_lower {M : K[X]} (hm : M.Monic) :
    Fintype.card E - M.natDegree ≤ Fintype.card {x : E // aeval x M ≠ 0} := by
  have hc := M.ncard_rootSet_le E
  have hset : M.rootSet E = {x : E | aeval x M = 0} := by
    ext x
    exact mem_rootSet_of_ne hm.ne_zero
  rw [hset, Set.ncard_ofPred, Nat.card_eq_fintype_card] at hc
  rw [Fintype.card_subtype_compl (fun x : E => aeval x M = 0)]
  exact Nat.sub_le_sub_left hc _

end Census

section Stride

variable {K : Type*} [Field K] [Finite K]

/-- A fixed even splitting stride, available for every modulus. -/
theorem tameEvenSplitStride (M : K[X]) (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ s : ℕ, 0 < s ∧ Even s ∧ ∀ _ : NeZero s,
      (M.map (algebraMap K (FiniteField.Extension K p s))).Splits := by
  let d := Module.finrank K M.SplittingField
  have hd : 0 < d := Module.finrank_pos
  refine ⟨d + d, Nat.add_pos_left hd _, ⟨d, rfl⟩, ?_⟩
  intro hs
  let F := FiniteField.Extension K p (d+d)
  have h : Module.finrank K M.SplittingField ∣ Module.finrank K F := by
    rw [show Module.finrank K F = d+d from FiniteField.finrank_extension K p (d+d)]
    exact dvd_add dvd_rfl dvd_rfl
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd h
  exact (SplittingField.splits M).of_algHom f

end Stride

end
end SuperPolyChar2.Part63
