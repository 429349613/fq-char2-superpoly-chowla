import SuperPolyChar2.Part53HayesUnits
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# A norm-one Lang fibre over a truncated polynomial ring

We work directly with the finite cyclic weighted sum.  For the local
application the residue of that sum is nonzero for some constant input by
Dedekind independence of the distinct relative Frobenius maps.  No norm
surjectivity or general cohomology statement is assumed.
-/

namespace SuperPolyChar2.Part63

open Finset Polynomial Part53HayesUnits

noncomputable section

section Cyclic

variable {R : Type*} [CommRing R]

/-- Prefix product of the coefficient automorphism on a unit. -/
def normFiberPrefix (σ : R ≃+* R) (u : Rˣ) (i : ℕ) : Rˣ :=
  ∏ j ∈ range i, (Units.map σ.toMonoidHom)^[j] u

/-- The linear Hilbert-90 sum, before choosing a nonvanishing input. -/
def normFiberSum (σ : R ≃+* R) (u : Rˣ) (r : ℕ) (c : R) : R :=
  ∑ i ∈ range r, ((normFiberPrefix σ u i)⁻¹ : Rˣ).val * σ^[i] c

theorem normFiberPrefix_succ (σ : R ≃+* R) (u : Rˣ) (i : ℕ) :
    normFiberPrefix σ u (i+1) = Units.map σ.toMonoidHom (normFiberPrefix σ u i) * u := by
  unfold normFiberPrefix
  rw [prod_range_succ', map_prod]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]

/-- Only the chosen input has to return after r steps.  This form works
on rings with nilpotents and also when r vanishes in the base field. -/
theorem normFiberSum_eigen_of_fixed (σ : R ≃+* R) (u : Rˣ) (r : ℕ) (c : R)
    (hN : normFiberPrefix σ u r = 1) (hc : σ^[r] c = c) :
    σ (normFiberSum σ u r c) = u.val * normFiberSum σ u r c := by
  let a (i : ℕ) := ((normFiberPrefix σ u i)⁻¹ : Rˣ).val * σ^[i] c
  have hs (i : ℕ) : σ (a i) = u.val * a (i+1) := by
    have h : Units.map σ.toMonoidHom (normFiberPrefix σ u i)⁻¹ =
        u * (normFiberPrefix σ u (i+1))⁻¹ := by
      rw [normFiberPrefix_succ, mul_inv_rev, mul_inv_cancel_left, map_inv]
    have he := congrArg Units.val h
    change σ ((normFiberPrefix σ u i)⁻¹ : Rˣ).val =
      u.val * ((normFiberPrefix σ u (i+1))⁻¹ : Rˣ).val at he
    unfold a
    rw [map_mul, he, mul_assoc, Function.iterate_succ_apply']
  have ht : a r = a 0 := by simp [a, hN, hc, show normFiberPrefix σ u 0 = 1 by
    simp [normFiberPrefix]]
  have hsum : (∑ i ∈ range r, a (i+1)) = ∑ i ∈ range r, a i := by
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib, sum_range_sub, ht, sub_self]
  change σ (∑ i ∈ range r, a i) = u.val * ∑ i ∈ range r, a i
  rw [map_sum]
  simp_rw [hs]
  rw [← mul_sum, hsum]

/-- Cyclic specialization with period r on the whole coefficient ring. -/
theorem normFiberSum_eigen (σ : R ≃+* R) (u : Rˣ) (r : ℕ)
    (hσ : σ^[r] = id) (hN : normFiberPrefix σ u r = 1) (c : R) :
    σ (normFiberSum σ u r c) = u.val * normFiberSum σ u r c :=
  normFiberSum_eigen_of_fixed σ u r c hN (congrFun hσ c)

/-- Prefix products form a homomorphism in the input unit. -/
def normFiberPrefixHom (σ : R ≃+* R) (r : ℕ) : Rˣ →* Rˣ where
  toFun u := normFiberPrefix σ u r
  map_one' := by
    induction r with
    | zero => simp [normFiberPrefix]
    | succ r ih => rw [normFiberPrefix_succ, ih, map_one, mul_one]
  map_mul' := by
    intro u v
    induction r with
    | zero => simp [normFiberPrefix]
    | succ r ih =>
      rw [normFiberPrefix_succ, normFiberPrefix_succ σ u, normFiberPrefix_succ σ v,
        ih, map_mul, mul_mul_mul_comm]

theorem normFiberPrefix_quotient (σ : R ≃+* R) {u v : Rˣ} {r : ℕ}
    (h : normFiberPrefix σ u r = normFiberPrefix σ v r) :
    normFiberPrefix σ (u * v⁻¹) r = 1 := by
  change normFiberPrefixHom σ r (u * v⁻¹) = 1
  change normFiberPrefixHom σ r u = normFiberPrefixHom σ r v at h
  rw [map_mul, map_inv, h, mul_inv_cancel]

end Cyclic

section Local

variable (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Finite E]
  [Algebra F E]

/-- Frobenius acting on the coefficients, not on the truncated variable. -/
def truncFiberFrob (E : Type*) [Field E] [Finite E] [Algebra F E] (k : ℕ) :
    Trunc E k ≃+* Trunc E k :=
  AdjoinRoot.mapRingEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic F E).toRingEquiv
    (powerMod (K := E) k) (powerMod (K := E) k) (by simp [powerMod])

theorem truncFiberFrob_of (k : ℕ) (x : E) :
    truncFiberFrob F E k (AdjoinRoot.of (powerMod k) x) =
      AdjoinRoot.of (powerMod k) (FiniteField.frobeniusAlgEquivOfAlgebraic F E x) := by
  unfold truncFiberFrob
  rw [AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_of]
  rfl

theorem truncFiberFrob_iterate_of (k i : ℕ) (x : E) :
    (truncFiberFrob F E k)^[i] (AdjoinRoot.of (powerMod k) x) =
      AdjoinRoot.of (powerMod k) ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i) x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, truncFiberFrob_of, pow_succ']
    rfl

theorem truncFiberFrob_constant (k : ℕ) (x : Trunc E k) :
    constant k (truncFiberFrob F E k x) =
      FiniteField.frobeniusAlgEquivOfAlgebraic F E (constant k x) := by
  have h : (constant k).comp (truncFiberFrob F E k).toRingHom =
      (FiniteField.frobeniusAlgEquivOfAlgebraic F E).toRingHom.comp (constant k) := by
    apply AdjoinRoot.ringHom_ext
    · ext t
      simp [constant, truncFiberFrob, AdjoinRoot.lift_of]
    · simp [constant, truncFiberFrob, AdjoinRoot.lift_root]
  exact DFunLike.congr_fun h x

private theorem truncFiber_unit {K : Type*} [Field K] (k : ℕ)
    (x : Trunc K k) (hx : constant k x ≠ 0) : IsUnit x := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [constant_mk] at hx
  have h : (C (P.coeff 0)⁻¹ * P).coeff 0 = 1 := by
    rw [coeff_C_mul, inv_mul_cancel₀ hx]
  have hm := mk_isUnit k h
  rw [map_mul, IsUnit.mul_iff] at hm
  exact hm.2

/-- The constant term is nonzero for some constant input: the residue
functional is a linear combination of distinct Frobenius powers with
coefficient 1 at the identity.  No division by the extension degree. -/
theorem normFiberSum_residue_nonzero (k : ℕ) (u : (Trunc E k)ˣ) :
    ∃ t : E, constant k (normFiberSum (truncFiberFrob F E k) u
      (Module.finrank F E) (AdjoinRoot.of (powerMod k) t)) ≠ 0 := by
  let r := Module.finrank F E
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  let χ (i : Fin r) : E →* E := (φ ^ i.val).toRingEquiv.toMonoidHom
  have hχ : Function.Injective χ := by
    intro i j hij
    apply (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E).injective
    exact DFunLike.ext _ _ (fun x => DFunLike.congr_fun hij x)
  have hli : LinearIndependent E (fun i : Fin r => (χ i : E → E)) :=
    (linearIndependent_monoidHom E E).comp χ hχ
  let b (i : Fin r) := constant k ((normFiberPrefix (truncFiberFrob F E k) u i.val)⁻¹ :
    (Trunc E k)ˣ).val
  by_contra! h
  have heq : (∑ i : Fin r, b i • (χ i : E → E)) = 0 := by
    funext t
    have ht := h t
    rw [normFiberSum, sum_range, map_sum] at ht
    simp_rw [map_mul, truncFiberFrob_iterate_of, constant, AdjoinRoot.lift_of] at ht
    rw [Finset.sum_apply t univ (fun i : Fin r => b i • (χ i : E → E))]
    exact ht
  let i₀ : Fin r := ⟨0, Module.finrank_pos⟩
  have hz := linearIndependent_iff'.mp hli univ b heq i₀ (mem_univ i₀)
  have ho : b i₀ = 1 := by simp [b, i₀, normFiberPrefix]
  exact one_ne_zero (ho.symm.trans hz)

/-- Explicit Hilbert-90 solution in every finite truncated factor, including
the field case k = 0.  The only constraint on the unit is its actual
relative norm-one equation. -/
theorem truncFiber_exists (k : ℕ) (u : (Trunc E k)ˣ)
    (hN : normFiberPrefix (truncFiberFrob F E k) u (Module.finrank F E) = 1) :
    ∃ y : (Trunc E k)ˣ, Units.map (truncFiberFrob F E k).toMonoidHom y = u * y := by
  obtain ⟨t, ht⟩ := normFiberSum_residue_nonzero F k u
  let c := AdjoinRoot.of (powerMod k) t
  have hc : (truncFiberFrob F E k)^[Module.finrank F E] c = c := by
    unfold c
    rw [truncFiberFrob_iterate_of, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F E,
      pow_orderOf_eq_one]
    rfl
  have hy := truncFiber_unit k _ ht
  refine ⟨hy.unit, Units.ext ?_⟩
  change truncFiberFrob F E k hy.unit.val = u.val * hy.unit.val
  rw [hy.unit_spec]
  exact normFiberSum_eigen_of_fixed _ u _ c hN hc

/-- The constant-one subgroup also has a norm-one solution: normalize
an arbitrary unit solution by its fixed constant term. -/
theorem topFiber_exists (k : ℕ) (u : oneUnits (K := E) k)
    (hN : normFiberPrefix (truncFiberFrob F E k) u.val (Module.finrank F E) = 1) :
    ∃ y : oneUnits (K := E) k,
      Units.map (truncFiberFrob F E k).toMonoidHom y.val = u.val * y.val := by
  obtain ⟨y, hy⟩ := truncFiber_exists F k u.val hN
  let a : Eˣ := Units.map (constant k).toMonoidHom y
  have hu : constant k u.val.val = 1 := congrArg Units.val
    (show Units.map (constant k).toMonoidHom u.val = 1 from u.property)
  have ha : FiniteField.frobeniusAlgEquivOfAlgebraic F E a.val = a.val := by
    change FiniteField.frobeniusAlgEquivOfAlgebraic F E (constant k y.val) = constant k y.val
    rw [← truncFiberFrob_constant, show truncFiberFrob F E k y.val = u.val.val * y.val from
      congrArg Units.val hy, map_mul, hu, one_mul]
  let z : (Trunc E k)ˣ := Units.map (AdjoinRoot.of (powerMod k)).toMonoidHom a
  have hz : Units.map (truncFiberFrob F E k).toMonoidHom z = z := by
    apply Units.ext
    change truncFiberFrob F E k (AdjoinRoot.of (powerMod k) a.val) =
      AdjoinRoot.of (powerMod k) a.val
    rw [truncFiberFrob_of, ha]
  have hz0 : Units.map (constant k).toMonoidHom z = a := by
    apply Units.ext
    change constant k (AdjoinRoot.of (powerMod k) a.val) = a.val
    unfold constant
    rw [AdjoinRoot.lift_of]
    rfl
  have hw : y * z⁻¹ ∈ oneUnits (K := E) k := by
    change Units.map (constant k).toMonoidHom (y * z⁻¹) = 1
    rw [map_mul, map_inv, hz0]
    exact mul_inv_cancel a
  refine ⟨⟨y * z⁻¹, hw⟩, ?_⟩
  change Units.map (truncFiberFrob F E k).toMonoidHom (y * z⁻¹) = u.val * (y * z⁻¹)
  rw [map_mul, map_inv, hy, hz, mul_assoc]

/-- Coefficientwise extension of a base-field truncated factor. -/
def truncFiberIncl (E : Type*) [Field E] [Algebra F E] (k : ℕ) :
    Trunc F k →+* Trunc E k :=
  AdjoinRoot.map (algebraMap F E) (powerMod k) (powerMod k) (by simp [powerMod])

omit [Fintype F] [Finite E] in
theorem truncFiberIncl_mk (k : ℕ) (P : F[X]) :
    truncFiberIncl F E k (AdjoinRoot.mk (powerMod k) P) =
      AdjoinRoot.mk (powerMod k) (P.map (algebraMap F E)) := by
  unfold truncFiberIncl AdjoinRoot.map
  rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq,
    ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]

omit [Fintype F] [Finite E] in
theorem truncFiberIncl_injective (k : ℕ) :
    Function.Injective (truncFiberIncl F E k) := by
  intro x y h
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective y
  rw [truncFiberIncl_mk, truncFiberIncl_mk, AdjoinRoot.mk_eq_mk, ← Polynomial.map_sub] at h
  rw [AdjoinRoot.mk_eq_mk, ← Polynomial.map_dvd_map' (algebraMap F E)]
  simpa only [powerMod, Polynomial.map_pow, Polynomial.map_X] using h

omit [Fintype F] [Finite E] in
theorem truncFiberIncl_constant (k : ℕ) (x : Trunc F k) :
    constant k (truncFiberIncl F E k x) = algebraMap F E (constant k x) := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [truncFiberIncl_mk, constant_mk, constant_mk, coeff_map]

theorem truncFiberIncl_fixed (k : ℕ) (x : Trunc F k) :
    truncFiberFrob F E k (truncFiberIncl F E k x) = truncFiberIncl F E k x := by
  have h : (truncFiberFrob F E k).toRingHom.comp (truncFiberIncl F E k) =
      truncFiberIncl F E k := by
    apply AdjoinRoot.ringHom_ext
    · ext t
      simp only [RingHom.comp_apply, truncFiberIncl, AdjoinRoot.map_of]
      change truncFiberFrob F E k (AdjoinRoot.of (powerMod k) (algebraMap F E t)) = _
      rw [truncFiberFrob_of, AlgEquiv.commutes]
    · simp [truncFiberIncl, truncFiberFrob]
  exact DFunLike.congr_fun h x

omit [Fintype F] [Finite E] in
theorem truncFiberIncl_oneUnits (k : ℕ) (x : oneUnits (K := F) k) :
    Units.map (truncFiberIncl F E k).toMonoidHom x.val ∈ oneUnits (K := E) k := by
  have hx : constant k x.val.val = 1 := congrArg Units.val
    (show Units.map (constant k).toMonoidHom x.val = 1 from x.property)
  change Units.map (constant k).toMonoidHom
    (Units.map (truncFiberIncl F E k).toMonoidHom x.val) = 1
  apply Units.ext
  change constant k (truncFiberIncl F E k x.val.val) = 1
  rw [truncFiberIncl_constant, hx, map_one]

/-- Multiplying a solution by a base-field unit preserves the equation. -/
theorem truncFiber_translate (k : ℕ) {u y : (Trunc E k)ˣ}
    (hy : Units.map (truncFiberFrob F E k).toMonoidHom y = u * y)
    (z : (Trunc F k)ˣ) :
    Units.map (truncFiberFrob F E k).toMonoidHom
      (y * Units.map (truncFiberIncl F E k).toMonoidHom z) =
      u * (y * Units.map (truncFiberIncl F E k).toMonoidHom z) := by
  have hz : Units.map (truncFiberFrob F E k).toMonoidHom
      (Units.map (truncFiberIncl F E k).toMonoidHom z) =
      Units.map (truncFiberIncl F E k).toMonoidHom z :=
    Units.ext (truncFiberIncl_fixed F k z.val)
  rw [map_mul, hy, hz, mul_assoc]

end Local

section Split

open scoped Classical

variable {ι : Type*}

/-- One local unit for every distinct finite centre and a normalized unit
at infinity.  A centre of multiplicity e contributes depth m = e - 1. -/
abbrev SplitFiberBox (K : Type*) [Field K] (m : ι → ℕ) (k : ℕ) :=
  ((i : ι) → (Trunc K (m i))ˣ) × oneUnits (K := K) k

variable (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Finite E]
  [Algebra F E] {m : ι → ℕ} {k : ℕ}

/-- Compare the norm labels directly in the extension ring.  No choice
of an inverse of an absolute or relative norm map is involved. -/
def splitFiberNorm (a : SplitFiberBox E m k) :
    ((i : ι) → (Trunc E (m i))ˣ) × (Trunc E k)ˣ :=
  (fun i => normFiberPrefix (truncFiberFrob F E (m i)) (a.1 i) (Module.finrank F E),
    normFiberPrefix (truncFiberFrob F E k) a.2.val (Module.finrank F E))

/-- Lang equation, twisted by the ratio of two genuine labels. -/
def splitFiberSolution (a c y : SplitFiberBox E m k) : Prop :=
  (∀ i, Units.map (truncFiberFrob F E (m i)).toMonoidHom (y.1 i) =
    (a.1 i * (c.1 i)⁻¹) * y.1 i) ∧
    Units.map (truncFiberFrob F E k).toMonoidHom y.2.val =
      (a.2.val * c.2.val⁻¹) * y.2.val

/-- Transport a point of the norm fibre to a full set of distinct twisted
Lang solutions by translating one explicit solution by base-field units. -/
theorem splitFiber_embedding {a c : SplitFiberBox E m k}
    (h : splitFiberNorm F a = splitFiberNorm F c) :
    Nonempty (SplitFiberBox F m k ↪ {y // splitFiberSolution F a c y}) := by
  have hf (i : ι) : normFiberPrefix (truncFiberFrob F E (m i))
      (a.1 i * (c.1 i)⁻¹) (Module.finrank F E) = 1 :=
    normFiberPrefix_quotient _ (congrArg (fun p => p.1 i) h)
  have ht : normFiberPrefix (truncFiberFrob F E k) (a.2.val * c.2.val⁻¹)
      (Module.finrank F E) = 1 :=
    normFiberPrefix_quotient _ (congrArg Prod.snd h)
  choose yf hyf using fun i => truncFiber_exists F (m i) _ (hf i)
  obtain ⟨yt, hyt⟩ := topFiber_exists F k (a.2 * c.2⁻¹) ht
  let L (z : SplitFiberBox F m k) : SplitFiberBox E m k :=
    (fun i => yf i * Units.map (truncFiberIncl F E (m i)).toMonoidHom (z.1 i),
      yt * ⟨_, truncFiberIncl_oneUnits F k z.2⟩)
  have hl (z : SplitFiberBox F m k) : splitFiberSolution F a c (L z) :=
    ⟨fun i => truncFiber_translate F (m i) (hyf i) (z.1 i),
      truncFiber_translate F k hyt z.2.val⟩
  refine ⟨⟨fun z => ⟨L z, hl z⟩, ?_⟩⟩
  intro z w he
  have hh : L z = L w := congrArg Subtype.val he
  apply Prod.ext
  · funext i
    apply Units.map_injective (f := (truncFiberIncl F E (m i)).toMonoidHom)
      (truncFiberIncl_injective F (m i))
    exact mul_left_cancel (a := yf i) (congrArg (fun p => p.1 i) hh)
  · apply Subtype.ext
    apply Units.map_injective (f := (truncFiberIncl F E k).toMonoidHom)
      (truncFiberIncl_injective F k)
    exact mul_left_cancel (a := yt.val) (congrArg (fun p => p.2.val) hh)

variable {X : Type*} [Fintype (SplitFiberBox F m k)] [Fintype (SplitFiberBox E m k)]

/-- The exact multiplicity needed to use a split-tower point upper bound.
The outer set can be any finite set of good points. -/
theorem splitFiber_twist_bound (U : Finset X) (A : X → SplitFiberBox E m k)
    (c : SplitFiberBox E m k) :
    Fintype.card (SplitFiberBox F m k) *
      (U.filter fun x => splitFiberNorm F (A x) = splitFiberNorm F c).card ≤
    ∑ x ∈ U, (univ.filter fun y => splitFiberSolution F (A x) c y).card := by
  let J := Fintype.card (SplitFiberBox F m k)
  calc
    _ = ∑ x ∈ U, if splitFiberNorm F (A x) = splitFiberNorm F c then J else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun x _ => ?_
      split_ifs with h
      · obtain ⟨f⟩ := splitFiber_embedding F h
        rw [← Fintype.card_subtype]
        exact Fintype.card_le_of_injective f f.injective
      · exact Nat.zero_le _

/-- Use only a twist supplied by a point in the desired fibre. Empty
fibres cost nothing; no surjectivity of the labelling map is required. -/
theorem splitFiber_class_bound {H : Type*} (U : Finset X) (A : X → SplitFiberBox E m k)
    (label : X → H) (hlabel : ∀ x ∈ U, ∀ y ∈ U, label x = label y →
      splitFiberNorm F (A x) = splitFiberNorm F (A y))
    {B : ℕ} (hcount : ∀ z ∈ U,
      (∑ x ∈ U, (univ.filter fun y => splitFiberSolution F (A x) (A z) y).card) ≤ B)
    (h : H) :
    Fintype.card (SplitFiberBox F m k) * (U.filter fun x => label x = h).card ≤ B := by
  by_cases hex : (U.filter fun x => label x = h).Nonempty
  · obtain ⟨z, hz⟩ := hex
    obtain ⟨hzU, hzh⟩ := mem_filter.mp hz
    refine le_trans ?_ ((splitFiber_twist_bound F U A (A z)).trans (hcount z hzU))
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    obtain ⟨hxU, hxh⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxU, hlabel x hxU z hzU (hxh.trans hzh.symm)⟩
  · rw [not_nonempty_iff_eq_empty.mp hex, card_empty, mul_zero]
    exact Nat.zero_le _

end Split

end
end SuperPolyChar2.Part63
