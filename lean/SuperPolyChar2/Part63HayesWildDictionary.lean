import SuperPolyChar2.Part63NormFiber
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Exact multiplicity and infinity coordinates for split Hayes fibres

The Frobenius used here raises only coefficients.  The truncation variable
is fixed, including in the nilpotent layers.  All depths include zero.
-/

namespace SuperPolyChar2.Part63

open Polynomial Finset Part53HayesUnits
open scoped Classical
noncomputable section

section Digits

variable {K : Type*} [Field K] {k : ℕ}

/-- Coefficient coordinates on the entire nonreduced local factor. -/
def wildDigits (x : Trunc K k) (i : Fin (k+1)) : K :=
  (AdjoinRoot.mk_surjective x).choose.coeff i.val

theorem wildDigits_mk (P : K[X]) (i : Fin (k+1)) :
    wildDigits (AdjoinRoot.mk (powerMod k) P) i = P.coeff i.val := by
  have h := AdjoinRoot.mk_eq_mk.mp (AdjoinRoot.mk_surjective
    (AdjoinRoot.mk (powerMod k) P)).choose_spec
  exact sub_eq_zero.mp ((coeff_sub _ _ _).symm.trans
    (X_pow_dvd_iff.mp h i.val i.isLt))

theorem wildDigits_zero (x : Trunc K k) :
    wildDigits x 0 = constant k x := by
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [wildDigits_mk, constant_mk]
  rfl

theorem wildDigits_injective :
    Function.Injective (wildDigits (K := K) (k := k)) := by
  intro x y h
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨Q,rfl⟩ := AdjoinRoot.mk_surjective y
  apply AdjoinRoot.mk_eq_mk.mpr
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_sub, sub_eq_zero]
  simpa only [wildDigits_mk] using congrFun h ⟨i, hi⟩

theorem wildDigits_surjective :
    Function.Surjective (wildDigits (K := K) (k := k)) := by
  intro d
  refine ⟨AdjoinRoot.mk (powerMod k) (∑ i : Fin (k+1), monomial i.val (d i)), ?_⟩
  funext i
  rw [wildDigits_mk, finsetSum_coeff, sum_eq_single i]
  · exact coeff_monomial_same _ _
  · intro j _ hj
    exact coeff_monomial_of_ne _ (fun e => hj (Fin.ext e.symm))
  · simp

private theorem wild_unit (x : Trunc K k) (hx : constant k x ≠ 0) : IsUnit x := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [constant_mk] at hx
  have h : (C (P.coeff 0)⁻¹ * P).coeff 0 = 1 := by
    rw [coeff_C_mul, inv_mul_cancel₀ hx]
  have hm := mk_isUnit k h
  rw [map_mul, IsUnit.mul_iff] at hm
  exact hm.2

private theorem wild_exists_digits (a : K) (ha : a ≠ 0) (d : Fin k → K) :
    ∃ u : (Trunc K k)ˣ, constant k u.val = a ∧ ∀ i : Fin k,
      wildDigits u.val i.succ = d i := by
  let e : Fin (k+1) → K := Fin.cons a d
  obtain ⟨x,hx⟩ := wildDigits_surjective e
  have h0 : constant k x = a := by rw [← wildDigits_zero, hx]; exact Fin.cons_zero _ _
  let h := wild_unit x (h0 ▸ ha)
  refine ⟨h.unit, ?_, ?_⟩
  · rw [h.unit_spec, h0]
  · intro i
    rw [h.unit_spec, hx]
    exact Fin.cons_succ _ _ _

/-- No loss of the nonzero constant at finite centres. -/
def wildUnitEquiv (K : Type*) [Field K] (k : ℕ) :
    (Trunc K k)ˣ ≃ (Kˣ × (Fin k → K)) := by
  refine Equiv.ofBijective (fun x => (Units.map (constant k).toMonoidHom x,
    fun i : Fin k => wildDigits x.val i.succ)) ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨h₀,hd⟩ := Prod.mk.inj h
    apply Units.ext
    apply wildDigits_injective
    funext i
    refine Fin.cases ?_ (fun j => congrFun hd j) i
    rw [wildDigits_zero, wildDigits_zero]
    exact congrArg Units.val h₀
  · rintro ⟨a,d⟩
    obtain ⟨x,hx,hxd⟩ := wild_exists_digits a.val a.ne_zero d
    exact ⟨x, Prod.ext (Units.ext hx) (funext hxd)⟩

/-- At infinity the zeroth coefficient is prescribed, not a free unit. -/
def wildTopEquiv (K : Type*) [Field K] (k : ℕ) :
    oneUnits (K := K) k ≃ (Fin k → K) := by
  refine Equiv.ofBijective (fun x i => wildDigits x.val.val i.succ) ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    apply (wildUnitEquiv K k).injective
    apply Prod.ext
    · have hx : Units.map (constant k).toMonoidHom x.val = 1 := x.property
      have hy : Units.map (constant k).toMonoidHom y.val = 1 := y.property
      exact hx.trans hy.symm
    · exact h
  · intro d
    obtain ⟨x,hx,hxd⟩ := wild_exists_digits (1 : K) one_ne_zero d
    have hu : Units.map (constant k).toMonoidHom x = 1 := Units.ext hx
    exact ⟨⟨x,hu⟩, funext hxd⟩

theorem wild_top_card (K : Type*) [Field K] (k : ℕ) :
    Nat.card (oneUnits (K := K) k) = Nat.card K ^ k := by
  rw [Nat.card_congr (wildTopEquiv K k), Nat.card_fun, Nat.card_fin]

theorem wild_unit_card (K : Type*) [Field K] (k : ℕ) :
    Nat.card (Trunc K k)ˣ = (Nat.card K - 1) * Nat.card K ^ k := by
  rw [Nat.card_congr (wildUnitEquiv K k), Nat.card_prod, Nat.card_units, Nat.card_fun,
    Nat.card_fin]

theorem splitFiberBox_card {ι : Type*} [Fintype ι] (K : Type*) [Field K] [Fintype K]
    (m : ι → ℕ) (k : ℕ) :
    Nat.card (SplitFiberBox K m k) =
      (Fintype.card K)^k * ∏ i, (Fintype.card K - 1) * (Fintype.card K)^(m i) := by
  unfold SplitFiberBox
  rw [Nat.card_prod, Nat.card_pi, wild_top_card, mul_comm]
  simp only [wild_unit_card, Nat.card_eq_fintype_card (α := K)]

/-- Concrete finite structure for sums over split boxes; kept local by
the caller, so it does not conflict with a chosen CRT presentation. -/
@[instance_reducible] def splitBoxFintype {ι : Type*} [Fintype ι] (K : Type*) [Field K] [Fintype K]
    (m : ι → ℕ) (k : ℕ) : Fintype (SplitFiberBox K m k) := by
  letI : ∀ i, Fintype (Trunc K (m i))ˣ :=
    fun i => Fintype.ofEquiv _ (wildUnitEquiv K (m i)).symm
  letI : Fintype (oneUnits (K := K) k) := Fintype.ofEquiv _ (wildTopEquiv K k).symm
  unfold SplitFiberBox
  infer_instance

end Digits

section Descent

variable (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Finite E]
  [Algebra F E] {k : ℕ}

theorem wild_frob_mk (k : ℕ) (P : E[X]) :
    truncFiberFrob F E k (AdjoinRoot.mk (powerMod k) P) =
      AdjoinRoot.mk (powerMod k)
        (P.map (FiniteField.frobeniusAlgEquivOfAlgebraic F E).toRingHom) := by
  unfold truncFiberFrob
  rw [AdjoinRoot.coe_mapRingEquiv]
  unfold AdjoinRoot.map
  rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq,
    ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]
  rfl

theorem wild_frob_digit (x : Trunc E k) (i : Fin (k+1)) :
    wildDigits (truncFiberFrob F E k x) i =
      FiniteField.frobeniusAlgEquivOfAlgebraic F E (wildDigits x i) := by
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [wild_frob_mk, wildDigits_mk, coeff_map, wildDigits_mk]
  rfl

omit [Fintype F] [Finite E] in
theorem wild_incl_digit (x : Trunc F k) (i : Fin (k+1)) :
    wildDigits (truncFiberIncl F E k x) i = algebraMap F E (wildDigits x i) := by
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [truncFiberIncl_mk, wildDigits_mk, coeff_map, wildDigits_mk]

theorem wild_frob_period (x : Trunc E k) :
    (truncFiberFrob F E k)^[Module.finrank F E] x = x := by
  apply wildDigits_injective
  funext i
  have h (s : ℕ) : wildDigits ((truncFiberFrob F E k)^[s] x) i =
      (FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ s) (wildDigits x i) := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply', wild_frob_digit, ih, pow_succ']
      rfl
  rw [h, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F E, pow_orderOf_eq_one]
  rfl

/-- The full fixed ring is precisely the coefficientwise base extension.
This is valid through repeated roots, not just after reduction. -/
theorem wild_fixed_descent {x : Trunc E k} (hx : truncFiberFrob F E k x = x) :
    ∃ z : Trunc F k, truncFiberIncl F E k z = x := by
  have h (i : Fin (k+1)) : wildDigits x i ∈ Set.range (algebraMap F E) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro φ
    obtain ⟨j,rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E).2 φ
    rw [AlgEquiv.coe_pow]
    apply Function.iterate_fixed
    rw [← wild_frob_digit, hx]
  choose d hd using h
  obtain ⟨z,hz⟩ := wildDigits_surjective d
  refine ⟨z, wildDigits_injective ?_⟩
  funext i
  rw [wild_incl_digit, hz, hd i]


theorem wild_fixed_unit_descent {x : (Trunc E k)ˣ}
    (hx : Units.map (truncFiberFrob F E k).toMonoidHom x = x) :
    ∃ z : (Trunc F k)ˣ, Units.map (truncFiberIncl F E k).toMonoidHom z = x := by
  obtain ⟨z,hz⟩ := wild_fixed_descent F (x := x.val) (congrArg Units.val hx)
  have hn : constant k z ≠ 0 := by
    intro hc
    have h : constant k x.val ≠ 0 :=
      (Units.map (constant k).toMonoidHom x).ne_zero
    apply h
    rw [← hz, truncFiberIncl_constant, hc, map_zero]
  let h := wild_unit z hn
  refine ⟨h.unit, Units.ext ?_⟩
  change truncFiberIncl F E k h.unit.val = x.val
  rw [h.unit_spec, hz]

theorem wild_fixed_top_descent {x : oneUnits (K := E) k}
    (hx : Units.map (truncFiberFrob F E k).toMonoidHom x.val = x.val) :
    ∃ z : oneUnits (K := F) k, Units.map (truncFiberIncl F E k).toMonoidHom z.val = x.val := by
  obtain ⟨z,hz⟩ := wild_fixed_unit_descent F hx
  have hz₁ : constant k z.val = 1 := by
    apply (algebraMap F E).injective
    have h : truncFiberIncl F E k z.val = x.val.val := congrArg Units.val hz
    rw [map_one, ← truncFiberIncl_constant, h]
    exact congrArg Units.val
      (show Units.map (constant k).toMonoidHom x.val = 1 from x.property)
  have hu : Units.map (constant k).toMonoidHom z = 1 := Units.ext hz₁
  exact ⟨⟨z,hu⟩,hz⟩

/-- Necessity of norm one, obtained by telescoping the actual Lang equation. -/
theorem wild_lang_norm {u y : (Trunc E k)ˣ}
    (hy : Units.map (truncFiberFrob F E k).toMonoidHom y = u*y) :
    normFiberPrefix (truncFiberFrob F E k) u (Module.finrank F E) = 1 := by
  let σ := truncFiberFrob F E k
  have h (s : ℕ) : (normFiberPrefix σ u s * y).val = σ^[s] y.val := by
    induction s with
    | zero => simp [normFiberPrefix]
    | succ s ih =>
      rw [normFiberPrefix_succ, mul_assoc, ← hy, ← map_mul,
        Function.iterate_succ_apply', ← ih]
      rfl
  apply mul_right_cancel (b := y)
  rw [one_mul]
  apply Units.ext
  exact (h _).trans (wild_frob_period F y.val)

theorem wild_lang_quotient {u y w : (Trunc E k)ˣ}
    (hy : Units.map (truncFiberFrob F E k).toMonoidHom y = u*y)
    (hw : Units.map (truncFiberFrob F E k).toMonoidHom w = u*w) :
    Units.map (truncFiberFrob F E k).toMonoidHom (y⁻¹ * w) = y⁻¹ * w := by
  rw [map_mul, map_inv, hy, hw, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem wild_lang_norm_eq {a c y : (Trunc E k)ˣ}
    (hy : Units.map (truncFiberFrob F E k).toMonoidHom y = (a * c⁻¹)*y) :
    normFiberPrefix (truncFiberFrob F E k) a (Module.finrank F E) =
      normFiberPrefix (truncFiberFrob F E k) c (Module.finrank F E) := by
  have h := wild_lang_norm F hy
  change normFiberPrefixHom (truncFiberFrob F E k) _ (a * c⁻¹) = 1 at h
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  exact h

end Descent

section ExactSplit

variable {ι : Type*} (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Finite E]
  [Algebra F E] {m : ι → ℕ} {k : ℕ}

omit [Fintype F] [Finite E] in
def splitBoxIncl (E : Type*) [Field E] [Algebra F E] (m : ι → ℕ) (k : ℕ) :
    SplitFiberBox F m k →* SplitFiberBox E m k where
  toFun z := (fun i => Units.map (truncFiberIncl F E (m i)).toMonoidHom (z.1 i),
    ⟨_,truncFiberIncl_oneUnits F k z.2⟩)
  map_one' := Prod.ext (funext fun _ => map_one _) (Subtype.ext (map_one _))
  map_mul' _ _ := Prod.ext (funext fun _ => map_mul _ _ _) (Subtype.ext (map_mul _ _ _))

omit [Fintype F] [Finite E] in
theorem splitBoxIncl_injective (m : ι → ℕ) (k : ℕ) :
    Function.Injective (splitBoxIncl F E m k) := by
  intro z w h
  apply Prod.ext
  · funext i
    exact Units.map_injective (f := (truncFiberIncl F E (m i)).toMonoidHom)
      (truncFiberIncl_injective F (m i)) (congrArg (fun p => p.1 i) h)
  · exact Subtype.ext (Units.map_injective (f := (truncFiberIncl F E k).toMonoidHom)
      (truncFiberIncl_injective F k) (congrArg (fun p => p.2.val) h))

theorem splitSolution_eq_norm {a c y : SplitFiberBox E m k}
    (hy : splitFiberSolution F a c y) : splitFiberNorm F a = splitFiberNorm F c :=
  Prod.ext (funext fun i => wild_lang_norm_eq F (hy.1 i)) (wild_lang_norm_eq F hy.2)

/-- Every solution is a unique translation of one chosen solution by a
base-field box element.  Conversely all such translates solve the equation. -/
def splitSolutionEquiv {a c y : SplitFiberBox E m k} (hy : splitFiberSolution F a c y) :
    SplitFiberBox F m k ≃ {w // splitFiberSolution F a c w} := by
  let L (z : SplitFiberBox F m k) := y * splitBoxIncl F E m k z
  have hl (z : SplitFiberBox F m k) : splitFiberSolution F a c (L z) :=
    ⟨fun i => truncFiber_translate F (m i) (hy.1 i) (z.1 i),
      truncFiber_translate F k hy.2 z.2.val⟩
  refine Equiv.ofBijective (fun z => ⟨L z, hl z⟩) ⟨?_, ?_⟩
  · intro z w he
    apply splitBoxIncl_injective F (E := E)
    exact mul_left_cancel (a := y) (congrArg Subtype.val he)
  · rintro ⟨w,hw⟩
    choose z hz using fun i => wild_fixed_unit_descent F
      (wild_lang_quotient F (hy.1 i) (hw.1 i))
    obtain ⟨u,hu⟩ := wild_fixed_top_descent F (x := y.2⁻¹ * w.2)
      (wild_lang_quotient F hy.2 hw.2)
    have h : splitBoxIncl F E m k (z,u) = y⁻¹ * w :=
      Prod.ext (funext hz) (Subtype.ext hu)
    exact ⟨(z,u), Subtype.ext (show y * splitBoxIncl F E m k (z,u) = w by
      rw [h, mul_inv_cancel_left])⟩

theorem splitSolution_nonempty_iff (a c : SplitFiberBox E m k) :
    Nonempty {w // splitFiberSolution F a c w} ↔ splitFiberNorm F a = splitFiberNorm F c := by
  constructor
  · rintro ⟨⟨w,hw⟩⟩
    exact splitSolution_eq_norm F hw
  · intro h
    obtain ⟨f⟩ := splitFiber_embedding F h
    exact ⟨f 1⟩

/-- Exact multiplicity, zero off the norm fibre; repeated finite factors
and the prescribed infinity coefficient are both included. -/
theorem splitSolution_card (a c : SplitFiberBox E m k) :
    Nat.card {w // splitFiberSolution F a c w} =
    if splitFiberNorm F a = splitFiberNorm F c then Nat.card (SplitFiberBox F m k) else 0 := by
  split_ifs with h
  · obtain ⟨⟨y,hy⟩⟩ := (splitSolution_nonempty_iff F a c).mpr h
    exact Nat.card_congr (splitSolutionEquiv F hy).symm
  · have : IsEmpty {w // splitFiberSolution F a c w} :=
      not_nonempty_iff.mp (mt (splitSolution_nonempty_iff F a c).mp h)
    simp

theorem splitFiber_twist_exact {A : Type*} [Fintype (SplitFiberBox F m k)]
    [Fintype (SplitFiberBox E m k)] (U : Finset A) (f : A → SplitFiberBox E m k)
    (c : SplitFiberBox E m k) :
    Fintype.card (SplitFiberBox F m k) *
      (U.filter fun x => splitFiberNorm F (f x) = splitFiberNorm F c).card =
    ∑ x ∈ U, (univ.filter fun y => splitFiberSolution F (f x) c y).card := by
  rw [mul_comm, ← smul_eq_mul, ← sum_const, sum_filter]
  apply sum_congr rfl
  intro x _
  rw [← Fintype.card_subtype]
  simpa only [Nat.card_eq_fintype_card] using (splitSolution_card F (f x) c).symm

end ExactSplit

section Infinity

variable (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Finite E] [Algebra F E]

omit [Finite E] in
/-- The geometric linear label really is 1 − xZ in the top truncation,
including x = 0. -/
theorem wild_linear_label (k : ℕ) (x : E) :
    (reverseUnit k (monic_X_sub_C x)).val.val =
      AdjoinRoot.mk (powerMod k) (1 - C x * X) := by
  rw [reverseUnit_coe, reverse, natDegree_X_sub_C, reflect_sub, reflect_one_X,
    reflect_C, pow_one]

theorem wild_frob_linear (k : ℕ) (x : E) :
    Units.map (truncFiberFrob F E k).toMonoidHom (reverseUnit k (monic_X_sub_C x)).val =
      (reverseUnit k (monic_X_sub_C
        (FiniteField.frobeniusAlgEquivOfAlgebraic F E x))).val := by
  apply Units.ext
  change truncFiberFrob F E k (reverseUnit k (monic_X_sub_C x)).val.val = _
  rw [wild_linear_label, wild_frob_mk, wild_linear_label]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_C,
    Polynomial.map_X]
  rfl

theorem wild_frob_linear_iterate (k i : ℕ) (x : E) :
    (Units.map (truncFiberFrob F E k).toMonoidHom)^[i]
      (reverseUnit k (monic_X_sub_C x)).val =
      (reverseUnit k (monic_X_sub_C
        ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i) x))).val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, wild_frob_linear, pow_succ']
    rfl

/-- Exact infinity label of the relative norm, expressed in the same
conjugate product as the finite jets. -/
theorem wild_norm_linear (k : ℕ) (x : E) :
    (normFiberPrefix (truncFiberFrob F E k)
      (reverseUnit k (monic_X_sub_C x)).val (Module.finrank F E)).val =
      AdjoinRoot.mk (powerMod k)
        (∏ i ∈ range (Module.finrank F E), (X - C
          ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i) x))).reverse := by
  unfold normFiberPrefix
  generalize Module.finrank F E = r
  induction r with
  | zero =>
    rw [range_zero, prod_empty, prod_empty, reverse, natDegree_one, reflect_one,
      pow_zero, map_one]
    rfl
  | succ r ih =>
    rw [prod_range_succ, prod_range_succ, Units.val_mul, ih, wild_frob_linear_iterate,
      reverseUnit_coe, reverse_mul_of_domain, map_mul]

/-- Whenever the polynomial label is expressed over F, the infinity
norm is exactly its base-extended reversal. No ambient F₃ specialization. -/
theorem wild_norm_linear_descent (k : ℕ) (x : E) {P : F[X]} (hp : P.Monic)
    (he : P.map (algebraMap F E) =
      ∏ i ∈ range (Module.finrank F E), (X - C
        ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i) x))) :
    normFiberPrefix (truncFiberFrob F E k) (reverseUnit k (monic_X_sub_C x)).val
      (Module.finrank F E) =
      Units.map (truncFiberIncl F E k).toMonoidHom (reverseUnit k hp).val := by
  apply Units.ext
  rw [wild_norm_linear, ← he]
  change _ = truncFiberIncl F E k (reverseUnit k hp).val.val
  rw [reverseUnit_coe, truncFiberIncl_mk, reverse, hp.natDegree_map, reflect_map]
  rfl

end Infinity

section RelativeNorm

variable (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Finite E]
  [Algebra F E] {k : ℕ}

/-- The last factor wraps to the first, even when the relative degree is
zero in the base field. -/
theorem wild_norm_fixed (x : (Trunc E k)ˣ) :
    Units.map (truncFiberFrob F E k).toMonoidHom
      (normFiberPrefix (truncFiberFrob F E k) x (Module.finrank F E)) =
      normFiberPrefix (truncFiberFrob F E k) x (Module.finrank F E) := by
  let σ := truncFiberFrob F E k
  have h (r : ℕ) : ((Units.map σ.toMonoidHom)^[r] x).val = σ^[r] x.val := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      rfl
  have hσ : (Units.map σ.toMonoidHom)^[Module.finrank F E] x = x :=
    Units.ext ((h _).trans (wild_frob_period F x.val))
  apply mul_right_cancel (b := x)
  rw [← normFiberPrefix_succ]
  unfold normFiberPrefix
  rw [prod_range_succ, hσ]

/-- Descent of the genuine product of conjugates as a group homomorphism. -/
def wildUnitNormBase (E : Type*) [Field E] [Finite E] [Algebra F E] (k : ℕ) :
    (Trunc E k)ˣ →* (Trunc F k)ˣ := by
  let I := Units.map (truncFiberIncl F E k).toMonoidHom
  let N := normFiberPrefixHom (truncFiberFrob F E k) (Module.finrank F E)
  have h (x : (Trunc E k)ˣ) : ∃ z, I z = N x :=
    wild_fixed_unit_descent F (wild_norm_fixed F x)
  have hinj : Function.Injective I :=
    Units.map_injective (truncFiberIncl_injective F k)
  refine { toFun := fun x => (h x).choose
           map_one' := hinj ?_
           map_mul' := fun x y => hinj ?_ }
  · rw [(h 1).choose_spec, map_one, map_one]
  · rw [(h (x*y)).choose_spec, map_mul, map_mul, (h x).choose_spec, (h y).choose_spec]

theorem wildUnitNormBase_spec (x : (Trunc E k)ˣ) :
    Units.map (truncFiberIncl F E k).toMonoidHom (wildUnitNormBase F E k x) =
      normFiberPrefix (truncFiberFrob F E k) x (Module.finrank F E) :=
  (wild_fixed_unit_descent F (wild_norm_fixed F x)).choose_spec

theorem wildUnitNormBase_top (x : oneUnits (K := E) k) :
    wildUnitNormBase F E k x.val ∈ oneUnits (K := F) k := by
  have hc : constant k x.val.val = 1 := congrArg Units.val
    (show Units.map (constant k).toMonoidHom x.val = 1 from x.property)
  have h (r : ℕ) :
      constant k (normFiberPrefix (truncFiberFrob F E k) x.val r).val = 1 := by
    induction r with
    | zero => simp [normFiberPrefix]
    | succ r ih =>
      rw [normFiberPrefix_succ, Units.val_mul, map_mul, hc, mul_one]
      change constant k (truncFiberFrob F E k _) = 1
      rw [truncFiberFrob_constant, ih, map_one]
  have hi : truncFiberIncl F E k (wildUnitNormBase F E k x.val).val =
      (normFiberPrefix (truncFiberFrob F E k) x.val (Module.finrank F E)).val :=
    congrArg Units.val (wildUnitNormBase_spec F x.val)
  change Units.map (constant k).toMonoidHom (wildUnitNormBase F E k x.val) = 1
  apply Units.ext
  change constant k (wildUnitNormBase F E k x.val).val = 1
  apply (algebraMap F E).injective
  rw [map_one, ← truncFiberIncl_constant, hi, h]

def wildTopNormBase (E : Type*) [Field E] [Finite E] [Algebra F E] (k : ℕ) :
    oneUnits (K := E) k →* oneUnits (K := F) k where
  toFun x := ⟨_, wildUnitNormBase_top F x⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem wildTopNormBase_linear (k : ℕ) (x : E) {P : F[X]} (hp : P.Monic)
    (he : P.map (algebraMap F E) =
      ∏ i ∈ range (Module.finrank F E), (X - C
        ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i) x))) :
    wildTopNormBase F E k (reverseUnit k (monic_X_sub_C x)) = reverseUnit k hp := by
  apply Subtype.ext
  apply Units.map_injective (f := (truncFiberIncl F E k).toMonoidHom)
    (truncFiberIncl_injective F k)
  exact (wildUnitNormBase_spec F _).trans (wild_norm_linear_descent F k x hp he)

variable {ι : Type*} {m : ι → ℕ}

/-- The actual split label in the base field of a split tower.  This
does not identify that base with the original (possibly nonsplit) field. -/
def splitBoxNormBase (E : Type*) [Field E] [Finite E] [Algebra F E] (m : ι → ℕ) (k : ℕ) :
    SplitFiberBox E m k →* SplitFiberBox F m k where
  toFun x := (fun i => wildUnitNormBase F E (m i) (x.1 i), wildTopNormBase F E k x.2)
  map_one' := Prod.ext (funext fun _ => map_one _) (map_one _)
  map_mul' _ _ := Prod.ext (funext fun _ => map_mul _ _ _) (map_mul _ _ _)

theorem splitBoxNormBase_spec (x : SplitFiberBox E m k) :
    let y := splitBoxIncl F E m k (splitBoxNormBase F E m k x)
    (y.1, y.2.val) = splitFiberNorm F x :=
  Prod.ext (funext fun i => wildUnitNormBase_spec F (x.1 i)) (wildUnitNormBase_spec F x.2.val)

theorem splitBoxNormBase_eq_iff (x y : SplitFiberBox E m k) :
    splitBoxNormBase F E m k x = splitBoxNormBase F E m k y ↔
      splitFiberNorm F x = splitFiberNorm F y := by
  rw [← splitBoxNormBase_spec F x, ← splitBoxNormBase_spec F y]
  constructor
  · intro h
    rw [h]
  · intro h
    apply splitBoxIncl_injective F (E := E)
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (Subtype.ext h₂)

/-- Counting identity with the true descended labels, no norm
surjectivity or loss from treating a fibre as a mere lower bound. -/
theorem splitBoxNormBase_count {A : Type*} [Fintype ι] [Fintype (SplitFiberBox E m k)]
    (U : Finset A) (f : A → SplitFiberBox E m k) (c : SplitFiberBox E m k) :
    ((Fintype.card F)^k * ∏ i, (Fintype.card F - 1) * (Fintype.card F)^(m i)) *
      (U.filter fun x => splitBoxNormBase F E m k (f x) = splitBoxNormBase F E m k c).card =
    ∑ x ∈ U, (univ.filter fun y => splitFiberSolution F (f x) c y).card := by
  rw [← splitFiberBox_card, mul_comm, ← smul_eq_mul, ← sum_const, sum_filter]
  apply sum_congr rfl
  intro x _
  simp only [splitBoxNormBase_eq_iff]
  rw [← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card (α := {y // splitFiberSolution F (f x) c y}),
    splitSolution_card]
  split_ifs <;> rfl

end RelativeNorm

end
end SuperPolyChar2.Part63
