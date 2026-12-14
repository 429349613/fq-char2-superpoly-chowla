import SuperPolyChar2.Part63HayesWildDictionary

/-!
# Transitivity of the actual Hayes norm at infinity

The norm acts on coefficient Frobenius and fixes the truncation variable.
The proofs work through nonreduced layers and do not divide by an extension degree.
-/

namespace SuperPolyChar2.Part63

open Polynomial Finset Part53HayesUnits
open scoped Classical
noncomputable section

private def towerUnitIncl (F E : Type*) [Field F] [Field E] [Algebra F E] (k : ℕ) :
    (Trunc F k)ˣ →* (Trunc E k)ˣ :=
  Units.map (truncFiberIncl F E k).toMonoidHom

private def towerUnitFrob (F E : Type*) [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] (k : ℕ) : (Trunc E k)ˣ →* (Trunc E k)ˣ :=
  Units.map (truncFiberFrob F E k).toMonoidHom

private theorem towerUnitFrob_iterate_val (F E : Type*) [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] (k i : ℕ) (x : (Trunc E k)ˣ) :
    ((towerUnitFrob F E k)^[i] x).val = (truncFiberFrob F E k)^[i] x.val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

private theorem towerFrob_iterate_digit (F E : Type*) [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] (k n : ℕ) (x : Trunc E k) (i : Fin (k+1)) :
    wildDigits ((truncFiberFrob F E k)^[n] x) i = (wildDigits x i) ^ Fintype.card F ^ n := by
  have h (s : ℕ) : wildDigits ((truncFiberFrob F E k)^[s] x) i =
      (FiniteField.frobeniusAlgEquivOfAlgebraic F E)^[s] (wildDigits x i) := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', wild_frob_digit, ih]
  rw [h, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

private theorem towerIterate_map_prod {G ι : Type*} [CommMonoid G] (f : G →* G)
    (n : ℕ) (s : Finset ι) (a : ι → G) :
    f^[n] (∏ i ∈ s, a i) = ∏ i ∈ s, f^[n] (a i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_prod]
    simp_rw [Function.iterate_succ_apply']

private theorem towerBlockProd {G : Type*} [CommMonoid G] (g : ℕ → G) (s r : ℕ) :
    (∏ j ∈ range r, ∏ i ∈ range s, g (i + s*j)) = ∏ i ∈ range (s*r), g i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prod_range_succ, ih, Nat.mul_succ, prod_range_add]
    exact congrArg (fun u => (∏ i ∈ range (s*r), g i) * u)
      (prod_congr rfl fun i _ => congrArg g (Nat.add_comm i (s*r)))

section Tower

variable (K F E : Type*) [Field K] [Field F] [Field E] [Fintype K] [Fintype F]
  [Finite E] [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]

omit [Fintype K] [Fintype F] [Finite E] in
theorem truncFiberIncl_tower (k : ℕ) :
    (truncFiberIncl F E k).comp (truncFiberIncl K F k) = truncFiberIncl K E k := by
  apply RingHom.ext
  intro x
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [RingHom.comp_apply, truncFiberIncl_mk, truncFiberIncl_mk, truncFiberIncl_mk,
    Polynomial.map_map, ← IsScalarTower.algebraMap_eq K F E]

omit [Fintype K] [Fintype F] [Finite E] in
private theorem towerUnitIncl_apply (k : ℕ) (x : (Trunc K k)ˣ) :
    towerUnitIncl F E k (towerUnitIncl K F k x) = towerUnitIncl K E k x := by
  apply Units.ext
  change truncFiberIncl F E k (truncFiberIncl K F k x.val) = truncFiberIncl K E k x.val
  exact DFunLike.congr_fun (truncFiberIncl_tower K F E k) x.val

omit [IsScalarTower K F E] in
private theorem towerFrob_incl_iterate (k n : ℕ) (x : (Trunc F k)ˣ) :
    towerUnitIncl F E k ((towerUnitFrob K F k)^[n] x) =
      (towerUnitFrob K E k)^[n] (towerUnitIncl F E k x) := by
  apply Units.ext
  change truncFiberIncl F E k ((towerUnitFrob K F k)^[n] x).val =
    ((towerUnitFrob K E k)^[n] (towerUnitIncl F E k x)).val
  rw [towerUnitFrob_iterate_val, towerUnitFrob_iterate_val]
  apply wildDigits_injective
  funext i
  change wildDigits (truncFiberIncl F E k ((truncFiberFrob K F k)^[n] x.val)) i =
    wildDigits ((truncFiberFrob K E k)^[n] (truncFiberIncl F E k x.val)) i
  rw [wild_incl_digit, towerFrob_iterate_digit, towerFrob_iterate_digit, wild_incl_digit,
    map_pow]

omit [IsScalarTower K F E] in
private theorem towerUnitFrob_step (k : ℕ) (x : (Trunc E k)ˣ) :
    (towerUnitFrob K E k)^[Module.finrank K F] x = towerUnitFrob F E k x := by
  apply Units.ext
  rw [towerUnitFrob_iterate_val]
  apply wildDigits_injective
  funext i
  change wildDigits ((truncFiberFrob K E k)^[Module.finrank K F] x.val) i =
    wildDigits (truncFiberFrob F E k x.val) i
  rw [towerFrob_iterate_digit, wild_frob_digit]
  change (wildDigits x.val i) ^ Fintype.card K ^ Module.finrank K F =
    (wildDigits x.val i) ^ Fintype.card F
  rw [← Module.card_eq_pow_finrank (K := K)]

omit [IsScalarTower K F E] in
private theorem towerUnitFrob_steps (k j : ℕ) (x : (Trunc E k)ˣ) :
    (towerUnitFrob F E k)^[j] x =
      (towerUnitFrob K E k)^[Module.finrank K F * j] x := by
  rw [Function.iterate_mul, funext (towerUnitFrob_step K F E k)]

/-- Transitivity of the descended norm in the full nonreduced group. -/
theorem wildUnitNormBase_tower (k : ℕ) (x : (Trunc E k)ˣ) :
    wildUnitNormBase K F k (wildUnitNormBase F E k x) = wildUnitNormBase K E k x := by
  let s := Module.finrank K F
  let d := Module.finrank F E
  let y := wildUnitNormBase F E k x
  apply Units.map_injective (f := (truncFiberIncl K E k).toMonoidHom)
    (truncFiberIncl_injective K k)
  change towerUnitIncl K E k (wildUnitNormBase K F k y) =
    towerUnitIncl K E k (wildUnitNormBase K E k x)
  have h₁ : towerUnitIncl K F k (wildUnitNormBase K F k y) =
      normFiberPrefix (truncFiberFrob K F k) y s := wildUnitNormBase_spec K y
  have h₂ : towerUnitIncl F E k y = normFiberPrefix (truncFiberFrob F E k) x d :=
    wildUnitNormBase_spec F x
  have h₃ : towerUnitIncl K E k (wildUnitNormBase K E k x) =
      normFiberPrefix (truncFiberFrob K E k) x (s*d) := by
    rw [show s*d = Module.finrank K E from Module.finrank_mul_finrank K F E]
    exact wildUnitNormBase_spec K x
  rw [h₃, ← towerUnitIncl_apply K F E k, h₁, normFiberPrefix, map_prod]
  change (∏ i ∈ range s, towerUnitIncl F E k ((towerUnitFrob K F k)^[i] y)) =
    normFiberPrefix (truncFiberFrob K E k) x (s*d)
  simp_rw [towerFrob_incl_iterate K F E, h₂]
  change (∏ i ∈ range s, (towerUnitFrob K E k)^[i] (∏ j ∈ range d,
      (towerUnitFrob F E k)^[j] x)) = ∏ i ∈ range (s*d), (towerUnitFrob K E k)^[i] x
  simp_rw [towerIterate_map_prod, towerUnitFrob_steps K F E, ← Function.iterate_add_apply]
  rw [Finset.prod_comm]
  exact towerBlockProd (fun i => (towerUnitFrob K E k)^[i] x) s d

/-- The normalized infinity coordinate of the absolute ray norm is the
composition of the two genuine relative norms. -/
theorem wildTopNormBase_tower (k : ℕ) (x : oneUnits (K := E) k) :
    wildTopNormBase K F k (wildTopNormBase F E k x) = wildTopNormBase K E k x :=
  Subtype.ext (wildUnitNormBase_tower K F E k x.val)

theorem wildTopNormBase_comp (k : ℕ) :
    (wildTopNormBase K F k).comp (wildTopNormBase F E k) = wildTopNormBase K E k :=
  MonoidHom.ext (wildTopNormBase_tower K F E k)

end Tower

section Polynomial

variable (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Finite E] [Algebra F E]

private theorem wildFrob_iterate_mk_top (k r : ℕ) (P : E[X]) :
    (truncFiberFrob F E k)^[r] (AdjoinRoot.mk (powerMod k) P) =
      AdjoinRoot.mk (powerMod k)
        (P.map ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ r).toRingEquiv.toRingHom)) := by
  induction r with
  | zero =>
    change _ = AdjoinRoot.mk (powerMod k) (P.map (RingHom.id E))
    rw [Polynomial.map_id]
    rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, wild_frob_mk, Polynomial.map_map, pow_succ']
    rfl

private theorem reverse_map_monic_top {A B : Type*} [Field A] [Field B] (f : A →+* B)
    {P : A[X]} (hp : P.Monic) : (P.map f).reverse = P.reverse.map f := by
  rw [reverse, hp.natDegree_map, reflect_map]
  rfl

private theorem wildFrob_reverse (k i : ℕ) {P : E[X]} (hp : P.Monic) :
    ((towerUnitFrob F E k)^[i] (reverseUnit k hp).val).val =
      AdjoinRoot.mk (powerMod k)
        (P.map ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i).toRingEquiv.toRingHom)).reverse := by
  rw [towerUnitFrob_iterate_val, reverseUnit_coe, wildFrob_iterate_mk_top,
    reverse_map_monic_top _ hp]

/-- Reversal converts any polynomial norm product to the true truncated
unit norm, not just the linear factors indexing individual points. -/
theorem wild_norm_reverse (k r : ℕ) {P : E[X]} (hp : P.Monic) :
    (normFiberPrefix (truncFiberFrob F E k) (reverseUnit k hp).val r).val =
      AdjoinRoot.mk (powerMod k)
        (∏ i ∈ range r,
          P.map ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i).toRingEquiv.toRingHom)).reverse := by
  unfold normFiberPrefix
  induction r with
  | zero =>
    rw [range_zero, prod_empty, prod_empty, reverse, natDegree_one, reflect_one,
      pow_zero, map_one]
    rfl
  | succ r ih =>
    rw [prod_range_succ, prod_range_succ, Units.val_mul, ih,
      show (((Units.map (truncFiberFrob F E k).toMonoidHom)^[r] (reverseUnit k hp).val)).val
          = _ from wildFrob_reverse F k r hp,
      reverse_mul_of_domain, map_mul]

/-- Exact infinity coordinate of a descended monic polynomial norm. The
polynomial equality is the same equality used for the finite residue;
no top-level field-specific or rank hypothesis is added. -/
theorem wildTopNormBase_reverse (k : ℕ) {P : E[X]} (hp : P.Monic)
    {B : F[X]} (hb : B.Monic)
    (he : B.map (algebraMap F E) = ∏ i ∈ range (Module.finrank F E),
      P.map ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i).toRingEquiv.toRingHom)) :
    wildTopNormBase F E k (reverseUnit k hp) = reverseUnit k hb := by
  apply Subtype.ext
  apply Units.map_injective (f := (truncFiberIncl F E k).toMonoidHom)
    (truncFiberIncl_injective F k)
  change Units.map (truncFiberIncl F E k).toMonoidHom
      (wildUnitNormBase F E k (reverseUnit k hp).val) =
    Units.map (truncFiberIncl F E k).toMonoidHom (reverseUnit k hb).val
  rw [wildUnitNormBase_spec]
  apply Units.ext
  rw [wild_norm_reverse F k _ hp, ← he]
  change _ = truncFiberIncl F E k (reverseUnit k hb).val.val
  rw [reverseUnit_coe, truncFiberIncl_mk, reverse_map_monic_top _ hb]

end Polynomial

end
end SuperPolyChar2.Part63
