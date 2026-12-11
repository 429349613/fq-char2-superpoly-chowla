import SuperPolyChar2.Part53FixedRoughBinPrime
import Mathlib.Data.List.Permutation
import Mathlib.Data.Fintype.Perm

/-! # Actual arbitrary-factor rough layers and the finite degree simplex -/
namespace SuperPolyChar2.Part53GeneralRoughPopulation
open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open UniqueFactorizationMonoid Part53RoughRayProducts Part53FixedRoughBinPrime
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

def tupleProduct {r : ℕ} (t : Fin r → K[X]) : K[X] := ∏ i, t i

def ordered (n z r : ℕ) : Finset (Fin r → K[X]) :=
  (Fintype.piFinset (fun _ : Fin r => (primesUpTo n : Finset K[X]))).filter
    (fun t => (∀ i, z ≤ (t i).natDegree) ∧ ∑ i, (t i).natDegree = n)

def distinct (n z r : ℕ) : Finset (Fin r → K[X]) :=
  (ordered (K:=K) n z r).filter Function.Injective

def squarefreeLayer (n z r : ℕ) : Finset K[X] :=
  (roughMonics (K:=K) n z).filter
    (fun F => Squarefree F ∧ (normalizedFactors F).card = r)

private theorem mem_monicLayer {F : K[X]} {n : ℕ} :
    F ∈ monics n ↔ F.Monic ∧ F.natDegree = n := by
  let := fintypeMonicDegK K n
  simp [monics, MonicDegK]

theorem mem_ordered {n z r : ℕ} {t : Fin r → K[X]} :
    t ∈ ordered n z r ↔ (∀ i, (t i).Monic ∧ Irreducible (t i) ∧ z ≤ (t i).natDegree) ∧
      ∑ i, (t i).natDegree = n := by
  rw [ordered, mem_filter, Fintype.mem_piFinset]
  simp_rw [mem_primesUpTo]
  constructor
  · rintro ⟨hp,hz,hdeg⟩
    exact ⟨fun i => ⟨(hp i).1,(hp i).2.1,hz i⟩,hdeg⟩
  · rintro ⟨hp,hs⟩
    refine ⟨fun i => ⟨(hp i).1,(hp i).2.1,?_⟩,fun i => (hp i).2.2,hs⟩
    rw [←hs]
    exact Finset.single_le_sum (f := fun i => (t i).natDegree)
      (fun _ _ => Nat.zero_le _) (mem_univ i)

omit [Fintype K] in
theorem normalizedFactors_finset {s : Finset K[X]}
    (hp : ∀ P ∈ s, P.Monic ∧ Irreducible P) :
    normalizedFactors (∏ P ∈ s, P) = s.val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert P s hn ih =>
    have hP := hp P (mem_insert_self _ _)
    have hS (Q) (hq : Q ∈ s) := hp Q (mem_insert_of_mem hq)
    rw [prod_insert hn, normalizedFactors_mul hP.1.ne_zero
      (monic_prod_of_monic s (fun Q => Q) (fun Q hq => (hS Q hq).1)).ne_zero,
      normalizedFactors_irreducible hP.2, hP.1.normalize_eq_self, ih hS,
      insert_val, Multiset.singleton_add,
      Multiset.ndinsert_of_notMem (show P ∉ s.val from hn)]

omit [Fintype K] in
theorem normalizedFactors_tuple {r : ℕ} {t : Fin r → K[X]}
    (inj : Function.Injective t) (hp : ∀ i, (t i).Monic ∧ Irreducible (t i)) :
    normalizedFactors (tupleProduct t) = ((univ : Finset (Fin r)).image t).val := by
  have H := normalizedFactors_finset
    (s := (univ : Finset (Fin r)).image t)
    (fun P hP => by obtain ⟨i,_,rfl⟩ := mem_image.mp hP; exact hp i)
  rw [prod_image (fun _ _ _ _ h => inj h)] at H
  exact H

theorem distinct_product_mem {n z r : ℕ} {t : Fin r → K[X]}
    (ht : t ∈ distinct n z r) :
    tupleProduct t ∈ squarefreeLayer n z r := by
  obtain ⟨ht,inj⟩ := mem_filter.mp ht
  obtain ⟨hp,hs⟩ := mem_ordered.mp ht
  have hm := monic_prod_of_monic univ t (fun i _ => (hp i).1)
  have H := normalizedFactors_tuple inj (fun i => ⟨(hp i).1,(hp i).2.1⟩)
  have hd : (tupleProduct t).natDegree = n := by
    rw [tupleProduct, natDegree_prod _ _ (fun i _ => (hp i).1.ne_zero), hs]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_monicLayer.mpr ⟨hm,hd⟩,?_⟩, ?_, ?_⟩
  · intro P hP
    rw [H] at hP
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_def.mpr hP)
    exact (hp i).2.2
  · exact (squarefree_iff_nodup_normalizedFactors hm.ne_zero).2 (H ▸ (Finset.nodup _))
  · rw [H]
    change ((univ : Finset (Fin r)).image t).card = r
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]

omit [Fintype K] in
private theorem factorData {F P : K[X]} (mem : P ∈ normalizedFactors F) :
    P.Monic ∧ Irreducible P := by
  have hi := irreducible_of_normalized_factor P mem
  have hv := normalize_normalized_factor P mem
  exact ⟨by simpa only [hv] using monic_normalize hi.ne_zero,hi⟩

/-- Exact fibre of an actual squarefree rough polynomial: the orderings
are the bijections from the index set onto its actual irreducible factors. -/
def fibreEquiv {n z r : ℕ} {F : K[X]} (hf : F ∈ squarefreeLayer n z r) :
    ↥((distinct n z r).filter (fun t => tupleProduct t = F)) ≃
      (Fin r ≃ ↥(normalizedFactors F).toFinset) := by
  classical
  obtain ⟨hr,hs,_⟩ := mem_filter.mp hf
  obtain ⟨hm,hz⟩ := mem_filter.mp hr
  obtain ⟨hm,hd⟩ := mem_monicLayer.mp hm
  have nd := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
  have H (t : ↥((distinct n z r).filter (fun t => tupleProduct t = F))) :
      normalizedFactors F = ((univ : Finset (Fin r)).image t.val).val := by
    obtain ⟨ht,he⟩ := mem_filter.mp t.property
    obtain ⟨ht,inj⟩ := mem_filter.mp ht
    refine (congrArg normalizedFactors he.symm).trans ?_
    exact normalizedFactors_tuple inj (fun i =>
      ⟨((mem_ordered.mp ht).1 i).1,((mem_ordered.mp ht).1 i).2.1⟩)
  refine
    { toFun := fun t => Equiv.ofBijective
        (fun i => ⟨t.val i, by rw [H t, val_toFinset]; exact mem_image_of_mem _ (mem_univ i)⟩)
        ⟨fun i j eq => (mem_filter.mp (mem_filter.mp t.property).1).2 (congrArg Subtype.val eq),
         fun a => by
          have hr : (a.val : K[X]) ∈ ((univ : Finset (Fin r)).image t.val) := by
            have ee := congrArg (fun s : Multiset K[X] => (a.val : K[X]) ∈ s.toFinset) (H t)
            simpa only [val_toFinset] using ee.mp a.property
          obtain ⟨i,_,hi⟩ := mem_image.mp hr
          exact ⟨i,Subtype.ext hi⟩⟩
      invFun := fun e => ⟨fun i => (e i).val,?_⟩
      left_inv := fun t => rfl
      right_inv := fun e => by ext i; rfl }
  let t (i : Fin r) : K[X] := (e i).val
  have inj : Function.Injective t := fun i j h => e.injective (Subtype.ext h)
  have hp (i : Fin r) : (t i).Monic ∧ Irreducible (t i) ∧ z ≤ (t i).natDegree := by
    have h : t i ∈ normalizedFactors F := Multiset.mem_toFinset.mp (e i).property
    exact ⟨(factorData h).1,(factorData h).2,hz _ h⟩
  have he : tupleProduct t = F := by
    have image : (univ : Finset (Fin r)).image t = (normalizedFactors F).toFinset := by
      ext a
      simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨i,he⟩ => he ▸ (e i).property, fun h => by
        obtain ⟨i,hi⟩ := e.surjective ⟨a,h⟩
        exact ⟨i,congrArg Subtype.val hi⟩⟩
    unfold tupleProduct
    rw [←prod_image (f := fun i => i) (fun _ _ _ _ h => inj h),image]
    change (normalizedFactors F).toFinset.prod id = F
    rw [←prod_val,Multiset.toFinset_val,nd.dedup,prod_normalizedFactors_monic hm]
  have ds : ∑ i, (t i).natDegree = n := by
    rw [←natDegree_prod _ _ (fun i _ => (hp i).1.ne_zero)]
    exact congrArg natDegree he |>.trans hd
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_ordered.mpr ⟨hp,ds⟩,inj⟩,he⟩

theorem factorial_fibre {n z r : ℕ} {F : K[X]} (hf : F ∈ squarefreeLayer n z r) :
    ((distinct n z r).filter (fun t => tupleProduct t = F)).card = r.factorial := by
  have hd := mem_filter.mp hf
  have nz := (mem_monicLayer.mp (mem_filter.mp hd.1).1).1.ne_zero
  have nd := (squarefree_iff_nodup_normalizedFactors nz).mp hd.2.1
  have h : Fintype.card ↥(normalizedFactors F).toFinset = r := by
    rw [Fintype.card_coe,Multiset.toFinset_card_of_nodup nd,hd.2.2]
  let e := Fintype.equivFinOfCardEq h
  have H := Fintype.card_congr ((fibreEquiv hf).trans (Equiv.equivCongr (Equiv.refl _) e))
  simpa only [Fintype.card_coe,Fintype.card_perm,Fintype.card_fin] using H

/-- The exact weighted conversion from tuples to actual polynomials.
Squareful terms must not be folded into this identity with a factorial. -/
theorem factorial_weighted_layer {n z r : ℕ} (w : K[X] → ℂ) :
    (∑ t ∈ distinct n z r, w (tupleProduct t)) =
      (r.factorial : ℂ) * ∑ F ∈ squarefreeLayer n z r, w F := by
  rw [←Finset.sum_fiberwise_of_maps_to
      (g := tupleProduct) (fun _ => distinct_product_mem) (fun t => w (tupleProduct t)),
    mul_sum]
  apply sum_congr rfl
  intro F hF
  calc
    _ = ∑ _ ∈ (distinct n z r).filter (fun t => tupleProduct t = F), w F := by
      exact sum_congr rfl (fun t ht => congrArg w (mem_filter.mp ht).2)
    _ = _ := by rw [sum_const,nsmul_eq_mul,factorial_fibre hF]


/-- The bounded lattice simplex `dᵢ ≥ z`, `∑ dᵢ = n`. -/
def degreeSimplex (n z r : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset (fun _ : Fin r => Icc z n)).filter (fun d => ∑ i, d i = n)

theorem mem_degreeSimplex {n z r : ℕ} {d : Fin r → ℕ} :
    d ∈ degreeSimplex n z r ↔ (∀ i, z ≤ d i) ∧ ∑ i, d i = n := by
  rw [degreeSimplex, mem_filter, Fintype.mem_piFinset]
  simp_rw [mem_Icc]
  constructor
  · exact fun ⟨h,hs⟩ => ⟨fun i => (h i).1,hs⟩
  · rintro ⟨hl,hs⟩
    refine ⟨fun i => ⟨hl i,?_⟩,hs⟩
    rw [←hs]
    exact Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem ordered_simplex_sum (n z r : ℕ) (w : K[X] → ℂ) :
    (∑ t ∈ ordered n z r, ∏ i, w (t i)) =
       ∑ d ∈ degreeSimplex n z r, ∏ i, degreePrime w (d i) := by
  rw [←Finset.sum_fiberwise_of_maps_to
      (g := fun t : Fin r → K[X] => fun i => (t i).natDegree)
      (fun t ht => mem_degreeSimplex.mpr
        ⟨fun i => ((mem_ordered.mp ht).1 i).2.2,(mem_ordered.mp ht).2⟩)
      (fun t => ∏ i, w (t i))]
  apply sum_congr rfl
  intro d hd
  rw [←ordered_prime_separation]
  congr 1
  ext t
  rw [mem_filter, mem_ordered, Fintype.mem_piFinset]
  simp_rw [mem_monicIrredFinsetK_iff]
  constructor
  · rintro ⟨⟨hp,_⟩,e⟩ i
    exact ⟨(hp i).1,(hp i).2.1,congrFun e i⟩
  · intro hp
    have e : (fun i => (t i).natDegree) = d := funext (fun i => (hp i).2.2)
    refine ⟨⟨fun i => ⟨(hp i).1,(hp i).2.1,?_⟩,?_⟩,e⟩
    · exact (hp i).2.2 ▸ (mem_degreeSimplex.mp hd).1 i
    · rw [e]
      exact (mem_degreeSimplex.mp hd).2

/-- Strict cutoff `z = ⌊n/u⌋+1` forbids exactly the boundary layer
`r=u` at integral u, as well as all higher layers. -/
theorem strict_integer_boundary {n r : ℕ} (hr : r > 0) :
    degreeSimplex n (n/r+1) r = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨hl,hs⟩ := mem_degreeSimplex.mp hd
  have H := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin r))) => hl i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hs] at H
  change r*(n/r+1) ≤ n at H
  apply (not_lt_of_ge H)
  calc
    n = n % r + r*(n/r) := (Nat.mod_add_div n r).symm
    _ < r + r*(n/r) := Nat.add_lt_add_right (Nat.mod_lt n hr) _
    _ = r*(n/r+1) := by rw [Nat.mul_add,mul_one,add_comm]


def roughRepeated (n z : ℕ) : Finset K[X] :=
  (roughMonics (K:=K) n z).filter (fun F => ¬Squarefree F)

theorem monic_card (n : ℕ) : (monics (K:=K) n).card = qK K^n := by
  let := fintypeMonicDegK K n
  unfold monics
  rw [card_image_of_injective _ Subtype.val_injective,card_univ,card_monicDegK]

omit [Fintype K] in
/-- The square divisor of a rough nonsquarefree polynomial is an actual
monic irreducible of degree at least z. -/
theorem repeated_factor {F : K[X]} (hm : F.Monic) {z : ℕ}
    (hz : Rough z F) (hre : ¬Squarefree F) :
    ∃ P : K[X], P.Monic ∧ Irreducible P ∧ z ≤ P.natDegree ∧ P^2 ∣ F := by
  have nd := mt (squarefree_iff_nodup_normalizedFactors hm.ne_zero).2 hre
  rw [Multiset.nodup_iff_count_le_one] at nd
  push Not at nd
  obtain ⟨P,hP⟩ := nd
  have hp : P ∈ normalizedFactors F := Multiset.count_pos.mp (by omega)
  have ⟨pm,pi⟩ := factorData hp
  refine ⟨P,pm,pi,hz _ hp,?_⟩
  apply (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ pm.ne_zero) hm.ne_zero).2
  rw [normalizedFactors_pow,normalizedFactors_irreducible pi,pm.normalize_eq_self,
    Multiset.le_iff_count]
  intro Q
  by_cases e : Q = P
  · subst Q
    simp
    omega
  · simp [e]

/-- The squareful exceptional population costs only `(n+1) q^(n-z)`.
This direct degree cutoff estimate is sufficient at every fixed linear
roughness; it uses no distribution of primes in progressions. -/
theorem repeated_count_le (n z : ℕ) :
    (roughRepeated (K:=K) n z).card ≤ (n+1)*qK K^(n-z) := by
  let S (d : ℕ) := ((monics (K:=K) d) ×ˢ (monics (K:=K) (n-2*d))).image
    (fun p => p.1^2*p.2)
  have sub : roughRepeated (K:=K) n z ⊆ (Icc z (n/2)).biUnion S := by
    intro F hf
    have H := mem_filter.mp hf
    obtain ⟨hm,hd⟩ := mem_monicLayer.mp (mem_filter.mp H.1).1
    obtain ⟨P,pm,_,pz,Q,he⟩ := repeated_factor hm (mem_filter.mp H.1).2 H.2
    have qm := (pm.pow 2).of_mul_monic_left (he ▸ hm)
    have eq := natDegree_mul (pow_ne_zero 2 pm.ne_zero) qm.ne_zero
    rw [natDegree_pow,←he,hd] at eq
    apply mem_biUnion.mpr
    refine ⟨P.natDegree,mem_Icc.mpr ⟨pz,by omega⟩,mem_image.mpr ?_⟩
    refine ⟨(P,Q),mem_product.mpr ⟨mem_monicLayer.mpr ⟨pm,rfl⟩,
      mem_monicLayer.mpr ⟨qm,by change Q.natDegree = n-2*P.natDegree; omega⟩⟩,he.symm⟩
  refine (card_le_card sub).trans ((card_biUnion_le).trans ?_)
  calc
    _ ≤ ∑ _ ∈ Icc z (n/2), qK K^(n-z) := by
      apply sum_le_sum
      intro d h
      have hh := mem_Icc.mp h
      refine card_image_le.trans ?_
      rw [card_product,monic_card,monic_card,←pow_add]
      exact Nat.pow_le_pow_right (by unfold qK; exact Fintype.card_pos) (by omega)
    _ ≤ (n+1)*qK K^(n-z) := by
      rw [sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (show (Icc z (n/2)).card ≤ n+1 from
        (card_le_card fun j hj => mem_range.mpr (by have := (mem_Icc.mp hj).2; omega)).trans_eq
          (card_range _))


omit [Fintype K] in
theorem normalizedFactors_orderedTuple {r : ℕ} (t : Fin r → K[X])
    (hp : ∀ i, (t i).Monic ∧ Irreducible (t i)) :
    normalizedFactors (tupleProduct t) = (List.ofFn t : Multiset K[X]) := by
  induction r with
  | zero => simp [tupleProduct]
  | succ r ih =>
    rw [tupleProduct,Fin.prod_univ_succ,
      normalizedFactors_mul (hp 0).1.ne_zero
        (monic_prod_of_monic univ (fun i : Fin r => t i.succ) (fun i _ => (hp i.succ).1)).ne_zero,
      normalizedFactors_irreducible (hp 0).2,(hp 0).1.normalize_eq_self,
      show normalizedFactors (∏ i : Fin r, t i.succ) = (List.ofFn (fun i : Fin r => t i.succ) : Multiset K[X]) from
        ih (fun i => t i.succ) (fun i => hp i.succ),List.ofFn_succ,Multiset.singleton_add]
    rfl

theorem ordered_product_mem {n z r : ℕ} {t : Fin r → K[X]}
    (ht : t ∈ ordered n z r) :
    tupleProduct t ∈ roughMonics n z := by
  obtain ⟨hp,hs⟩ := mem_ordered.mp ht
  have hm := monic_prod_of_monic univ t (fun i _ => (hp i).1)
  have H := normalizedFactors_orderedTuple t (fun i => ⟨(hp i).1,(hp i).2.1⟩)
  have hd : (tupleProduct t).natDegree = n := by
    rw [tupleProduct, natDegree_prod _ _ (fun i _ => (hp i).1.ne_zero), hs]
  refine mem_filter.mpr ⟨mem_monicLayer.mpr ⟨hm,hd⟩,?_⟩
  intro P hP
  rw [H,Multiset.mem_coe, List.mem_ofFn] at hP
  obtain ⟨i,rfl⟩ := hP
  exact (hp i).2.2

def orderedRepeated (n z r : ℕ) : Finset (Fin r → K[X]) :=
  (ordered (K:=K) n z r).filter (fun t => ¬Function.Injective t)

theorem ordered_repeated_mem {n z r : ℕ} {t : Fin r → K[X]}
    (ht : t ∈ orderedRepeated n z r) :
    tupleProduct t ∈ roughRepeated n z := by
  obtain ⟨ho,hn⟩ := mem_filter.mp ht
  have hk := ordered_product_mem ho
  have hm := (mem_monicLayer.mp (mem_filter.mp hk).1).1
  refine mem_filter.mpr ⟨hk,?_⟩
  rw [squarefree_iff_nodup_normalizedFactors hm.ne_zero,
    normalizedFactors_orderedTuple t (fun i =>
      ⟨((mem_ordered.mp ho).1 i).1,((mem_ordered.mp ho).1 i).2.1⟩)]
  exact fun h => hn (List.nodup_ofFn.mp h)

theorem ordered_fibre_card_le {n z r : ℕ} (F : K[X]) :
    ((orderedRepeated n z r).filter (fun t => tupleProduct t = F)).card ≤ r.factorial := by
  let S := (orderedRepeated n z r).filter (fun t => tupleProduct t = F)
  by_cases hS : S.Nonempty
  · obtain ⟨t₀,ht₀⟩ := hS
    let L := List.ofFn t₀
    refine (card_le_card_of_injOn (fun t : Fin r → K[X] => List.ofFn t)
      (t := L.permutations.toFinset) ?_ (fun _ _ _ _ h => List.ofFn_injective h)).trans ?_
    · intro t ht
      have E (u : Fin r → K[X]) (hu : u ∈ S) :
          (List.ofFn u : Multiset K[X]) = normalizedFactors F := by
        obtain ⟨hh,he⟩ := mem_filter.mp hu
        have hp := (mem_ordered.mp (mem_filter.mp hh).1).1
        exact (normalizedFactors_orderedTuple u (fun i => ⟨(hp i).1,(hp i).2.1⟩)).symm.trans
          (congrArg normalizedFactors he)
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr
        (Multiset.coe_eq_coe.mp ((E t ht).trans (E t₀ ht₀).symm)))
    · calc
        _ ≤ L.permutations.length := List.toFinset_card_le _
        _ = r.factorial := by simp [L,List.length_permutations]
  · change S.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hS,card_empty]
    exact Nat.zero_le _

theorem ordered_repeated_count_le (n z r : ℕ) :
    (orderedRepeated (K:=K) n z r).card ≤ r.factorial * ((n+1)*qK K^(n-z)) := by
  have H := sum_fiberwise_of_maps_to
    (s := orderedRepeated (K:=K) n z r) (t := roughRepeated n z)
    (g := tupleProduct) (fun _ => ordered_repeated_mem) (fun _ => (1 : ℕ))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at H
  rw [←H]
  calc
    _ ≤ ∑ _ ∈ roughRepeated (K:=K) n z, r.factorial := by
      exact sum_le_sum (fun F _ => ordered_fibre_card_le F)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ (repeated_count_le (K:=K) n z)


/-- Sign of a squarefree row with r irreducible factors. -/
def rowSign (s : Population) (r : ℕ) : ℂ :=
  match s with
  | .rough => 1
  | _ => (-1)^r

theorem squarefree_row_sign {n z r : ℕ} {F : K[X]}
    (s : Population) (hf : F ∈ squarefreeLayer n z r) :
    signWeight s F = rowSign s r := by
  have hd := mem_filter.mp hf
  have nz := (mem_monicLayer.mp (mem_filter.mp hd.1).1).1.ne_zero
  cases s <;> simp [signWeight, rowSign, muK, lambdaK, hd.2.1, hd.2.2, nz]

/-- Per-layer exact degree simplex with the repeated-orderings correction
displayed rather than lost in a false factorial identity. -/
theorem actual_layer_simplex (n z r : ℕ) (v : Part53RayEuler.MonicWeight K) :
    (r.factorial : ℂ)*(∑ F ∈ squarefreeLayer n z r, Part53RayPrime.valueOnMonics v F) =
      (∑ d ∈ degreeSimplex n z r,
        ∏ i, degreePrime (Part53RayPrime.valueOnMonics v) (d i)) -
      ∑ t ∈ orderedRepeated n z r, Part53RayPrime.valueOnMonics v (tupleProduct t) := by
  let w := Part53RayPrime.valueOnMonics v
  rw [←factorial_weighted_layer (n:=n) (z:=z) (r:=r) w, ←ordered_simplex_sum]
  have eq (t : Fin r → K[X]) (ht : t ∈ ordered n z r) :
      w (tupleProduct t) = ∏ i, w (t i) :=
    actual_weight_product univ t (fun i _ => ((mem_ordered.mp ht).1 i).1) v
  rw [←sum_congr rfl eq]
  have H := sum_filter_add_sum_filter_not (ordered (K:=K) n z r) Function.Injective
    (fun t => w (tupleProduct t))
  change (∑ t ∈ distinct n z r, w (tupleProduct t)) +
    (∑ t ∈ orderedRepeated n z r, w (tupleProduct t)) = _ at H
  rw [← H, add_sub_cancel_right]

/-- All squarefree rows and the true nonsquarefree remainder give the
three pooled weights without imposing any asymptotic hypothesis. -/
theorem pooled_factor_partition {n z : ℕ} (hz : 0 < z) (s : Population) (w : K[X] → ℂ) :
    (∑ F ∈ roughMonics (K:=K) n z, w F * signWeight s F) =
      (∑ r ∈ range (n/z+1), rowSign s r * ∑ F ∈ squarefreeLayer n z r, w F) +
      ∑ F ∈ roughRepeated n z, w F * signWeight s F := by
  let S := (roughMonics (K:=K) n z).filter Squarefree
  have H := sum_filter_add_sum_filter_not (roughMonics (K:=K) n z) Squarefree
    (fun F => w F * signWeight s F)
  rw [←H]
  congr 1
  have maps (F : K[X]) (h : F ∈ S) :
      (normalizedFactors F).card ∈ range (n/z+1) := by
    have hr := (mem_filter.mp (mem_filter.mp h).1).2
    have hd := (mem_monicLayer.mp (mem_filter.mp (mem_filter.mp h).1).1).2
    have B := normalized_factor_count F hr
    rw [hd] at B
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hz).mpr B))
  rw [←sum_fiberwise_of_maps_to maps (fun F => w F * signWeight s F)]
  apply sum_congr rfl
  intro r _
  have e : (S.filter fun F => (normalizedFactors F).card = r) = squarefreeLayer n z r := by
    ext F
    simp only [S,squarefreeLayer,mem_filter,and_assoc]
  rw [e,mul_sum]
  apply sum_congr rfl
  intro F hf
  rw [squarefree_row_sign s hf,mul_comm]


end
end SuperPolyChar2.Part53GeneralRoughPopulation

#print axioms SuperPolyChar2.Part53GeneralRoughPopulation.strict_integer_boundary
#print axioms SuperPolyChar2.Part53GeneralRoughPopulation.pooled_factor_partition
#print axioms SuperPolyChar2.Part53GeneralRoughPopulation.actual_layer_simplex
#print axioms SuperPolyChar2.Part53GeneralRoughPopulation.ordered_repeated_count_le

