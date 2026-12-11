import SuperPolyChar2.Part54CBernoulliRows
import SuperPolyChar2.Part54CMajorantRows
import SuperPolyChar2.Part55OrdinaryDegreeMeasure

/-! # Concrete prime-place realization of the strip Bernoulli row model -/
namespace SuperPolyChar2.Part54CBernoulliPolynomial

open Polynomial Finset UniqueFactorizationMonoid
open Part54CBernoulliRows Part54CStripThreeChannel Part54CMajorantRows
open Part55SwitchSieveAssembly Part55SwitchProfile Part55OrdinaryDegreeMeasure
open Part55ChenThreshold Part47e Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical BigOperators
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private def valEmb (S : Finset K[X]) : S ↪ K[X] :=
  ⟨Subtype.val,Subtype.val_injective⟩

/-- Polynomial factors selected by a bit pattern on a finite set of places. -/
noncomputable def chosen (S : Finset K[X]) (x : S → Bool) : Finset K[X] :=
  (univ.filter (fun p : S => x p = true)).map (valEmb S)

theorem mem_chosen {S : Finset K[X]} {x : S → Bool} {p : K[X]} :
    p∈chosen S x ↔ ∃ hp : p∈S, x ⟨p,hp⟩ = true := by
  unfold chosen
  constructor
  · intro h
    obtain ⟨⟨q,hq⟩,he,e⟩ := mem_map.mp h
    change q=p at e
    subst q
    exact ⟨hq,(mem_filter.mp he).2⟩
  · rintro ⟨hp,hx⟩
    exact mem_map.mpr ⟨⟨p,hp⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩

/-- A monic polynomial realizing the selected hits. -/
noncomputable def realization (S : Finset K[X]) (x : S → Bool) : K[X] :=
  ∏ p∈chosen S x, p

/-- The factors of a divisor row, indexed by the chosen universe of places. -/
noncomputable def required (S : Finset K[X]) (m : K[X]) : Finset S :=
  univ.filter (fun p : S => (p:K[X]) ∈ (normalizedFactors m).toFinset)

private theorem factors_prod {m : K[X]} (mm : m.Monic) (sq : Squarefree m) :
    (∏ p∈(normalizedFactors m).toFinset,p)=m := by
  have nd := (squarefree_iff_nodup_normalizedFactors mm.ne_zero).mp sq
  unfold Finset.prod
  rw [Multiset.toFinset_val,Multiset.map_id',Multiset.dedup_eq_self.mpr nd]
  exact (prod_normalizedFactors_eq mm.ne_zero).trans mm.normalize_eq_self

theorem realization_monic {S : Finset K[X]} (hs : ∀ p∈S,p.Monic)
    (x : S → Bool) : (realization S x).Monic := by
  unfold realization
  exact monic_prod_of_monic _ id (fun p hp => hs p (mem_chosen.mp hp).1)

theorem required_iff_dvd {S : Finset K[X]} (hs : ∀ p∈S,p.Monic ∧ Irreducible p)
    {m : K[X]} (mm : m.Monic) (sq : Squarefree m)
    (inc : (normalizedFactors m).toFinset ⊆ S) (x : S → Bool) :
    (∀ p∈required S m,x p=true) ↔ m∣realization S x := by
  constructor
  · intro hit
    rw [←factors_prod mm sq,realization]
    apply prod_dvd_prod_of_subset _ _ _
    intro p hp
    exact mem_chosen.mpr ⟨inc hp,hit ⟨p,inc hp⟩ (mem_filter.mpr ⟨mem_univ _,hp⟩)⟩
  · intro dv p hp
    have pf : (p:K[X]) ∈ normalizedFactors m :=
      Multiset.mem_toFinset.mp (mem_filter.mp hp).2
    obtain ⟨pi,pm,pd⟩ := (Polynomial.mem_normalizedFactors_iff mm.ne_zero).mp pf
    obtain ⟨r,hr,pr⟩ :=
      (pi.prime.dvd_finsetProd_iff id).mp (dvd_trans pd dv :
        (p:K[X]) ∣ ∏ q∈chosen S x,q)
    obtain ⟨rm,ri⟩ := hs r (mem_chosen.mp hr).1
    have E := monic_prime_dvd_prime_eq pm rm pi.prime ri.prime pr
    obtain ⟨_,B⟩ := mem_chosen.mp (E ▸ hr)
    exact B

private theorem required_map {S : Finset K[X]} {m : K[X]}
    (inc : (normalizedFactors m).toFinset ⊆ S) :
    (required S m).map (valEmb S) = (normalizedFactors m).toFinset := by
  ext p
  constructor
  · intro h
    obtain ⟨⟨q,hq⟩,he,e⟩ := mem_map.mp h
    change q=p at e
    subst q
    exact (mem_filter.mp he).2
  · intro h
    exact mem_map.mpr ⟨⟨p,inc h⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

private theorem hit_density {p : K[X]} (pm : p.Monic) (pi : Irreducible p) :
    residueRecip p/(1-residueRecip p)=localDensity p := by
  have hq : (1:ℝ)<qK K := by exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  have qd : (1:ℝ)<(qK K:ℝ)^p.natDegree :=
    one_lt_pow₀ hq pi.natDegree_pos.ne'
  rw [prime_local_density (mem_monicIrredFinsetK_iff.mpr ⟨pm,pi,rfl⟩),residueRecip]
  field_simp

theorem row_moment {S : Finset K[X]} {z : ℕ} {h m : K[X]}
    (hs : S ⊆ sievePlaces z h) (mm : m.Monic) (sq : Squarefree m)
    (inc : (normalizedFactors m).toFinset ⊆ S) :
    (∏ p∈required S m, residueRecip (p:K[X])/(1-residueRecip (p:K[X]))) =
      (residueUnitCount m:ℝ)⁻¹ := by
  have data (p : S) : (p:K[X]).Monic ∧ Irreducible (p:K[X]) := by
    obtain ⟨f,_⟩ := mem_filter.mp (sievePlaces_filter z h ▸ hs p.property)
    exact ⟨(mem_allPlaces.mp f).1, (mem_allPlaces.mp f).2.1⟩
  have eq : (∏ p∈required S m, residueRecip (p:K[X])/(1-residueRecip (p:K[X]))) =
      ∏ p∈required S m, localDensity (p:K[X]) := by
    exact prod_congr rfl (fun p _ => hit_density (data p).1 (data p).2)
  rw [eq]
  have E : (∏ p∈required S m, localDensity (p:K[X])) =
      ∏ p∈(normalizedFactors m).toFinset, localDensity p := by
    rw [←required_map inc,prod_map]
    rfl
  rw [E,product_density (fun _ hp=>hs (inc hp))]
  unfold divisor
  rw [factors_prod mm sq]

theorem concrete_mean {S R : Finset K[X]} {z : ℕ} {h : K[X]}
    (hs : S ⊆ sievePlaces z h)
    (rows : ∀ m∈R, m.Monic ∧ Squarefree m ∧ (normalizedFactors m).toFinset ⊆ S)
    (a : K[X] → ℝ) :
    meanChannel (fun p : S => residueRecip (p:K[X])) (subsetWeight R (required S) a) =
      Part55OrdinaryProfile.localMass R a := by
  rw [mean_subsetWeight]
  unfold Part55OrdinaryProfile.localMass
  apply sum_congr rfl
  intro m hm
  obtain ⟨mm,sq,inc⟩ := rows m hm
  rw [row_moment hs mm sq inc,div_eq_mul_inv]

theorem concrete_weight {S R : Finset K[X]} (hs : ∀ p∈S,p.Monic ∧ Irreducible p)
    (rows : ∀ m∈R, m.Monic ∧ Squarefree m ∧ (normalizedFactors m).toFinset ⊆ S)
    (a : K[X] → ℝ) (x : S→Bool) :
    subsetWeight R (required S) a x =
      Part55ChenDivisorBudgets.divisorWeight R a (realization S x) := by
  unfold subsetWeight Part55ChenDivisorBudgets.divisorWeight
  apply sum_congr rfl
  intro m hm
  obtain ⟨mm,sq,inc⟩ := rows m hm
  unfold subsetHit
  by_cases H : m∣realization S x
  · have Q : ∀ p∈required S m,x p=true := (required_iff_dvd hs mm sq inc x).mpr H
    rw [ite_eq_left Q,ite_eq_left H,mul_one]
  · have Q : ¬∀ p∈required S m,x p=true := fun q => H ((required_iff_dvd hs mm sq inc x).mp q)
    rw [ite_eq_right Q,ite_eq_right H,mul_zero]


/-- An admissible shift removes the exceptional prime places with trivial
unit group. All factors in the H rows occur in this finite universe. -/
noncomputable def majorPlaces (h : K[X]) (n : ℕ) : Finset K[X] :=
  sievePlaces (ordinaryLevelDegree n+1) h

private theorem sieve_data {h p : K[X]} {z : ℕ} (hp : p ∈ sievePlaces z h) :
    p.Monic ∧ Irreducible p := by
  rw [sievePlaces_filter] at hp
  have H := mem_allPlaces.mp (mem_filter.mp hp).1
  exact ⟨H.1,H.2.1⟩

theorem major_rows {h : K[X]} (hh : h≠0)
    (admissible : ∀ p : K[X], p.Monic → Irreducible p → residueUnitCount p≤1 → p∣h)
    {n : ℕ} (nn : 100≤n) (hd : h.natDegree<zDegree n) :
    ∀ m∈majorSupport h n,
      m.Monic ∧ Squarefree m ∧ (normalizedFactors m).toFinset ⊆ majorPlaces h n := by
  intro m hm
  obtain ⟨mm,sq,cop,dm⟩ := majorant_support_bound h nn hh hd m hm
  refine ⟨mm,sq,?_⟩
  intro p hp
  obtain ⟨pi,pm,pd⟩ := (Polynomial.mem_normalizedFactors_iff mm.ne_zero).mp (Multiset.mem_toFinset.mp hp)
  have pdeg := (natDegree_le_of_dvd pd mm.ne_zero).trans dm
  have pnh : ¬ p∣h := fun d => pi.not_isUnit (cop.isUnit_of_dvd' (dvd_neg.mpr d) pd)
  have punit : 1<residueUnitCount p := lt_of_not_ge (fun le=>pnh (admissible p pm pi le))
  unfold majorPlaces
  rw [sievePlaces_filter]
  exact mem_filter.mpr ⟨mem_allPlaces.mpr ⟨pm,pi,by omega⟩,pnh,punit⟩

/-- Pointwise nonnegativity of the authentic majorant H on every
independent bit pattern, via its monic realization. -/
theorem major_pattern_nonnegative {h : K[X]} (hh : h≠0)
    (admissible : ∀ p : K[X], p.Monic → Irreducible p → residueUnitCount p≤1 → p∣h)
    {n : ℕ} (nn : 100≤n) (hd : h.natDegree<zDegree n) (x : majorPlaces h n→Bool) :
    0≤subsetWeight (majorSupport h n) (required (majorPlaces h n)) (majorCoeff h n) x := by
  have hs (p : K[X]) (hp : p ∈ majorPlaces h n) : p.Monic ∧ Irreducible p := sieve_data hp
  have Hm := realization_monic (fun p hp => (hs p hp).1) x
  rw [concrete_weight hs (major_rows hh admissible nn hd),
    ←majorant_expansion h _ nn Hm.ne_zero]
  exact (abs_nonneg _).trans (Part54CStripMajorant.actual_majorant h _ n Hm.ne_zero)

theorem major_pattern_mean {h : K[X]} (hh : h≠0)
    (admissible : ∀ p : K[X], p.Monic → Irreducible p → residueUnitCount p≤1 → p∣h)
    {n : ℕ} (nn : 100≤n) (hd : h.natDegree<zDegree n) :
    meanChannel (fun p : majorPlaces h n => residueRecip (p:K[X]))
      (subsetWeight (majorSupport h n) (required (majorPlaces h n)) (majorCoeff h n)) =
      Part55OrdinaryProfile.localMass (majorSupport h n) (majorCoeff h n) :=
  concrete_mean (fun _ hp=>hp) (major_rows hh admissible nn hd) _

end SuperPolyChar2.Part54CBernoulliPolynomial

#print axioms SuperPolyChar2.Part54CBernoulliPolynomial.required_iff_dvd
#print axioms SuperPolyChar2.Part54CBernoulliPolynomial.concrete_mean
#print axioms SuperPolyChar2.Part54CBernoulliPolynomial.concrete_weight

#print axioms SuperPolyChar2.Part54CBernoulliPolynomial.major_pattern_nonnegative
#print axioms SuperPolyChar2.Part54CBernoulliPolynomial.major_pattern_mean
