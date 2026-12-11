import SuperPolyChar2.Part54CStripAux
import SuperPolyChar2.Part54CBernoulliPolynomial
import SuperPolyChar2.Part54CRIUpperMass

/-! # Auxiliary RI weights on the common prime-place bit universe -/
namespace SuperPolyChar2.Part54CAuxBernoulli
open Polynomial Finset UniqueFactorizationMonoid
open Part54CStripAux Part54CBernoulliPolynomial Part54CBernoulliRows
open Part54CStripThreeChannel Part55SwitchProfile Part55OrdinaryDegreeMeasure
open Part55ChenThreshold Part47e
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private theorem major_place_primes (h p : K[X]) (n : ℕ) (hp : p∈majorPlaces h n) :
    p.Monic ∧ Irreducible p := by
  unfold majorPlaces at hp
  rw [sievePlaces_filter] at hp
  obtain ⟨m,i,_⟩ := mem_allPlaces.mp (mem_filter.mp hp).1
  exact ⟨m,i⟩

theorem aux_rows {h : K[X]} (_hh : h≠0)
    (admissible : ∀ p : K[X], p.Monic → Irreducible p → residueUnitCount p≤1 → p∣h)
    {n : ℕ} (nn : 100≤n) : ∀ m∈auxSupport h n,
    m.Monic ∧ Squarefree m ∧ (normalizedFactors m).toFinset ⊆ majorPlaces h n := by
  intro m hm
  obtain ⟨mm,sq,cop,dm⟩ := aux_support_bound h nn hm
  refine ⟨mm,sq,?_⟩
  intro p hp
  obtain ⟨pi,pm,pd⟩ := (Polynomial.mem_normalizedFactors_iff mm.ne_zero).mp
    (Multiset.mem_toFinset.mp hp)
  have od := natDegree_le_of_dvd pd mm.ne_zero
  have pnh : ¬p∣h := fun dv => pi.not_isUnit (cop.isUnit_of_dvd' pd dv)
  have punit : 1<residueUnitCount p := lt_of_not_ge (fun le=>pnh (admissible p pm pi le))
  have bound : p.natDegree < ordinaryLevelDegree n+1 := by
    unfold auxLevel at dm
    unfold ordinaryLevelDegree
    omega
  unfold majorPlaces
  rw [sievePlaces_filter]
  exact mem_filter.mpr ⟨mem_allPlaces.mpr ⟨pm,pi,bound⟩,pnh,punit⟩

theorem aux_pattern_nonnegative {h : K[X]} (hh : h≠0)
    (admissible : ∀ p : K[X], p.Monic → Irreducible p → residueUnitCount p≤1 → p∣h)
    {n : ℕ} (nn : 100≤n) (x : majorPlaces h n→Bool) :
    0 ≤ subsetWeight (auxSupport h n) (required (majorPlaces h n)) (auxCoeff h n) x := by
  have hs p hp := major_place_primes h p n hp
  have Hm := realization_monic (fun p hp => (hs p hp).1) x
  rw [concrete_weight hs (aux_rows hh admissible nn)]
  exact aux_nonnegative h _ n Hm.ne_zero

theorem aux_pattern_mean {h : K[X]} (hh : h≠0)
    (admissible : ∀ p : K[X], p.Monic → Irreducible p → residueUnitCount p≤1 → p∣h)
    {n : ℕ} (nn : 100≤n) :
    meanChannel (fun p : majorPlaces h n => residueRecip (p:K[X]))
      (subsetWeight (auxSupport h n) (required (majorPlaces h n)) (auxCoeff h n)) =
      Part54CRIUpperMass.mass h (auxCut n) (auxLevel n) true :=
  concrete_mean (fun _ hp=>hp) (aux_rows hh admissible nn) _

end SuperPolyChar2.Part54CAuxBernoulli
#print axioms SuperPolyChar2.Part54CAuxBernoulli.aux_pattern_nonnegative
#print axioms SuperPolyChar2.Part54CAuxBernoulli.aux_pattern_mean
