import SuperPolyChar2.Part55OrdinaryCalibrationError
import SuperPolyChar2.Part55OrdinaryRosserTable

/-! # The actual unshifted RI calibration tables and rough-set bracket -/
namespace SuperPolyChar2.Part55OrdinaryCalibrationTables
open Filter Finset Polynomial UniqueFactorizationMonoid Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part55OrdinaryRosser Part55OrdinaryRosserTable Part55OrdinaryRosserGeometry
open Part55OrdinaryRosserMass Part55SwitchProfile Part53FixedRoughBinPrime
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- The unshifted calibration uses ALL monic primes below z, including
the binary degree-one places, and densities |p|⁻¹, not 1/Φ(p). -/
def places (K : Type*) [Field K] [Fintype K] (z : ℕ) : List K[X] :=
  (allPlaces K z).toList.mergeSort (fun p q => decide (q.natDegree≤p.natDegree))

theorem places_mem [CharP K 2] {z : ℕ} {p : K[X]} :
    p ∈ places K z ↔ p.Monic ∧ Irreducible p ∧ p.natDegree<z := by
  rw [places,(List.mergeSort_perm _ _).mem_iff]
  simpa only [Finset.mem_toList] using (mem_allPlaces (K:=K) (z:=z) (p:=p))

theorem places_nodup (z : ℕ) : (places K z).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

theorem places_sorted (z : ℕ) :
    (places K z).Pairwise (fun p q => q.natDegree ≤ p.natDegree) := by
  have a : (places K z).Pairwise (fun p q=>decide (q.natDegree≤p.natDegree) = true) :=
    List.pairwise_mergeSort (le:=fun (p q : K[X]) => decide (q.natDegree≤p.natDegree))
      (fun p q r hp hq => decide_eq_true (le_trans (of_decide_eq_true hq) (of_decide_eq_true hp)))
      (fun p q => by rcases le_total p.natDegree q.natDegree with l | l <;> simp [l])
      (allPlaces K z).toList
  exact a.imp (fun h=>of_decide_eq_true h)

omit [Fintype K] in
private theorem monic_list (L : List K[X]) (pm : ∀ p∈L,p.Monic) : L.prod.Monic := by
  induction L with
  | nil => simp
  | cons p L ih =>
    exact (pm p (by simp)).mul (ih (fun q hq => pm q (by simp [hq])))

private theorem density_list (L : List K[X]) (pm : ∀ p∈L,p.Monic) :
    (L.map residueRecip).prod = ((qK K:ℝ)^L.prod.natDegree)⁻¹ := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have M := monic_list L (fun q hq => pm q (by simp [hq]))
    obtain h := ih (fun p hp => pm p (by simp [hp]))
    rw [List.map_cons,List.prod_cons,h,List.prod_cons,(pm p (by simp)).natDegree_mul M,
      pow_add,mul_inv]
    rfl

/-- The true finite normalization, with no distinct-degree assumption. -/
theorem model_identity [CharP K 2] (z D : ℕ) (b : Bool) :
    (∑ m ∈ support (places K z) D b, coefficient (places K z) D b m *
      ((qK K:ℝ)^m.natDegree)⁻¹) =
      localMass natDegree residueRecip D 0 b (places K z) := by
  let P := places K z
  have nd := places_nodup (K:=K) z
  have M p (hp : p∈P) := (places_mem.mp hp).1
  have I p (hp : p∈P) := (places_mem.mp hp).2.1
  have inj := product_injective_on_sublists P nd I M
  have inj' : (↑(selected P D b) : Set (List K[X])).InjOn List.prod :=
    fun _ hL _ hT eq => inj (mem_filter.mp hL).1 (mem_filter.mp hT).1 eq
  have mass {L : List K[X]} (hl : L ∈ P.sublists'.toFinset) :
      (L.map residueRecip).prod = ((qK K:ℝ)^L.prod.natDegree)⁻¹ := by
    have sub := List.mem_sublists'.mp (List.mem_toFinset.mp hl)
    exact density_list L (fun p hp=>M p (sub.subset hp))
  change (∑ m ∈ (selected P D b).image List.prod, coefficient P D b m *
    ((qK K:ℝ)^m.natDegree)⁻¹)=_
  rw [sum_image inj']
  calc
    _ = ∑ L ∈ selected P D b, riCoeff natDegree D 0 b L*(L.map residueRecip).prod := by
      apply sum_congr rfl
      intro L hl
      rw [coeff_value P nd I M hl,mass (mem_filter.mp hl).1]
    _ = _ := by
      unfold selected localMass
      rw [sum_filter,←List.sum_toFinset _ (List.nodup_sublists'.mpr nd)]
      apply sum_congr rfl
      intro L _
      by_cases h : riCoeff natDegree D 0 b L=0 <;> simp [h]

theorem euler_identity [CharP K 2] (z : ℕ) :
    euler residueRecip (places K z) = universalMertensProduct K z := by
  unfold euler universalMertensProduct
  rw [←List.prod_toFinset _ (places_nodup z)]
  congr 1
  ext p
  rw [List.mem_toFinset,places_mem,mem_allPlaces]

theorem support_row [CharP K 2] {z D : ℕ} (fit : z<D) (b : Bool) {m : K[X]}
    (hm : m∈support (places K z) D b) :
    m.Monic ∧ m.natDegree<D ∧ |coefficient (places K z) D b m|≤1 := by
  let P := places K z
  have nd := places_nodup (K:=K) z
  have M p (hp : p∈P) := (places_mem.mp hp).1
  have I p (hp : p∈P) := (places_mem.mp hp).2.1
  have W := coefficient_bound P nd I M hm
  obtain ⟨L,hl,rfl⟩ := mem_image.mp hm
  obtain ⟨L0,w⟩ := mem_filter.mp hl
  have sub := List.mem_sublists'.mp (List.mem_toFinset.mp L0)
  have H p (hp : p∈L) := places_mem.mp (sub.subset hp)
  obtain ⟨⟨A,_⟩,_,_,B⟩ := row_arithmetic (1:K[X]) (by omega) L (sub.nodup nd)
    (fun p hp => (H p hp).2.1) (fun p hp => (H p hp).1) (fun p hp => (H p hp).2.2)
      (fun _ _ => isCoprime_one_right) ((places_sorted (K:=K) z).sublist sub)
      (fun p hp => (H p hp).2.2.trans fit) b w
  exact ⟨A,B,W⟩

/-- The cutoff is z itself, not z+1: the exact rough set excludes
prime labels with degree strictly below z. -/
theorem clear_iff_rough [CharP K 2] {z : ℕ} {F : K[X]} (F0 : F≠0) :
    (∀ p ∈ places K z, ¬p∣F) ↔ Rough z F := by
  constructor
  · intro H p hp
    obtain ⟨pi,pm,pd⟩ := (Polynomial.mem_normalizedFactors_iff F0).mp hp
    by_contra! e
    exact (H p (places_mem.mpr ⟨pm,pi,e⟩)) pd
  · intro H p hp pd
    obtain ⟨pm,pi,d⟩ := places_mem.mp hp
    exact (not_le_of_gt d) (H p ((Polynomial.mem_normalizedFactors_iff F0).mpr ⟨pi,pm,pd⟩))

def weight (z D : ℕ) (b : Bool) (F : K[X]) : ℝ :=
  ∑ m ∈ (support (places K z) D b).filter (fun m=>m∣F), coefficient (places K z) D b m

theorem rough_bracket [CharP K 2] {F : K[X]} (F0 : F≠0) (z D : ℕ) :
    weight z D false F ≤ (if Rough z F then 1 else 0) ∧
      (if Rough z F then 1 else 0) ≤ weight z D true F := by
  let P := places K z
  have E (b : Bool) : weight z D b F = riMass natDegree D 0 b (hitList P F) :=
    polynomial_divisor_sum P (places_nodup z) (fun p hp=>(places_mem.mp hp).2.1)
      (fun p hp=>(places_mem.mp hp).1) D b F0
  rw [E,E]
  have B := polynomial_pointwise P D F
  by_cases h : Rough z F
  · have c : ∀ p∈P, ¬p∣F := (clear_iff_rough F0).mpr h
    simp only [ite_eq_left c] at B
    simpa only [ite_eq_left h] using B
  · have c : ¬∀ p∈P, ¬p∣F := fun hp => h ((clear_iff_rough F0).mp hp)
    simp only [ite_eq_right c] at B
    simpa only [ite_eq_right h] using B

end
end SuperPolyChar2.Part55OrdinaryCalibrationTables
#print axioms SuperPolyChar2.Part55OrdinaryCalibrationTables.model_identity
#print axioms SuperPolyChar2.Part55OrdinaryCalibrationTables.rough_bracket



