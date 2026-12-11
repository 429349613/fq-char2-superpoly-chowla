import SuperPolyChar2.Part54CStripMajorant

/-! # Exact signed divisor rows behind the nonnegative Chen majorant -/
namespace SuperPolyChar2.Part54CMajorantRows
open Polynomial Finset
open Part55ChenThreshold Part55ChenDivisorBudgets
open Part55OrdinaryActualTables Part55OrdinaryRosser Part55OrdinaryRosserTable
open Part55OrdinaryRosserGeometry Part55SwitchProfile Part54CStripMajorant
open scoped Classical BigOperators

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def upperSupport (h : K[X]) (n : ℕ) : Finset K[X] :=
  support (places (zDegree n) h) (ordinaryLevelDegree n) true

noncomputable def majorSupport (h : K[X]) (n : ℕ) : Finset K[X] :=
  upperSupport h n ∪ (actualTables h n).support

noncomputable def majorCoeff (h : K[X]) (n : ℕ) (m : K[X]) : ℝ :=
  2*(if m ∈ upperSupport h n then coefficient (places (zDegree n) h)
      (ordinaryLevelDegree n) true m else 0) -
    if m ∈ (actualTables h n).support then (actualTables h n).coeff m else 0

omit [Fintype K] [CharP K 2] in
private theorem liftWeight {S T : Finset K[X]} (le : S ⊆ T) (a : K[X] → ℝ) (F : K[X]) :
    divisorWeight S a F =
      divisorWeight T (fun m => if m∈S then a m else 0) F := by
  unfold divisorWeight
  simp_rw [← ite_and]
  have eq : T.filter (fun m => m∣F ∧ m∈S) = S.filter (fun m => m∣F) := by
    ext m
    simp only [mem_filter]
    constructor
    · intro H; exact ⟨H.2.2,H.2.1⟩
    · intro H; exact ⟨le H.1,H.2,H.1⟩
  rw [←sum_filter,←sum_filter,eq]

theorem majorant_expansion (h M : K[X]) {n : ℕ} (nn : 100≤n) (hn : M≠0) :
    majorant h M n = divisorWeight (majorSupport h n) (majorCoeff h n) M := by
  have I : majorant h M n =
      2*upperFull h M n - chenWeight n (actualTables h n).lower (actualTables h n).upper M := by
    unfold majorant chenWeight Part55Chen.weighted
    ring
  rw [I, (actualTables h n).chen_eq_divisorWeight M hn (actual_good h nn)]
  change 2*divisorWeight (upperSupport h n) _ M -
    divisorWeight (actualTables h n).support _ M = _
  rw [liftWeight (show upperSupport h n ⊆ majorSupport h n from subset_union_left),
    liftWeight (show (actualTables h n).support ⊆ majorSupport h n from subset_union_right)]
  unfold divisorWeight
  rw [mul_sum, ←sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  by_cases hm : m∣M <;> simp [majorCoeff,hm]

private theorem facts {z : ℕ} {h p : K[X]} (hp : p∈places z h) :
    p.Monic ∧ Irreducible p ∧ p.natDegree<z ∧ IsCoprime p h := by
  have E := places_mem.mp hp
  rw [sievePlaces_filter] at E
  obtain ⟨A,B,_⟩ := mem_filter.mp E
  obtain ⟨M,I,Z⟩ := mem_allPlaces.mp A
  exact ⟨M,I,Z,I.coprime_iff_not_dvd.mpr B⟩

theorem majorant_coeff_bound (h : K[X]) {n : ℕ} (nn : 100≤n) (m : K[X]) :
    |majorCoeff h n m| ≤ 3 := by
  have U : |(if m∈upperSupport h n then
      coefficient (places (zDegree n) h) (ordinaryLevelDegree n) true m else 0)| ≤ 1 := by
    split
    · exact coefficient_bound _ (places_nodup _ _) (fun p hp => (facts hp).2.1)
        (fun p hp => (facts hp).1) (by assumption)
    · norm_num
  have L : |(if m∈(actualTables h n).support then (actualTables h n).coeff m else 0)| ≤ 1 := by
    split
    · exact (actualTables h n).coeff_le_one (actual_good h nn) m
    · norm_num
  unfold majorCoeff
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  linarith

theorem majorant_support_bound (h : K[X]) {n : ℕ} (nn : 100≤n) (hh : h≠0)
    (hd : h.natDegree<zDegree n) (m : K[X]) (hm : m∈majorSupport h n) :
    m.Monic ∧ Squarefree m ∧ IsCoprime (-h) m ∧ m.natDegree≤ordinaryLevelDegree n := by
  rcases mem_union.mp hm with hm | hm
  · have zd : zDegree n<ordinaryLevelDegree n := by unfold zDegree ordinaryLevelDegree; omega
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hm
    obtain ⟨L0,w⟩ := mem_filter.mp hL
    have sub := List.mem_sublists'.mp (List.mem_toFinset.mp L0)
    have H p (hp : p∈L) := facts (sub.subset hp)
    obtain ⟨small,sq,cop,d⟩ := row_arithmetic h (by omega) L (sub.nodup (places_nodup _ _))
      (fun p hp => (H p hp).2.1) (fun p hp => (H p hp).1)
      (fun p hp => (H p hp).2.2.1) (fun p hp => (H p hp).2.2.2)
      ((places_sorted _ _).sublist sub) (fun p hp => (H p hp).2.2.1.trans zd) true w
    exact ⟨small.1,sq,cop.symm.neg_left,d.le⟩
  · exact actual_reduced h nn hh hd m hm

end SuperPolyChar2.Part54CMajorantRows
#print axioms SuperPolyChar2.Part54CMajorantRows.majorant_expansion
#print axioms SuperPolyChar2.Part54CMajorantRows.majorant_coeff_bound
#print axioms SuperPolyChar2.Part54CMajorantRows.majorant_support_bound
