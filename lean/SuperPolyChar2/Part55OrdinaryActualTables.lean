import SuperPolyChar2.Part55OrdinaryRosserTable
import SuperPolyChar2.Part55SwitchProfile

/-! # Realizing the finite RI driver as the ordinary signed-Chen tables -/
namespace SuperPolyChar2.Part55OrdinaryActualTables

open Finset Polynomial Filter UniqueFactorizationMonoid Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b1A
open Part55ChenThreshold Part55ChenDivisorBudgets Part55OrdinaryProfile Part47e
open Part55OrdinaryRosserTable Part55OrdinaryRosserGeometry Part55OrdinaryRosser
open Part55SwitchSieveAssembly Part55SwitchProfile
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

noncomputable def places (z : ℕ) (h : K[X]) : List K[X] :=
  (sievePlaces z h).toList.mergeSort (fun p q => decide (q.natDegree≤p.natDegree))

theorem places_mem {z : ℕ} {h p : K[X]} : p ∈ places z h ↔ p ∈ sievePlaces z h := by
  rw [places,(List.mergeSort_perm _ _).mem_iff]
  simp

theorem places_nodup (z : ℕ) (h : K[X]) : (places z h).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

theorem places_sorted (z : ℕ) (h : K[X]) :
    (places z h).Pairwise (fun p q=>q.natDegree≤p.natDegree) := by
  have a : (places z h).Pairwise (fun p q=>decide (q.natDegree≤p.natDegree) = true) :=
    List.pairwise_mergeSort (le:=fun (p q : K[X]) => decide (q.natDegree≤p.natDegree)) (fun p q r hp hq => decide_eq_true (le_trans (of_decide_eq_true hq) (of_decide_eq_true hp)))
      (fun p q => by rcases le_total p.natDegree q.natDegree with l | l <;> simp [l]) (sievePlaces z h).toList
  exact a.imp (fun h=>of_decide_eq_true h)

private theorem facts {z : ℕ} {h p : K[X]} (hp : p∈places z h) :
    p.Monic ∧ Irreducible p ∧ p.natDegree<z ∧ IsCoprime p h := by
  have H := places_mem.mp hp
  rw [sievePlaces_filter] at H
  obtain ⟨A,B,_⟩ := mem_filter.mp H
  obtain ⟨M,I,Z⟩ := mem_allPlaces.mp A
  exact ⟨M,I,Z,I.coprime_iff_not_dvd.mpr B⟩

noncomputable def band (n : ℕ) : Finset K[X] :=
  (smoothPrimesK K (yDegree n)).filter
    (fun p => zDegree n ≤ p.natDegree ∧ p.natDegree < yDegree n)

theorem band_mem {n : ℕ} {p : K[X]} :
    p ∈ band (K:=K) n ↔ p.Monic ∧ Irreducible p ∧ zDegree n ≤ p.natDegree ∧ p.natDegree < yDegree n := by
  rw [band,mem_filter]
  constructor
  · rintro ⟨f,z,y⟩
    have v := mem_smoothPrimesK.mp f
    exact ⟨v.1,v.2.2.2,z,y⟩
  · rintro ⟨m,i,z,y⟩
    exact ⟨mem_smoothPrimesK.mpr ⟨m,i.natDegree_pos,y.le,i⟩,z,y⟩

noncomputable def actualTables (h : K[X]) (n : ℕ) : Tables K where
  lowerSupport := support (places (zDegree n) h) (ordinaryLevelDegree n) false
  band := band n
  upperSupport p := support (places (zDegree n) h) (ordinaryLevelDegree n-p.natDegree) true
  lowerCoeff := coefficient (places (zDegree n) h) (ordinaryLevelDegree n) false
  upperCoeff p := coefficient (places (zDegree n) h) (ordinaryLevelDegree n-p.natDegree) true

private theorem row (h : K[X]) {z D : ℕ} (zd : z<D) {b : Bool} {m : K[X]}
    (hm : m∈support (places z h) D b) :
    Small z m ∧ Squarefree m ∧ IsCoprime m h ∧ m.natDegree<D := by
  obtain ⟨L,hL,rfl⟩ := mem_image.mp hm
  obtain ⟨L0,w⟩ := mem_filter.mp hL
  have sub := List.mem_sublists'.mp (List.mem_toFinset.mp L0)
  have H p (hp : p∈L) := facts (sub.subset hp)
  exact row_arithmetic h (by omega) L (sub.nodup (places_nodup _ _))
    (fun p hp => (H p hp).2.1) (fun p hp => (H p hp).1)
    (fun p hp => (H p hp).2.2.1) (fun p hp => (H p hp).2.2.2)
    ((places_sorted _ _).sublist sub) (fun p hp => (H p hp).2.2.1.trans zd) b w

theorem actual_good (h : K[X]) {n : ℕ} (nn : 100≤n) :
    (actualTables h n).Good (zDegree n) (yDegree n) := by
  have low : zDegree n<ordinaryLevelDegree n := by unfold zDegree ordinaryLevelDegree; omega
  have I p (hp : p∈places (zDegree n) h) := (facts hp).2.1
  have M p (hp : p∈places (zDegree n) h) := (facts hp).1
  refine ⟨fun m hm => (row h low hm).1, fun _ => band_mem,
    fun p hp m hm => (row h (marked_row_schedule nn (band_mem.mp hp).2.2.2) hm).1,
    fun m hm => coefficient_bound _ (places_nodup _ _) I M hm,
    fun p _ m hm => coefficient_bound _ (places_nodup _ _) I M hm⟩

theorem actual_reduced (h : K[X]) {n : ℕ} (nn : 100≤n)
    (hn : h≠0) (hd : h.natDegree < zDegree n)
    (m : K[X]) (hm : m∈(actualTables h n).support) :
    m.Monic ∧ Squarefree m ∧ IsCoprime (-h) m ∧ m.natDegree ≤ ordinaryLevelDegree n := by
  have low : zDegree n<ordinaryLevelDegree n := by unfold zDegree ordinaryLevelDegree; omega
  refine reduced_support (actualTables h n) h (actual_good h nn) ?_ ?_ ?_ m hm
  · intro m hm
    obtain ⟨_,a,b,c⟩ := row h low hm
    exact ⟨a,b,c.le⟩
  · intro p hp
    obtain ⟨_,i,d,_⟩ := band_mem.mp hp
    exact i.coprime_iff_not_dvd.mpr (fun div => not_lt_of_ge (natDegree_le_of_dvd div hn) (hd.trans_le d))
  · intro p hp m hm
    obtain ⟨_,_,_,d⟩ := band_mem.mp hp
    obtain ⟨_,a,b,c⟩ := row h (marked_row_schedule nn d) hm
    exact ⟨a,b,by omega⟩

private theorem bracket_form (h : K[X]) (z D : ℕ) (b : Bool) {x : K[X]} (xn : x≠0) :
    Part55ChenDivisorBudgets.divisorWeight (support (places z h) D b) (coefficient (places z h) D b) x =
      riMass natDegree D 0 b (hitList (places z h) x) := by
  unfold Part55ChenDivisorBudgets.divisorWeight
  rw [←sum_filter]
  exact polynomial_divisor_sum _ (places_nodup _ _) (fun p hp=>(facts hp).2.1) (fun p hp=>(facts hp).1) D b xn

theorem actual_brackets (h : K[X]) {n : ℕ} (hd : h.natDegree<n) (hz : zDegree n≤n)
    (units : ∀ p : K[X], p.Monic → Irreducible p → residueUnitCount p≤1 → p∣h)
    {P : K[X]} (pP : P∈monicIrredFinsetK K n) :
    let T := actualTables h n
    T.lower (P+h) ≤ (if Part55Chen.roughFactors (zDegree n) (P+h) then 1 else 0) ∧
    (∀ p ∈ Part55Chen.polyBand (zDegree n) (yDegree n) (P+h),
      0≤T.upper (P+h) p ∧ (Part55Chen.roughFactors (zDegree n) (P+h) → 1≤T.upper (P+h) p)) := by
  obtain ⟨PM,PI,PD⟩ := mem_monicIrredFinsetK_iff.mp pP
  have M : (P+h).Monic := PM.add_of_left (degree_lt_degree (PD ▸ hd))
  have E : (∀ p ∈ places (zDegree n) h, ¬p∣P+h) ↔ Part55Chen.roughFactors (zDegree n) (P+h) := by
    constructor
    · intro clear p pF
      obtain ⟨i,m,v⟩ := (Polynomial.mem_normalizedFactors_iff M.ne_zero).mp pF
      by_contra! d
      have no : ¬p∣h := by
        intro div
        have pv : p∣P := by simpa using dvd_sub v div
        have eq := monic_prime_dvd_prime_eq m PM i.prime PI.prime pv
        exact (not_lt_of_ge hz) (by simpa [eq,PD] using d)
      have u : 1 < residueUnitCount p := by
        by_contra! le
        exact no (units p m i le)
      exact clear p (places_mem.mpr (by
        rw [sievePlaces_filter]
        exact mem_filter.mpr ⟨mem_allPlaces.mpr ⟨m,i,d⟩,no,u⟩)) v
    · intro rough p hp pv
      obtain ⟨m,i,d,_⟩ := facts hp
      exact d.not_ge (rough p ((Polynomial.mem_normalizedFactors_iff M.ne_zero).mpr ⟨i,m,pv⟩))
  constructor
  · change Part55ChenDivisorBudgets.divisorWeight _ _ _ ≤ _
    simp only [actualTables]
    rw [bracket_form h _ _ _ M.ne_zero]
    have B := (polynomial_pointwise (places (zDegree n) h) (ordinaryLevelDegree n) (P+h)).1
    by_cases R : Part55Chen.roughFactors (zDegree n) (P+h)
    · simpa only [ite_eq_left R] using (show _ ≤ (1:ℝ) by simpa only [ite_eq_left (E.mpr R)] using B)
    · have clear : ¬ ∀ p ∈ places (zDegree n) h, ¬p∣P+h := fun h => R (E.mp h)
      simpa only [ite_eq_right R] using (show _ ≤ (0:ℝ) by simpa only [ite_eq_right clear] using B)
  · intro p hp
    have F : p ∈ normalizedFactors (P+h) := Multiset.mem_of_mem_filter (Multiset.mem_toFinset.mp hp)
    obtain ⟨_,pm,pd⟩ := (Polynomial.mem_normalizedFactors_iff M.ne_zero).mp F
    obtain ⟨Q,hQ⟩ := pd
    have Qne : Q≠0 := by intro zero; exact M.ne_zero (by simp [hQ,zero])
    have Qeq : (P+h)/ₘp = Q := by rw [hQ,mul_divByMonic_cancel_left _ pm]
    have B := (polynomial_pointwise (places (zDegree n) h) (ordinaryLevelDegree n-p.natDegree) Q).2
    change 0≤Part55ChenDivisorBudgets.divisorWeight _ _ ((P+h)/ₘp) ∧ (_ → 1≤Part55ChenDivisorBudgets.divisorWeight _ _ ((P+h)/ₘp))
    simp only [actualTables]
    rw [Qeq,bracket_form h _ _ _ Qne]
    constructor
    · exact le_trans (by split <;> norm_num) B
    · intro H
      have clear : ∀ r ∈ places (zDegree n) h, ¬r∣Q :=
        fun r rm dv => (E.mpr H) r rm (by rw [hQ]; exact dvd_mul_of_dvd_right dv p)
      rwa [ite_eq_left clear] at B

end SuperPolyChar2.Part55OrdinaryActualTables

#print axioms SuperPolyChar2.Part55OrdinaryActualTables.actual_good
#print axioms SuperPolyChar2.Part55OrdinaryActualTables.actual_reduced
#print axioms SuperPolyChar2.Part55OrdinaryActualTables.actual_brackets
