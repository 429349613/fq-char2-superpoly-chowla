import SuperPolyChar2.Part55OrdinaryActualModel
import SuperPolyChar2.Part55OrdinaryDegreeMeasure
import SuperPolyChar2.Part55OrdinaryRILowSource

/-! # Euler windows and prime mass of actual equal-degree RI suffixes -/
namespace SuperPolyChar2.Part55OrdinaryRIWindows

open Set Finset Polynomial Filter Part47e Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open Part55SwitchProfile Part55SwitchSieveAssembly Part55OrdinaryActualTables
open Part55OrdinaryRosserMass Part55OrdinaryRINormalized Part55OrdinaryDegreeMeasure
open Part55OrdinaryMertensWindow
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

def IsEulerWindow (h : K[X]) (z : ℕ) (L : List K[X]) : Prop :=
  sievePlaces z h ⊆ L.toFinset ∧ L.toFinset ⊆ sievePlaces (z+1) h

private theorem member {h p : K[X]} {z : ℕ} :
    p ∈ sievePlaces z h ↔ p.Monic ∧ Irreducible p ∧ p.natDegree<z ∧
      ¬p∣h ∧ 1<residueUnitCount p := by
  rw [sievePlaces_filter,mem_filter,mem_allPlaces]
  tauto

theorem start_window (h : K[X]) (z : ℕ) : IsEulerWindow h z (places z h) := by
  constructor
  · exact fun p hp => List.mem_toFinset.mpr (places_mem.mpr hp)
  · intro p hp
    obtain ⟨m,i,d,h,w⟩ := member.mp (places_mem.mp (List.mem_toFinset.mp hp))
    exact member.mpr ⟨m,i,by omega,h,w⟩

/-- The actual suffix following any chosen prime includes every strictly
smaller degree, while it may include only part of the current degree
cohort. No artificial degree tie identification occurs. -/
theorem tail_window {h : K[X]} {z : ℕ} {H L : List K[X]} {p : K[X]}
    (is : IsEulerWindow h z (H++p::L))
    (sort : (H++p::L).Pairwise (fun x y => y.natDegree≤x.natDegree)) :
    p.natDegree≤z ∧ IsEulerWindow h p.natDegree L := by
  have pm : p∈sievePlaces (z+1) h :=
    is.2 (List.mem_toFinset.mpr (List.mem_append_right H (by simp)))
  have le : p.natDegree≤z := by have d := (member.mp pm).2.2.1; omega
  obtain ⟨_,sortL,sortH⟩ := List.pairwise_append.mp sort
  refine ⟨le,?_,?_⟩
  · intro q hq
    obtain ⟨m,i,d,nh,u⟩ := member.mp hq
    have zq : q ∈ sievePlaces z h := member.mpr ⟨m,i,d.trans_le le,nh,u⟩
    have M := List.mem_toFinset.mp (is.1 zq)
    rw [List.mem_append,List.mem_cons] at M
    rcases M with hH | e | hL
    · exact (d.not_ge (sortH q hH p (by simp))).elim
    · subst q
      exact (lt_irrefl _ d).elim
    · exact List.mem_toFinset.mpr hL
  · intro q hq
    have hL := List.mem_toFinset.mp hq
    have Hq := is.2 (List.mem_toFinset.mpr (List.mem_append_right H (List.mem_cons_of_mem p hL)))
    obtain ⟨m,i,_,nh,u⟩ := member.mp Hq
    exact member.mpr ⟨m,i,by have z := (List.pairwise_cons.mp sortL).1 q hL; omega,nh,u⟩

private theorem g_range (h : K[X]) {z : ℕ} {p : K[X]} (hp : p ∈ sievePlaces z h) :
    0≤localDensity p ∧ localDensity p<1 := by
  have c : (1:ℝ)<residueUnitCount p := by exact_mod_cast (member.mp hp).2.2.2.2
  exact ⟨by unfold localDensity; positivity,inv_lt_one_of_one_lt₀ c⟩

theorem euler_bounds (h : K[X]) {z : ℕ} {L : List K[X]} (nd : L.Nodup)
    (H : IsEulerWindow h z L) :
    localSieveProduct (z+1) h ≤ euler localDensity L ∧
      euler localDensity L ≤ localSieveProduct z h := by
  unfold localSieveProduct euler
  rw [←List.prod_toFinset _ nd]
  refine ⟨prod_le_prod_of_subset_of_le_one₀ H.2 ?_ ?_,
    prod_le_prod_of_subset_of_le_one₀ H.1 ?_ ?_⟩
  · exact fun p hp => sub_nonneg.mpr (g_range h hp).2.le
  · exact fun p hp _ => sub_le_self _ (g_range h hp).1
  · exact fun p hp => sub_nonneg.mpr (g_range h (H.2 hp)).2.le
  · exact fun p hp _ => sub_le_self _ (g_range h (H.2 hp)).1

/-- Signed-terminal path transition ratio, uniform even for a partial
same-degree cohort, using only the polynomial Mertens window. -/
theorem suffix_ratio (h : K[X]) (hn : h≠0) {ε : ℝ} (ep : 0<ε) :
    ∃ w : ℕ, ∀ d z : ℕ, w≤d → d≤z → ∀ {P Q : List K[X]},
      P.Nodup → Q.Nodup → IsEulerWindow h z P → IsEulerWindow h d Q →
        euler localDensity Q/euler localDensity P ≤ (1+ε)*((z:ℝ)+1)/d := by
  obtain ⟨N,B⟩ := dimension_one_upper_window h hn ε ep
  refine ⟨max 1 N,?_⟩
  intro d z wd dz P Q np nq pW qW
  have Hw : N≤d := (le_max_right _ _).trans wd
  have dp : (0:ℝ)<d := by exact_mod_cast (show 0<d from Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans wd))
  have pp := euler_pos_of_lt_one localDensity (fun p hp => (g_range h (pW.2 (List.mem_toFinset.mpr hp))).2)
  have E := B d (z+1) Hw (by omega)
  rw [Nat.cast_add_one] at E
  have b := mul_le_mul_of_nonneg_left (euler_bounds h nq qW).2 dp.le
  have C := mul_le_mul_of_nonneg_left (euler_bounds h np pW).1
    (show 0≤(1+ε)*((z:ℝ)+1) by positivity)
  apply (div_le_iff₀ pp).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ dp).mpr
  rw [mul_comm (euler localDensity Q)]
  exact b.trans (E.trans C)

theorem cohort_le (h : K[X]) {z d : ℕ} {L : List K[X]} (H : IsEulerWindow h z L) :
    (∑ p ∈ L.toFinset.filter (fun p=>p.natDegree=d),localDensity p) ≤ densityMass K d := by
  unfold densityMass
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨pL,deg⟩ := mem_filter.mp hp
    obtain ⟨m,i,_,_,_⟩ := member.mp (H.2 pL)
    exact mem_monicIrredFinsetK_iff.mpr ⟨m,i,deg⟩
  · intro p pD _
    unfold localDensity
    positivity


/-- Actual total first-choice coefficient at each large degree. The
suffix may differ for every individual prime in a partly consumed cohort;
summing degree multiplicities first has not erased that fact. -/
theorem high_cohort_coefficient (h : K[X]) (hn : h≠0) {ε : ℝ} (ep : 0<ε) :
    ∃ w : ℕ, ∀ d z : ℕ, w≤d → d≤z → ∀ (P : List K[X]) (S : Finset K[X])
      (Q : K[X]→List K[X]), P.Nodup →
      P.Pairwise (fun x y=>y.natDegree≤x.natDegree) → IsEulerWindow h z P →
      (∀ p ∈ S, p.natDegree=d ∧ ∃ H, P=H++p::Q p) →
      (∑ p ∈ S, localDensity p*(euler localDensity (Q p) / euler localDensity P)) ≤
        (1+ε)^2*((z:ℝ)+1)/(d:ℝ)^2 := by
  obtain ⟨w,H⟩ := suffix_ratio h hn ep
  have E := (scaled_mass_tends (K:=K)).eventually_le_const
    (show (1:ℝ)<1+ε by linarith)
  obtain ⟨w',V⟩ := eventually_atTop.mp E
  refine ⟨max 1 (max w w'),?_⟩
  intro d z wd dz P S Q nd sorted is shape
  have dpos : 0<d := Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 (max w w')).trans wd)
  have dp : (0:ℝ)<d := by exact_mod_cast dpos
  have wd1 : w≤d := (le_max_left w w').trans ((le_max_right 1 _).trans wd)
  have wd2 : w'≤d := (le_max_right w w').trans ((le_max_right 1 _).trans wd)
  let A := (1+ε)*((z:ℝ)+1)/d
  have A0 : 0≤A := by dsimp [A]; positivity
  have r (p : K[X]) (hp : p∈S) : euler localDensity (Q p)/euler localDensity P ≤ A := by
    obtain ⟨deg,H0,e⟩ := shape p hp
    have is' : IsEulerWindow h z (H0++p::Q p) := e ▸ is
    have sorted' : (H0++p::Q p).Pairwise (fun x y=>y.natDegree≤x.natDegree) := e ▸ sorted
    have nq : (Q p).Nodup := (List.nodup_cons.mp (List.nodup_append.mp (e ▸ nd)).2.1).2
    have qW := (tail_window is' sorted').2
    rw [deg] at qW
    exact H d z wd1 dz nd nq is qW
  have sub : S ⊆ P.toFinset.filter (fun p => p.natDegree=d) := by
    intro p hp
    obtain ⟨deg,H0,e⟩ := shape p hp
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (e ▸ List.mem_append_right H0 (by simp)),deg⟩
  have M : (∑ p ∈ S, localDensity p) ≤ densityMass K d :=
    (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => by unfold localDensity; positivity)).trans (cohort_le h is)
  have D : densityMass K d ≤ (1+ε)/d := by
    apply (le_div_iff₀ dp).mpr
    rw [mul_comm]
    exact V d wd2
  calc _ ≤ ∑ p ∈ S, localDensity p*A :=
         sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (r p hp) (by unfold localDensity; positivity)
       _ = (∑ p ∈ S, localDensity p)*A := by rw [sum_mul]
       _ ≤ ((1+ε)/d)*A := mul_le_mul_of_nonneg_right (M.trans D) A0
       _ = _ := by dsimp [A]; field_simp
end SuperPolyChar2.Part55OrdinaryRIWindows

#print axioms SuperPolyChar2.Part55OrdinaryRIWindows.tail_window
#print axioms SuperPolyChar2.Part55OrdinaryRIWindows.suffix_ratio
#print axioms SuperPolyChar2.Part55OrdinaryRIWindows.cohort_le

#print axioms SuperPolyChar2.Part55OrdinaryRIWindows.high_cohort_coefficient
