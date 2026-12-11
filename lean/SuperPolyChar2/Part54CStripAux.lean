import SuperPolyChar2.Part54CMajorantRows

/-! # The literal two auxiliary upper RI tables for the Chen transition -/
namespace SuperPolyChar2.Part54CStripAux
open Polynomial Finset
open Part55ChenDivisorBudgets Part55OrdinaryActualTables Part55OrdinaryRosser
open Part55OrdinaryRosserTable Part55OrdinaryRosserGeometry Part55SwitchProfile
open scoped Classical BigOperators

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def auxCut (n : ℕ) : ℕ := n/100
def auxLevel (n : ℕ) : ℕ := n/20

noncomputable def auxSupport (h : K[X]) (n : ℕ) : Finset K[X] :=
  support (places (auxCut n) h) (auxLevel n) true

noncomputable def auxCoeff (h : K[X]) (n : ℕ) (m : K[X]) : ℝ :=
  coefficient (places (auxCut n) h) (auxLevel n) true m

noncomputable def auxWeight (h M : K[X]) (n : ℕ) : ℝ :=
  divisorWeight (auxSupport h n) (auxCoeff h n) M

private theorem facts {z : ℕ} {h p : K[X]} (hp : p∈places z h) :
    p.Monic ∧ Irreducible p ∧ p.natDegree<z ∧ IsCoprime p h := by
  have E := places_mem.mp hp
  rw [sievePlaces_filter] at E
  obtain ⟨A,B,_⟩ := mem_filter.mp E
  obtain ⟨M,I,Z⟩ := mem_allPlaces.mp A
  exact ⟨M,I,Z,I.coprime_iff_not_dvd.mpr B⟩

theorem aux_bracket (h M : K[X]) (n : ℕ) (hM : M≠0) :
    (if ∀ p∈places (auxCut n) h, ¬p∣M then 1 else 0) ≤ auxWeight h M n := by
  unfold auxWeight auxSupport auxCoeff divisorWeight
  rw [←sum_filter,polynomial_divisor_sum _ (places_nodup _ _)
    (fun p hp=>(facts hp).2.1) (fun p hp=>(facts hp).1) _ _ hM]
  exact (polynomial_pointwise _ _ _).2

theorem aux_nonnegative (h M : K[X]) (n : ℕ) (hM : M≠0) :
    0 ≤ auxWeight h M n :=
  (by split <;> norm_num : (0:ℝ) ≤
    if ∀ p∈places (auxCut n) h, ¬p∣M then 1 else 0).trans (aux_bracket h M n hM)

theorem aux_coeff_bound (h : K[X]) {n : ℕ} {m : K[X]} (hm : m∈auxSupport h n) :
    |auxCoeff h n m| ≤ 1 :=
  coefficient_bound _ (places_nodup _ _) (fun _ hp => (facts hp).2.1)
      (fun _ hp => (facts hp).1) hm

theorem aux_support_bound (h : K[X]) {n : ℕ} (nn : 100≤n) {m : K[X]}
    (hm : m∈auxSupport h n) :
    m.Monic ∧ Squarefree m ∧ IsCoprime m h ∧ m.natDegree<auxLevel n := by
  have zd : auxCut n < auxLevel n := by unfold auxCut auxLevel; omega
  obtain ⟨L,hL,rfl⟩ := mem_image.mp hm
  obtain ⟨L0,w⟩ := mem_filter.mp hL
  have sub := List.mem_sublists'.mp (List.mem_toFinset.mp L0)
  have H p (hp : p∈L) := facts (sub.subset hp)
  obtain ⟨small,sq,cop,d⟩ := row_arithmetic h (by omega) L (sub.nodup (places_nodup _ _))
      (fun p hp => (H p hp).2.1) (fun p hp => (H p hp).1)
      (fun p hp => (H p hp).2.2.1) (fun p hp => (H p hp).2.2.2)
      ((places_sorted _ _).sublist sub) (fun p hp => (H p hp).2.2.1.trans zd) true w
  exact ⟨small.1,sq,cop,d⟩


theorem aux_one_of_rough (h M : K[X]) (n z : ℕ) (hM : M≠0)
    (hz : auxCut n ≤ z) (hr : Part46a.Rough z M) :
    1 ≤ auxWeight h M n := by
  have H : ∀ p∈places (auxCut n) h, ¬p∣M := by
    intro p hp hd
    have P := facts hp
    exact (not_lt_of_ge ((hz.trans (hr p
      ((Polynomial.mem_normalizedFactors_iff hM).mpr ⟨P.2.1,P.1,hd⟩))))) P.2.2.1
  simpa only [ite_eq_left H] using aux_bracket h M n hM

end SuperPolyChar2.Part54CStripAux
#print axioms SuperPolyChar2.Part54CStripAux.aux_bracket
#print axioms SuperPolyChar2.Part54CStripAux.aux_coeff_bound
#print axioms SuperPolyChar2.Part54CStripAux.aux_support_bound
#print axioms SuperPolyChar2.Part54CStripAux.aux_one_of_rough
