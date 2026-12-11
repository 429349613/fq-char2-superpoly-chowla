import SuperPolyChar2.Part55OrdinaryRosserLevel
import SuperPolyChar2.Part55OrdinaryRosserMass

/-! # Actual squarefree polynomial modulus geometry of the RI driver -/
namespace SuperPolyChar2.Part55OrdinaryRosserGeometry

open Finset Polynomial UniqueFactorizationMonoid
open Part55OrdinaryRosser Part55OrdinaryRosserLevel Part55ChenDivisorBudgets Part55ChenThreshold
open scoped Classical

variable {K : Type*} [Field K]

private theorem monic_list_prod (L : List K[X]) (pM : ∀ p ∈ L, p.Monic) :
    L.prod.Monic := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.prod_cons]
    exact (pM p (by simp)).mul (ih (fun q hq => pM q (by simp [hq])))

theorem list_factors (L : List K[X]) (pI : ∀ p ∈ L, Irreducible p)
    (pM : ∀ p ∈ L, p.Monic) : normalizedFactors L.prod = (L : Multiset K[X]) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have I : Irreducible p := pI p (by simp)
    have M : p.Monic := pM p (by simp)
    have T : ∀ q ∈ L, q.Monic := fun q hq=>pM q (by simp [hq])
    rw [List.prod_cons,normalizedFactors_mul I.ne_zero (monic_list_prod L T).ne_zero,
      normalizedFactors_irreducible I,M.normalize_eq_self,
      ih (fun q hq=>pI q (by simp [hq])) T]
    simp

private theorem list_coprime (h : K[X]) (L : List K[X])
    (cop : ∀ p ∈ L, IsCoprime p h) : IsCoprime L.prod h := by
  induction L with
  | nil => exact isCoprime_one_left
  | cons p L ih =>
    rw [List.prod_cons]
    exact (cop p (by simp)).mul_left (ih (fun q hq=>cop q (by simp [hq])))

/-- A chosen RI row is precisely a monic squarefree smooth modulus.
Its local masses use one factor for each distinct selected polynomial. -/
theorem row_arithmetic (h : K[X]) {z D : ℕ} (Dpos : D>0) (L : List K[X])
    (nd : L.Nodup) (pI : ∀ p ∈ L, Irreducible p) (pM : ∀ p ∈ L, p.Monic)
    (pZ : ∀ p ∈ L, p.natDegree<z) (cop : ∀ p ∈ L, IsCoprime p h)
    (sorted : L.Pairwise (fun p q=>q.natDegree≤p.natDegree))
    (single : ∀ p ∈ L, p.natDegree<D) (b : Bool) (w : riCoeff natDegree D 0 b L ≠ 0) :
    Small z L.prod ∧ Squarefree L.prod ∧ IsCoprime L.prod h ∧ L.prod.natDegree<D := by
  have F := list_factors L pI pM
  have M := monic_list_prod L pM
  refine ⟨⟨M,fun q hq=>?_⟩,?_,list_coprime h L cop,
    polynomial_degree_level D Dpos L pM sorted single b w⟩
  · rw [F] at hq
    exact pZ q hq
  · apply (squarefree_iff_nodup_normalizedFactors M.ne_zero).mpr
    rw [F]
    exact nd

theorem marked_row_schedule {n d : ℕ} (_nn : 100 ≤ n) (dy : d < yDegree n) :
    zDegree n < ordinaryLevelDegree n-d := by unfold ordinaryLevelDegree zDegree yDegree at *; omega

theorem marked_degree_budget {n : ℕ} {p : K[X]} (hp : p.Monic) (L : List K[X])
    (monics : ∀ q ∈ L, q.Monic)
    (row : L.prod.natDegree < ordinaryLevelDegree n - p.natDegree) :
    (p*L.prod).natDegree ≤ ordinaryLevelDegree n := by
  rw [hp.natDegree_mul (monic_list_prod L monics)]
  omega

end SuperPolyChar2.Part55OrdinaryRosserGeometry

#print axioms SuperPolyChar2.Part55OrdinaryRosserGeometry.list_factors
#print axioms SuperPolyChar2.Part55OrdinaryRosserGeometry.row_arithmetic
#print axioms SuperPolyChar2.Part55OrdinaryRosserGeometry.marked_degree_budget
