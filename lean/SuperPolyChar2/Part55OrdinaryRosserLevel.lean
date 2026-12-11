import SuperPolyChar2.Part55OrdinaryRosser

/-! # Level geometry of actual degree-ordered RI supports -/
namespace SuperPolyChar2.Part55OrdinaryRosserLevel

open Part55OrdinaryRosser Polynomial
open scoped Classical

private theorem checked_degree {α : Type*} (d : α → ℕ) (D : ℕ) (L : List α) :
    ∀ a, L ≠ [] → L.Pairwise (fun p q => d q ≤ d p) →
      allowed d D a true L → a+(L.map d).sum < D := by
  induction L using List.twoStepInduction with
  | nil => intro a h; exact (h rfl).elim
  | singleton p =>
    intro a _ _ h
    have hp := (show admitted d D a true p ∧ _ from h).1 rfl
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    omega
  | cons_cons p q L ih _ =>
    intro a _ sorted h
    have hpq : d q≤d p := (List.pairwise_cons.mp sorted).1 _ (by simp)
    have hp := (show admitted d D a true p ∧ _ from h).1 rfl
    have tail : allowed d D (a+d p+d q) true L := h.2.2
    simp only [List.map_cons,List.sum_cons]
    by_cases e : L=[]
    · subst L
      simp only [List.map_nil,List.sum_nil,add_zero]
      omega
    · have T := ih (a+d p+d q) e
        (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).2 tail
      omega

/-- The total degree of either finite support is inside the prescribed
level. In the lower sieve a singleton is unchecked; hence the explicit
individual degree cap. -/
theorem degree_level {α : Type*} (d : α → ℕ) (D : ℕ) (Dpos : D>0)
    (L : List α) (sorted : L.Pairwise (fun p q => d q≤d p))
    (single : ∀ p ∈ L, d p<D) (b : Bool) (a : allowed d D 0 b L) :
    (L.map d).sum < D := by
  cases L with
  | nil => simpa using Dpos
  | cons p L =>
    cases b
    · have t : allowed d D (d p) true L := by simpa only [zero_add,Bool.not_false] using a.2
      cases L with
      | nil => simpa using single p (by simp)
      | cons q L =>
        simpa only [List.map_cons,List.sum_cons] using
          checked_degree d D (q::L) (d p) (by simp) (List.pairwise_cons.mp sorted).2 t
    · simpa only [zero_add] using checked_degree d D (p::L) 0 (by simp) sorted a

private theorem list_monic {K : Type*} [Field K] (L : List K[X])
    (monics : ∀ p ∈ L, p.Monic) : L.prod.Monic := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.prod_cons]
    exact (monics p (by simp)).mul (ih (fun q hq => monics q (by simp [hq])))

theorem product_degree {K : Type*} [Field K] (L : List K[X])
    (monics : ∀ p ∈ L, p.Monic) : L.prod.natDegree = (L.map natDegree).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have tail : ∀ q ∈ L, q.Monic := fun q hq=>monics q (by simp [hq])
    rw [List.prod_cons,(monics p (by simp)).natDegree_mul (list_monic L tail),ih tail]
    rfl

theorem polynomial_degree_level {K : Type*} [Field K] (D : ℕ) (Dpos : D>0)
    (L : List K[X]) (monics : ∀ p ∈ L, p.Monic)
    (sorted : L.Pairwise (fun p q => q.natDegree≤p.natDegree))
    (single : ∀ p ∈ L, p.natDegree<D) (b : Bool) (w : riCoeff natDegree D 0 b L ≠ 0) :
    L.prod.natDegree<D := by
  rw [product_degree L monics]
  apply degree_level natDegree D Dpos L sorted single b
  by_contra no
  exact w (by simp [riCoeff,no])

end SuperPolyChar2.Part55OrdinaryRosserLevel

#print axioms SuperPolyChar2.Part55OrdinaryRosserLevel.degree_level
#print axioms SuperPolyChar2.Part55OrdinaryRosserLevel.polynomial_degree_level
