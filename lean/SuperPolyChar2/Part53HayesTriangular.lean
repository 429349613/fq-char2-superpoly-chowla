import SuperPolyChar2.Part53HayesPhase

/-! # Triangular selection in the square-zero Hayes subgroup -/
namespace SuperPolyChar2.Part53HayesTriangular
open Polynomial Finset Part53HayesPhase
open scoped Classical
variable {K : Type*} [Field K]

/-- Multiplication by a high pure digit reads only the visible triangular
prefix of the coefficient vector. -/
theorem pure_high_digit (P : K[X]) (beta : ℕ → K) {k i : ℕ} (ik : i≤k) :
    linearDigits k beta (P*X^(k-i)) =
      ∑ a∈range (i+1),beta (k-i+a)*P.coeff a := by
  unfold linearDigits
  simp only [Polynomial.coeff_mul_X_pow']
  simp_rw [mul_ite,mul_zero]
  rw [←sum_filter]
  refine sum_bij' (fun j _ => j-(k-i)) (fun a _ => k-i+a) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨l,r⟩ := mem_filter.mp hj
    rw [mem_range] at l ⊢
    omega
  · intro a ha
    rw [mem_range] at ha
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  · intro j hj
    have h := (mem_filter.mp hj).2
    omega
  · intro a _
    omega
  · intro j hj
    have h := (mem_filter.mp hj).2
    rw [show k-i+(j-(k-i))=j by omega]

/-- Matching the subgroup additive characters pins consecutive low
digits. The top nonzero beta is the pivot at every step. -/
theorem matched_prefix (P Q : K[X]) (beta : ℕ → K) {k m : ℕ} (mle : m≤k)
    (top : beta k≠0)
    (matched : ∀ i≤m, linearDigits k beta (P*X^(k-i)) =
      linearDigits k beta (Q*X^(k-i))) :
    ∀ i≤m, P.coeff i=Q.coeff i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro im
    have ik := im.trans mle
    have E := matched i im
    rw [pure_high_digit P beta ik,pure_high_digit Q beta ik,sum_range_succ,sum_range_succ] at E
    have hsum : ∑ a∈range i,beta (k-i+a)*P.coeff a =
        ∑ a∈range i,beta (k-i+a)*Q.coeff a := by
      apply sum_congr rfl
      intro a ha
      have ai := mem_range.mp ha
      rw [ih a ai (ai.le.trans im)]
    rw [hsum,show k-i+i=k by omega] at E
    exact mul_left_cancel₀ top (add_left_cancel E)

/-- A nontrivial additive character distinguishes field coefficients once
all scalar multiples are tested, even when the character has a kernel. -/
theorem scalar_separation (psi : K → ℂ) (add : ∀ x y, psi (x+y)=psi x*psi y)
    (nontrivial : ∃ z, psi z≠psi 0) {u v : K} (e : ∀ c,psi (u*c)=psi (v*c)) : u=v := by
  by_contra ne
  obtain ⟨z,hz⟩ := nontrivial
  let c := z/(u-v)
  have test : psi ((u-v)*c)=psi 0 := by
    rw [sub_mul,sub_eq_add_neg,add,e c,←add,add_neg_cancel]
  have eq : (u-v)*c=z := by dsimp [c]; rw [mul_comm,div_mul_cancel₀ _ (sub_ne_zero.mpr ne)]
  exact hz (eq ▸ test)

theorem linearDigits_mul_C (k : ℕ) (beta : ℕ→K) (P : K[X]) (c : K) :
    linearDigits k beta (P*C c)=linearDigits k beta P*c := by
  unfold linearDigits
  rw [sum_mul]
  exact sum_congr rfl fun j _ => by rw [coeff_mul_C,mul_assoc]

/-- Equality on the scaled high-digit subgroup characters is sufficient
for the actual prefix condition; there is no injectivity assumption
on an individual additive-character value. -/
theorem matched_prefix_character (P Q : K[X]) (beta : ℕ→K) {k m : ℕ} (mle : m≤k)
    (top : beta k≠0) (psi : K→ℂ) (add : ∀ x y, psi (x+y)=psi x*psi y)
    (nontrivial : ∃ z, psi z≠psi 0)
    (matched : ∀ i≤m, ∀ c : K,
      psi (linearDigits k beta (P*X^(k-i)*C c)) =
      psi (linearDigits k beta (Q*X^(k-i)*C c))) :
    ∀ i≤m, P.coeff i=Q.coeff i := by
  apply matched_prefix P Q beta mle top
  intro i hi
  apply scalar_separation psi add nontrivial
  intro c
  simpa only [linearDigits_mul_C] using matched i hi c

end SuperPolyChar2.Part53HayesTriangular
#print axioms SuperPolyChar2.Part53HayesTriangular.pure_high_digit
#print axioms SuperPolyChar2.Part53HayesTriangular.matched_prefix
#print axioms SuperPolyChar2.Part53HayesTriangular.matched_prefix_character
