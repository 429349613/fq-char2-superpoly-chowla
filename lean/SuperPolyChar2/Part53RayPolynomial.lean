import SuperPolyChar2.Part53RaySeries

/-! # The finite polynomial associated to a nonprincipal joint ray character -/
namespace SuperPolyChar2.Part53RayPolynomial
open Polynomial Finset Char2Chowla.Part27a1
open Part53HayesUnits Part53RaySeries
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

local instance monicFintype (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n

def rayValue (M : K[X]) (k : ℕ) (chi : Ray M k→*ℂ)
    (P : K[X]) (hP : P.Monic) : ℂ :=
  (point M k P.natDegree ⟨P,hP,rfl⟩).elim 0 chi

omit [Fintype K] in
theorem value_mul (M : K[X]) (k : ℕ) (chi : Ray M k→*ℂ)
    {P Q : K[X]} (hP : P.Monic) (hQ : Q.Monic) :
    rayValue M k chi (P*Q) (hP.mul hQ) =
      rayValue M k chi P hP*rayValue M k chi Q hQ := by
  unfold rayValue point
  by_cases p : IsUnit (AdjoinRoot.mk M P)
  · by_cases q : IsUnit (AdjoinRoot.mk M Q)
    · have pq : IsUnit (AdjoinRoot.mk M (P*Q)) := by rw [map_mul]; exact p.mul q
      simp only [dite_eq_left p,dite_eq_left q,dite_eq_left pq,Option.elim_some,←map_mul]
      congr 1
      apply Prod.ext
      · apply Units.ext
        change (pq.unit : AdjoinRoot M)=
          (p.unit : AdjoinRoot M)*(q.unit : AdjoinRoot M)
        rw [pq.unit_spec,p.unit_spec,q.unit_spec,map_mul]
      · exact reverseUnit_mul k hP hQ
    · have pq : ¬IsUnit (AdjoinRoot.mk M (P*Q)) := by
        rw [map_mul,IsUnit.mul_iff]
        exact fun v => q v.2
      simp only [dite_eq_left p,dite_eq_right q,dite_eq_right pq,Option.elim_some,
        Option.elim_none,mul_zero]
  · have pq : ¬IsUnit (AdjoinRoot.mk M (P*Q)) := by
      rw [map_mul,IsUnit.mul_iff]
      exact fun v => p v.1
    simp only [dite_eq_right p,dite_eq_right pq,Option.elim_none,zero_mul]

def coeffRay (M : K[X]) (k : ℕ) (chi : Ray M k→*ℂ) (n : ℕ) : ℂ :=
  ∑ P : MonicDegK K n,(point M k n P).elim 0 chi

def rayPolynomial (M : K[X]) (k : ℕ) (chi : Ray M k→*ℂ) : ℂ[X] :=
  ∑ m∈range (M.natDegree+k),monomial m (coeffRay M k chi m)

theorem coeff_rayPolynomial {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k→*ℂ) (non : ∃ g,chi g≠1) (n : ℕ) :
    (rayPolynomial M k chi).coeff n=coeffRay M k chi n := by
  classical
  by_cases h : n<M.natDegree+k
  · unfold rayPolynomial
    simp only [finsetSum_coeff,coeff_monomial]
    rw [sum_eq_single n]
    · simp
    · intro b _ e
      simp [Ne.symm e]
    · intro e
      exact (e (mem_range.mpr h)).elim
  · rw [show coeffRay M k chi n=0 from coefficient_zero hm (le_of_not_gt h) chi non]
    unfold rayPolynomial
    simp only [finsetSum_coeff,coeff_monomial]
    apply sum_eq_zero
    intro b hb
    have e : n≠b := by
      intro E
      exact h (E.symm ▸ mem_range.mp hb)
    simp [e]

end
end SuperPolyChar2.Part53RayPolynomial
#print axioms SuperPolyChar2.Part53RayPolynomial.value_mul
#print axioms SuperPolyChar2.Part53RayPolynomial.coeff_rayPolynomial

