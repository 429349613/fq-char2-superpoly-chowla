import SuperPolyChar2.Part56StepanovNorm
import SuperPolyChar2.Part56StepanovRows

/-! # Actual coefficient grouping and rational degree of the Stepanov phase -/
namespace SuperPolyChar2.Part56StepanovAuxInfinity
open Polynomial Finset Part56StepanovNorm Part56StepanovRows
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

theorem phase_denominator_monic :
    (denominator K).Monic := by
  have hx : ((X:K[X])+1).Monic := monic_X.add_of_left (by simp)
  exact monic_X.mul hx

theorem phase_denominator_exact_degree : (denominator K).natDegree=2 := by
  have h : ((X:K[X])+1).natDegree=1 := by
    rw [natDegree_add_eq_left_of_degree_lt (by simp)]
    simp
  unfold denominator
  rw [natDegree_mul X_ne_zero (fun q => (show ((X:K[X])+1).Monic from monic_X.add_of_left
    (by simp)).ne_zero q)]
  simp [h]

theorem phase_cleared_exact_degree (a b c e : K) (hc : c≠0) :
    (clearedPhase a b c e).natDegree=3 := by
  let R := C a*(X+1)+C b*X+C e*denominator K
  let M := C c*X*denominator K
  have de : (denominator K).natDegree=2 := phase_denominator_exact_degree
  have de0 : (denominator K)≠0 := phase_denominator_monic.ne_zero
  have dM : M.natDegree=3 := by
    dsimp [M]
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc) X_ne_zero) de0,
      natDegree_C_mul hc,natDegree_X,de]
  have hX1 : ((X:K[X])+1).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  have hR : R.natDegree ≤ 2 := by
    dsimp only [R]
    apply (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · apply (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_mul_le_of_le (show (C a).natDegree≤0 by simp) hX1).trans (by decide)
      · exact (natDegree_mul_le_of_le (show (C b).natDegree≤0 by simp) (by simp : (X:K[X]).natDegree≤1)).trans (by decide)
    · exact natDegree_mul_le_of_le (show (C e).natDegree≤0 by simp) de.le
  have E : clearedPhase a b c e=M+R := by unfold clearedPhase; dsimp [M,R]; ring
  rw [E,natDegree_add_eq_left_of_natDegree_lt (by omega),dM]

/-- The actual rational function of the cleared order-zero jet. -/
def phase (a b c e : K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (clearedPhase a b c e) /
    algebraMap K[X] (RatFunc K) (denominator K)

theorem phase_degree_one (a b c e : K) (hc : c≠0) :
    (phase a b c e).intDegree=1 := by
  have hp : clearedPhase a b c e≠0 := by
    intro h
    have d := phase_cleared_exact_degree a b c e hc
    rw [h,natDegree_zero] at d
    omega
  have hden : denominator K≠0 := phase_denominator_monic.ne_zero
  have inj := IsFractionRing.injective K[X] (RatFunc K)
  have hp' : algebraMap K[X] (RatFunc K) (clearedPhase a b c e)≠0 :=
    fun h => hp (inj (by simpa using h))
  have hd' : algebraMap K[X] (RatFunc K) (denominator K)≠0 :=
    fun h => hden (inj (by simpa using h))
  rw [phase,RatFunc.intDegree_div hp' hd',RatFunc.intDegree_polynomial,
    RatFunc.intDegree_polynomial,phase_cleared_exact_degree a b c e hc,
    phase_denominator_exact_degree]
  decide

def coeffPoly {B : ℕ} (v : Fin (B+1) → K) : K[X] := ∑ j, monomial j.val (v j)

theorem coeff_coeffPoly {B : ℕ} (v : Fin (B+1) → K) (k : Fin (B+1)) :
    (coeffPoly v).coeff k.val = v k := by
  unfold coeffPoly
  rw [finsetSum_coeff, sum_eq_single k]
  · simp
  · intro j _ hj
    have e : k.val ≠ j.val := fun e => hj (Fin.ext e.symm)
    simp [coeff_monomial,e]
  · simp

theorem coeffPoly_degree {B : ℕ} (v : Fin (B+1) → K) : (coeffPoly v).natDegree ≤ B := by
  unfold coeffPoly
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_monomial_le (v j)).trans (Nat.lt_succ_iff.mp j.isLt)

theorem coeffPoly_injective {B : ℕ} : Function.Injective (coeffPoly (K:=K) (B:=B)) := by
  intro u v h
  funext i
  exact (coeff_coeffPoly u i).symm.trans ((congrArg (fun R : K[X] => R.coeff i.val) h).trans
    (coeff_coeffPoly v i))

def coeffs {A B : ℕ} (w : (Fin (A+1) × Fin (B+1) × Fin 2 × Fin 2) → K)
    (i : Fin (A+1) × Fin 2) : RatFunc K × RatFunc K :=
  (algebraMap K[X] (RatFunc K) (coeffPoly (fun j => w (i.1,j,i.2,0))),
   algebraMap K[X] (RatFunc K) (coeffPoly (fun j => w (i.1,j,i.2,1))))

theorem coeffs_exist {A B : ℕ} {w : (Fin (A+1) × Fin (B+1) × Fin 2 × Fin 2) → K}
    (hw : w≠0) : ∃ i, coeffs w i≠0 := by
  by_contra! h
  apply hw
  funext t
  obtain ⟨i,j,k,l⟩ := t
  have H := h (i,k)
  have e0 : coeffPoly (fun j => w (i,j,k,0))=0 := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    simpa [coeffs] using congrArg Prod.fst H
  have e1 : coeffPoly (fun j => w (i,j,k,1))=0 := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    simpa [coeffs] using congrArg Prod.snd H
  fin_cases l
  · simpa [coeff_coeffPoly] using congrArg (fun R : K[X] => R.coeff j.val) e0
  · simpa [coeff_coeffPoly] using congrArg (fun R : K[X] => R.coeff j.val) e1

theorem coeffs_norm_bound {A B : ℕ} (w : (Fin (A+1) × Fin (B+1) × Fin 2 × Fin 2) → K)
    (i : Fin (A+1) × Fin 2) {f : RatFunc K} (hf : f.intDegree=1)
    (hi : coeffs w i≠0) : (norm f (coeffs w i)).intDegree ≤ 2*(B:ℤ)+1 := by
  let p := coeffs w i
  have h0 : p.1.intDegree≤B := by
    change (algebraMap K[X] (RatFunc K) (coeffPoly (fun j => w (i.1,j,i.2,0)))).intDegree≤B
    rw [RatFunc.intDegree_polynomial]
    exact_mod_cast coeffPoly_degree (fun j => w (i.1,j,i.2,0))
  have h1 : p.2.intDegree≤B := by
    change (algebraMap K[X] (RatFunc K) (coeffPoly (fun j => w (i.1,j,i.2,1)))).intDegree≤B
    rw [RatFunc.intDegree_polynomial]
    exact_mod_cast coeffPoly_degree (fun j => w (i.1,j,i.2,1))
  change (norm f p).intDegree ≤ _
  change p≠0 at hi
  obtain ⟨x,y⟩ := p
  change x.intDegree≤B at h0
  change y.intDegree≤B at h1
  change (x,y)≠0 at hi
  by_cases hx : x=0
  · subst x
    have hy : y≠0 := fun h => hi (by simp [h])
    rw [norm_degree_right hf hy]; omega
  · by_cases hy : y=0
    · subst y
      rw [norm_degree_left hx]; omega
    · rw [(norm_degree_both hf hx hy).2]
      exact max_le (by omega) (by omega)

variable [CharP K 2]

def auxiliary {A B : ℕ} (f : RatFunc K) (q : ℕ)
    (w : (Fin (A+1) × Fin (B+1) × Fin 2 × Fin 2) → K) : RatFunc K × RatFunc K :=
  ∑ j : Fin (A+1) × Fin 2, if coeffs w j=0 then 0 else
    mulPair f (lowPair j.1.val j.2) (powPair f (coeffs w j) q)

theorem actual_auxiliary_norm {A B q : ℕ} (hq : 2*(A+1)=q)
    {f : RatFunc K} (hf : f.intDegree=1)
    {w : (Fin (A+1) × Fin (B+1) × Fin 2 × Fin 2) → K} (hw : w≠0) :
    norm f (auxiliary f q w)≠0 ∧ (norm f (auxiliary f q w)).intDegree ≤
      2*(A:ℤ)+1+(q:ℤ)*(2*(B:ℤ)+1) := by
  exact ⟨auxiliary_norm_nonzero hf hq (coeffs w) (coeffs_exist hw),
    auxiliary_norm_degree_upper hf hq (coeffs w) (coeffs_exist hw) (fun j h=>coeffs_norm_bound w j hf h)⟩

end
end SuperPolyChar2.Part56StepanovAuxInfinity
#print axioms SuperPolyChar2.Part56StepanovAuxInfinity.phase_degree_one
#print axioms SuperPolyChar2.Part56StepanovAuxInfinity.actual_auxiliary_norm
