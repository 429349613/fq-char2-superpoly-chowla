import SuperPolyChar2.Part56StepanovLinearSystem

/-! # Actual cleared coefficient polynomials for the three-pole phase

These polynomials are formed without rational valuations. They are the
rows intended for the linear system. Their degree bounds are proved
here; identifying the specialized coefficients with root jets is a
separate claim.
-/
namespace SuperPolyChar2.Part56StepanovRows

open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K]

noncomputable def denominator (K : Type*) [Field K] : K[X] := X*(X+1)

private theorem C_degree (a : K) : (C a).natDegree ≤ 0 := by simp
private theorem X_degree : (X:K[X]).natDegree ≤ 1 := by simp

private theorem xadd_degree : ((X:K[X])+1).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (by simp)

theorem denominator_degree : (denominator K).natDegree ≤ 2 :=
  natDegree_mul_le_of_le (by simp) xadd_degree

/-- Clearing f(x)=a/x+b/(x+1)+c*x+e at order zero by d=x(x+1). -/
noncomputable def clearedPhase (a b c e : K) : K[X] :=
  C a*(X+1)+C b*X+C c*X*denominator K+C e*denominator K

theorem clearedPhase_degree (a b c e : K) :
    (clearedPhase a b c e).natDegree ≤ 3 := by
  unfold clearedPhase
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_mul_le_of_le (C_degree a) xadd_degree).trans (by decide)
      · exact (natDegree_mul_le_of_le (C_degree b) X_degree).trans (by decide)
    · exact natDegree_mul_le_of_le (natDegree_mul_le_of_le (C_degree c) X_degree) denominator_degree
  · exact (natDegree_mul_le_of_le (C_degree e) denominator_degree).trans (by decide)

/-- The positive Hasse coefficient of the rational phase, cleared
by (x(x+1))^(2j). In characteristic two the reciprocal signs are +. -/
noncomputable def clearedF (a b c : K) (j : ℕ) : K[X] :=
  C a*X^(j-1)*(X+1)^(2*j)+C b*X^(2*j)*(X+1)^(j-1)+
    if j=1 then C c*denominator K^2 else 0

theorem clearedF_degree (a b c : K) (j : ℕ) :
    (clearedF a b c j).natDegree ≤ 4*j := by
  unfold clearedF
  have dx (n : ℕ) : ((X:K[X])^n).natDegree ≤ n := by simp
  have dy (n : ℕ) : (((X:K[X])+1)^n).natDegree ≤ n :=
    (natDegree_pow_le_of_le n xadd_degree).trans (by simp)
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (C_degree a) (dx (j-1))) (dy (2*j))).trans (by omega)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (C_degree b) (dx (2*j))) (dy (j-1))).trans (by omega)
  · split_ifs with H
    · subst j
      exact natDegree_mul_le_of_le (C_degree c) (natDegree_pow_le_of_le 2 denominator_degree)
    · simp

/-- Polynomial numerator recursion for the positive ordinate jet.
The even term is the square of the lower numerator; the chosen
denominator means that no additional clearing is needed. -/
noncomputable def clearedG (a b c : K) (j : ℕ) : K[X] :=
  if j=0 then 0 else
    if j%2=0 then clearedF a b c j+(clearedG a b c (j/2))^2 else clearedF a b c j
termination_by j
decreasing_by omega

theorem clearedG_degree (a b c : K) (j : ℕ) :
    (clearedG a b c j).natDegree ≤ 4*j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [clearedG]
    split_ifs with h0 hE
    · simp
    · refine (natDegree_add_le _ _).trans (max_le (clearedF_degree a b c j) ?_)
      exact (natDegree_pow_le_of_le 2 (ih (j/2) (by omega))).trans (by omega)
    · exact clearedF_degree a b c j

/-- Explicit coefficient of T^m in (x+T)^i. -/
noncomputable def lowH (K : Type*) [Field K] (i m : ℕ) : K[X] :=
  C ((i.choose m : ℕ):K)*X^(i-m)

theorem lowH_degree (i m : ℕ) : (lowH K i m).natDegree ≤ i :=
  (natDegree_mul_le_of_le (C_degree ((i.choose m : ℕ):K))
    (show ((X:K[X])^(i-m)).natDegree ≤ i-m by simp)).trans (by omega)

private noncomputable def rowBase (a b c e : K)
    (m i j : ℕ) (k l tag : Fin 2) : K[X] :=
  if k.val+l.val=2 ∧ tag=0 then
    lowH K i m*X^j*denominator K^(2*m)*clearedPhase a b c e
  else if (k.val+l.val=2 ∧ tag=1) ∨ k.val+l.val=tag.val then
    lowH K i m*X^j*denominator K^(2*m+1)
  else 0

/-- A cleared component in the 1,y basis, where k is the low y
exponent, l is the q-power y exponent after rational specialization,
and tag chooses the constant or y component. -/
noncomputable def clearedRow (a b c e : K)
    (m i j : ℕ) (k l tag : Fin 2) : K[X] :=
  rowBase a b c e m i j k l tag+
    if k=1 ∧ l=tag then
      ∑ v∈range m, lowH K i (m-(v+1))*X^j *
        clearedG a b c (v+1)*denominator K^(2*m+1-2*(v+1))
    else 0

theorem clearedRow_degree (a b c e : K) (m i j : ℕ) (k l tag : Fin 2) :
    (clearedRow a b c e m i j k l tag).natDegree ≤ i+j+4*m+3 := by
  have h (v : ℕ) : (lowH K i v*X^j).natDegree ≤ i+j :=
    natDegree_mul_le_of_le (lowH_degree _ _) (by simp)
  have d (v : ℕ) : (denominator K^v).natDegree ≤ v*2 :=
    natDegree_pow_le_of_le _ denominator_degree
  unfold clearedRow rowBase
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · split_ifs
    · have T := natDegree_mul_le_of_le
        (natDegree_mul_le_of_le (h m) (d (2*m))) (clearedPhase_degree a b c e)
      exact T.trans (by omega)
    · exact (natDegree_mul_le_of_le (h m) (d (2*m+1))).trans (by omega)
    · simp
  · split_ifs
    · apply natDegree_sum_le_of_forall_le
      intro v hv
      have E := natDegree_mul_le_of_le
        (natDegree_mul_le_of_le (h (m-(v+1))) (clearedG_degree a b c (v+1)))
        (d (2*m+1-2*(v+1)))
      have hm : v<m := mem_range.mp hv
      exact E.trans (by omega)
    · simp

/-- The linear-system interface receives the actual explicit rows above.
This supplies a nonzero array with simultaneous vanishing of the
formed polynomial expressions, not yet the character-sum theorem. -/
theorem exists_for_clearedRows (a b c e : K) (q A B D : ℕ)
    (hA : 2*(A+1)=q) (hB : 2*B=D+10) (hD : 2≤D) (hQ : D^2≤q) :
    let rows := fun (m : Fin D) (t : Part56StepanovLinearSystem.UnknownIndex A B) (tag : Fin 2) =>
      clearedRow a b c e m.val t.1.val t.2.1.val t.2.2.1 t.2.2.2 tag
    ∃ w : Part56StepanovLinearSystem.UnknownIndex A B → K, w ≠ 0 ∧
      ∀ m tag, (∑ i : Part56StepanovLinearSystem.UnknownIndex A B, C (w i) * rows m i tag) = 0 := by
  dsimp only
  apply Part56StepanovLinearSystem.exists_auxiliary_coefficients_at_parameters q A B D hA hB hD hQ
  intro m i k
  have H := clearedRow_degree a b c e m.val i.1.val i.2.1.val i.2.2.1 i.2.2.2 k
  have E := i.1.isLt
  have F := i.2.1.isLt
  omega

noncomputable def clearedTail (a b c : K) (m i j : ℕ) : K[X] :=
  ∑ v∈range m, lowH K i (m-(v+1))*X^j *
    clearedG a b c (v+1)*denominator K^(2*m+1-2*(v+1))

/-- The two encoded row polynomials are identified with the intended
coefficients in the abstract 1,y basis without exposing private
implementation details of the row constructor. -/
theorem row_cases (a b c e : K) (m i j : ℕ) :
    let P := lowH K i m*X^j*denominator K^(2*m+1)
    let Q := lowH K i m*X^j*denominator K^(2*m)*clearedPhase a b c e
    let R := clearedTail a b c m i j
    (clearedRow a b c e m i j 0 0 0=P ∧ clearedRow a b c e m i j 0 0 1=0) ∧
      (clearedRow a b c e m i j 0 1 0=0 ∧ clearedRow a b c e m i j 0 1 1=P) ∧
      (clearedRow a b c e m i j 1 0 0=R ∧ clearedRow a b c e m i j 1 0 1=P) ∧
      (clearedRow a b c e m i j 1 1 0=Q ∧ clearedRow a b c e m i j 1 1 1=P+R) := by
  norm_num [clearedRow,rowBase,clearedTail]

end SuperPolyChar2.Part56StepanovRows
#print axioms SuperPolyChar2.Part56StepanovRows.exists_for_clearedRows