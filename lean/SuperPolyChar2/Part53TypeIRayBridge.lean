import SuperPolyChar2.Part53ActualFrequencyBridge

/-! # The actual Type-I affine block and its rational annihilator -/
namespace SuperPolyChar2.Part53TypeIRayBridge
open Polynomial Finset Part53HayesBinary Part53HayesActualMass
open Part53ActualFrequencyBridge
open scoped Classical
noncomputable section
abbrev F := ZMod 2

/-- Degree-n additive pairing with the free coefficient slots, evaluated
    on any polynomial (the fixed leading coefficient is omitted). -/
def additiveEval {n : ℕ} (gamma : Digits n) (P : F[X]) : F :=
  ∑ j ∈ range n, extendDigits gamma j * P.coeff j

theorem additiveEval_pairing {n : ℕ} (gamma : Digits n) (P : F[X]) :
    additiveEval gamma P = pairing gamma (fun i => P.coeff i.val) := by
  unfold additiveEval pairing
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp [extendDigits,i.isLt]

theorem additiveEval_add {n : ℕ} (gamma : Digits n) (P Q : F[X]) :
    additiveEval gamma (P+Q)=additiveEval gamma P+additiveEval gamma Q := by
  simp only [additiveEval,coeff_add,mul_add,sum_add_distrib]

theorem additiveEval_C_mul {n : ℕ} (gamma : Digits n) (a : F) (P : F[X]) :
    additiveEval gamma (C a*P)=a*additiveEval gamma P := by
  simp only [additiveEval,coeff_C_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

private theorem additiveEval_sum {ι : Type*} {n : ℕ} (gamma : Digits n)
    (S : Finset ι) (P : ι → F[X]) :
    additiveEval gamma (∑ i ∈ S,P i) = ∑ i ∈ S,additiveEval gamma (P i) := by
  induction S using Finset.induction_on with
  | empty => simp [additiveEval]
  | insert i S hi ih => simp [sum_insert hi,additiveEval_add,ih]

private theorem additiveEval_pow {n : ℕ} (gamma : Digits n) {d : ℕ} (dn : d<n) :
    additiveEval gamma (X^d) = extendDigits gamma d := by
  unfold additiveEval
  rw [sum_eq_single d]
  · simp [coeff_X_pow]
  · intro j _ hj
    simp [coeff_X_pow,hj]
  · simp [dn]

/-- The entry of the affine Type-I long phase is precisely the full
    recurrence value, including the monic short leading coefficient. -/
theorem long_digit_recurrence {n : ℕ} (gamma : Digits n) (S : F[X])
    {t : ℕ} (tn : t+S.natDegree<n) :
    additiveEval gamma (S*X^t) =
      ∑ j ∈ range (S.natDegree+1), S.coeff j * extendDigits gamma (t+j) := by
  have e : S*X^t = ∑ j ∈ range (S.natDegree+1), C (S.coeff j)*(X^(t+j)) := by
    calc
      _ = (∑ j ∈ range (S.natDegree+1), C (S.coeff j)*X^j)*X^t :=
        congrArg (fun p : F[X] => p*X^t) (as_sum_range_C_mul_X_pow S)
      _ = _ := by
        rw [sum_mul]
        apply sum_congr rfl
        intro j _
        rw [mul_assoc,← pow_add,add_comm j t]
  rw [e,additiveEval_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [additiveEval_C_mul,additiveEval_pow gamma (by omega)]

/-- Coefficient vector of the actual long linear phase after the short
    polynomial is fixed. Its vanishing is the true affine solve event. -/
def longRow {n : ℕ} (gamma : Digits n) (S : F[X]) (m : ℕ) : Digits m :=
  fun t => additiveEval gamma (S*X^t.val)

/-- Matching the affine Type-I equations yields a reduced, unit-numerator,
    pure rational mode on all n coefficient slots. -/
theorem rational_of_typeI_zero_row {n m : ℕ} (gamma : Digits n)
    {S : F[X]} (hm : S.Monic) (split : S.natDegree+m=n)
    (solves : longRow gamma S m=0) :
    ∃ M a : F[X], M.Monic ∧ IsUnit (AdjoinRoot.mk M a) ∧
      M.natDegree ≤ S.natDegree ∧ ∀ i : Fin n, gamma i=ratBit M a i.val := by
  have hrec : ∀ t, t+S.natDegree<n-0 →
      (∑ j ∈ range (S.natDegree+1), S.coeff j * extendDigits gamma (t+j))=0 := by
    intro t ht
    have tm : t < m := by omega
    have e := congrFun solves ⟨t,tm⟩
    change additiveEval gamma (S*X^t)=0 at e
    rw [long_digit_recurrence gamma S (by omega)] at e
    exact e
  obtain ⟨M,a,hM,hu,dep,b,bits⟩ := rational_tail_of_recurrence hm (Nat.zero_le n) gamma hrec
  refine ⟨M,a,hM,hu,by omega,fun i => ?_⟩
  have iz : upperBit b i=0 := upperBit_zero_below b i (by simp)
  simpa only [iz,add_zero] using bits i

/-- An actual monic long polynomial with the specified free digits. -/
def ofLongDigits {m : ℕ} (y : Digits m) : F[X] :=
  X^m + ∑ i : Fin m, C (y i)*X^i.val

private theorem coeff_ofLongDigits_low {m : ℕ} (y : Digits m) (i : Fin m) :
    (ofLongDigits y).coeff i.val = y i := by
  have hi := i.isLt
  unfold ofLongDigits
  rw [coeff_add,finsetSum_coeff,coeff_X_pow,ite_eq_right (by omega),zero_add]
  rw [sum_eq_single i]
  · simp
  · intro j _ h
    have h' : i.val ≠ j.val := fun he => h (Fin.ext he.symm)
    simp [h']
  · simp

private theorem coeff_ofLongDigits_high {m : ℕ} (y : Digits m) (i : ℕ) (hi : m ≤ i) :
    (ofLongDigits y).coeff i = if i = m then 1 else 0 := by
  unfold ofLongDigits
  rw [coeff_add,finsetSum_coeff,coeff_X_pow]
  have z : (∑ j : Fin m, (C (y j)*X^j.val).coeff i)=0 := by
    apply sum_eq_zero
    intro j _
    have jl := j.isLt
    simp [show i ≠ j.val by omega]
  rw [z,add_zero]

theorem ofLongDigits_degree {m : ℕ} (y : Digits m) : (ofLongDigits y).natDegree=m := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [coeff_ofLongDigits_high y i (by omega),show i ≠ m by omega]
  · apply le_natDegree_of_ne_zero
    simp [coeff_ofLongDigits_high]

open Char2Chowla.Part27a1
attribute [local instance] fintypeMonicDegK

/-- An exact coordinate equivalence, so the complete long-digit sum
    below is the original unweighted complete monic-layer sum. -/
def longMonicEquiv (m : ℕ) : Digits m ≃ MonicDegK F m where
  toFun y := ⟨ofLongDigits y, by
    change (ofLongDigits y).leadingCoeff=1
    rw [← coeff_natDegree,ofLongDigits_degree]
    simp [coeff_ofLongDigits_high], ofLongDigits_degree y⟩
  invFun P i := P.val.coeff i.val
  left_inv y := funext (coeff_ofLongDigits_low y)
  right_inv P := by
    apply Subtype.ext
    ext i
    change (ofLongDigits (fun j => P.val.coeff j.val)).coeff i=P.val.coeff i
    by_cases h : i < m
    · exact coeff_ofLongDigits_low _ ⟨i,h⟩
    rw [coeff_ofLongDigits_high _ _ (by omega)]
    by_cases h' : i = m
    · rw [h',ite_eq_left rfl]
      have e := congrArg P.val.coeff P.property.2
      rw [coeff_natDegree] at e
      exact (e.symm.trans P.property.1.leadingCoeff).symm
    · rw [ite_eq_right h',coeff_eq_zero_of_natDegree_lt (by rw [P.property.2]; omega)]

/-- An actual solution of the short-coefficient affine equations gives
    a unit-numerator rational coordinate; the solution vector is turned
    into a monic polynomial, not supplied as an extra hypothesis. -/
theorem rational_of_typeI_affine {n j m : ℕ} (gamma : Digits n) (len : j+m=n)
    (c : Digits j)
    (affine : ∀ t : Fin m,
      (∑ i : Fin j, c i * extendDigits gamma (t.val+i.val)) +
        extendDigits gamma (t.val+j) = 0) :
    ∃ M a : F[X], M.Monic ∧ IsUnit (AdjoinRoot.mk M a) ∧
      M.natDegree ≤ j ∧ ∀ i : Fin n, gamma i=ratBit M a i.val := by
  let S := longMonicEquiv j c
  have hlen : S.val.natDegree+m=n := by rw [S.property.2,len]
  have hz : longRow gamma S.val m=0 := by
    ext t
    change additiveEval gamma (S.val*X^t.val)=0
    have ht := t.isLt
    rw [long_digit_recurrence gamma _ (by omega),S.property.2, sum_range_succ]
    change (∑ i ∈ range j, (ofLongDigits c).coeff i * extendDigits gamma (t.val+i))+
      (ofLongDigits c).coeff j * extendDigits gamma (t.val+j)=0
    rw [coeff_ofLongDigits_high _ _ (le_refl j),ite_eq_left rfl,one_mul,
      ← Fin.sum_univ_eq_sum_range]
    simp_rw [coeff_ofLongDigits_low]
    exact affine t
  obtain ⟨M,a,hm,hu,hd,h⟩ := rational_of_typeI_zero_row gamma S.property.1 hlen hz
  rw [S.property.2] at hd
  exact ⟨M,a,hm,hu,hd,h⟩

/-- The affine constant comes from the fixed monic long leading term;
    the remaining multiplication phase is the genuine binary Walsh row. -/
theorem typeI_phase_factor {n m : ℕ} (gamma : Digits n) (S : F[X]) (y : Digits m) :
    sign (additiveEval gamma (S*ofLongDigits y)) =
      sign (additiveEval gamma (S*X^m)) * (walsh (longRow gamma S m) y : ℂ) := by
  have factor :
      additiveEval gamma (S*ofLongDigits y) =
        additiveEval gamma (S*X^m)+pairing (longRow gamma S m) y := by
    unfold ofLongDigits
    rw [mul_add,additiveEval_add,mul_sum,additiveEval_sum]
    congr 1
    unfold pairing longRow
    apply sum_congr rfl
    intro i _
    rw [show S*(C (y i)*X^i.val)=C (y i)*(S*X^i.val) by ring,additiveEval_C_mul,mul_comm]
  rw [factor,sign_add]
  rfl

/-- The complete long sum is literally zero unless the affine row
    vanishes. This proves the cancellation, not an arithmetic Type-I
    bound for Vaughan's remaining short weights. -/
theorem typeI_complete_long_sum {n : ℕ} (gamma : Digits n) (S : F[X]) (m : ℕ) :
    (∑ y : Digits m, sign (additiveEval gamma (S*ofLongDigits y))) =
      if longRow gamma S m=0 then
        (Fintype.card (Digits m):ℂ) * sign (additiveEval gamma (S*X^m)) else 0 := by
  simp_rw [typeI_phase_factor,← mul_sum]
  have eq := orthogonal (longRow gamma S m) (0:Digits m)
  have W0 (y : Digits m) : walsh y (0:Digits m) = 1 := by
    simp [walsh,pairing,Char2Chowla.Part1.signZ2_zero]
  simp_rw [W0,mul_one,show ∀ y : Digits m, walsh y (longRow gamma S m) =
    walsh (longRow gamma S m) y from fun y => Part53BoxParseval.walsh_symm y _] at eq
  have e : (∑ y : Digits m, (walsh (longRow gamma S m) y:ℂ)) =
        if longRow gamma S m=0 then (Fintype.card (Digits m):ℂ) else 0 := by
    have q := congrArg Complex.ofReal eq
    simpa only [Complex.ofReal_sum,apply_ite,Complex.ofReal_natCast,Complex.ofReal_zero] using q

  rw [e]
  split <;> simp [mul_comm]

theorem typeI_complete_monic_sum {n : ℕ} (gamma : Digits n) (S : F[X]) (m : ℕ) :
    (∑ Q : MonicDegK F m, sign (additiveEval gamma (S*Q.val))) =
      if longRow gamma S m=0 then
        (Fintype.card (Digits m):ℂ) * sign (additiveEval gamma (S*X^m)) else 0 := by
  have h := Fintype.sum_equiv (longMonicEquiv m)
    (fun y => sign (additiveEval gamma (S*ofLongDigits y)))
    (fun Q => sign (additiveEval gamma (S*Q.val))) (fun _ => rfl)
  rw [← h,typeI_complete_long_sum]

/-- Exact support of the Type-I complete long-layer block for arbitrary
    weights on the short layer. No analytic estimate for those weights
    or selection of Vaughan cutoffs is asserted. -/
theorem typeI_vanish_off_rational {n j m : ℕ} (gamma : Digits n) (split : j+m=n)
    (w : MonicDegK F j → ℂ)
    (off : ¬ ∃ M a : F[X], M.Monic ∧ IsUnit (AdjoinRoot.mk M a) ∧
      M.natDegree≤j ∧ ∀ i : Fin n, gamma i=ratBit M a i.val) :
    (∑ S : MonicDegK F j, w S *
      ∑ Q : MonicDegK F m, sign (additiveEval gamma (S.val*Q.val)))=0 := by
  apply sum_eq_zero
  intro S _
  rw [typeI_complete_monic_sum,ite_eq_right, mul_zero]
  intro h
  have len : S.val.natDegree+m=n := by rw [S.property.2,split]
  obtain ⟨M,a,hm,hu,hd,he⟩ := rational_of_typeI_zero_row gamma S.property.1 len h
  rw [S.property.2] at hd
  exact off ⟨M,a,hm,hu,hd,he⟩

end
end SuperPolyChar2.Part53TypeIRayBridge
#print axioms SuperPolyChar2.Part53TypeIRayBridge.rational_of_typeI_zero_row
#print axioms SuperPolyChar2.Part53TypeIRayBridge.typeI_phase_factor
#print axioms SuperPolyChar2.Part53TypeIRayBridge.typeI_complete_long_sum

#print axioms SuperPolyChar2.Part53TypeIRayBridge.typeI_complete_monic_sum



#print axioms SuperPolyChar2.Part53TypeIRayBridge.rational_of_typeI_affine


#print axioms SuperPolyChar2.Part53TypeIRayBridge.typeI_vanish_off_rational

