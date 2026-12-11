import SuperPolyChar2.Part53ActualBandResidual
import SuperPolyChar2.Part53U3BinMain

namespace SuperPolyChar2.Part53ActualRayPhase
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part1
open Part53ArithmeticBoxes Part53HayesBinary Part53ActualFrequencyBridge
open Part53RaySeries Part53ActualBandResidual
open Part53HayesActualMass (sign digitWeight U)
open Part53HayesUnits Part53HayesCoset Part53HayesCoordinates Part53HayesExpansion Part53HayesPhase
open scoped Classical
noncomputable section

private theorem upper_pairing {n k : ℕ} (kn : k≤n) (b : Digits k) (x : Digits n) :
    pairing (upperBit b) x = pairing b (top kn x) := by
  unfold pairing
  let S := (univ : Finset (Fin n)).filter (fun (i : Fin n) => n - k ≤ i.val)
  have hs : (∑ i : Fin n, upperBit b i*x i) = ∑ i ∈ S, upperBit b i*x i := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : n - k ≤ i.val
    · rw [ite_eq_left h]
    · rw [ite_eq_right h,upperBit_zero_below b i (by omega),zero_mul]
  rw [hs]
  symm
  refine sum_bij (fun j _ => (⟨n-1-j.val, by have := j.isLt; omega⟩ : Fin n))
    ?_ ?_ ?_ ?_
  · intro j _
    exact mem_filter.mpr ⟨mem_univ _,by change n - k ≤ n - 1 - j.val; have := j.isLt; omega⟩
  · intro j _ l _ h
    apply Fin.ext
    have e := congrArg Fin.val h
    have := j.isLt
    have := l.isLt
    dsimp at e
    omega
  · intro i hi
    have hi' := (mem_filter.mp hi).2
    have h := i.isLt
    let j : Fin k := ⟨n-1-i.val,by omega⟩
    exact ⟨j,mem_univ _,Fin.ext (by dsimp [j]; omega)⟩
  · intro j _
    have hd : n-(n-1-j.val)=j.val+1 := by have := j.isLt; omega
    unfold upperBit
    rw [hd]
    unfold digitWeight
    rw [dite_eq_left (show j.val+1≠0 ∧ j.val+1≤k by have := j.isLt; omega)]
    rfl

private theorem inf_phase_digits {k : ℕ} (b : Digits k) (u : U k) :
    phase sign (digitWeight b) u=(walsh b (fullBinaryDigits k u):ℂ) := by
  let P := (fullLow (K:=ZMod 2) (k:=k)).symm u
  have e : ofPoly k P.val P.property.2=u := (fullLow (K:=ZMod 2) (k:=k)).apply_symm_apply u
  have hd (i : Fin k) : fullBinaryDigits k u i=P.val.coeff (i.val+1) := by
    change ((Equiv.cast (by simp) (lowDigits (Nat.succ_pos k) P) : Digits k) i) = _
    exact lowDigits_coeff (Nat.succ_pos k) P ⟨i.val,by have := i.isLt; omega⟩
  conv_lhs => rw [←e,phase_ofPoly]
  have L : linearDigits k (digitWeight b) P.val=pairing b (fullBinaryDigits k u) := by
    unfold linearDigits pairing
    rw [sum_range_succ']
    have z : digitWeight b 0=0 := by simp [digitWeight]
    rw [z,zero_mul,add_zero]
    rw [←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    rw [hd]
    have h : i.val+1≠0 ∧ i.val+1≤k := by have := i.isLt; omega
    unfold digitWeight
    rw [dite_eq_left h]
    rfl
  rw [L]
  unfold sign walsh
  push_cast
  rfl

private theorem starting_sign (z : ZMod 2) :
    (Char2Chowla.Part25d1.walshSign z:ℂ) = sign z := by
  rcases (by decide : ∀ z : ZMod 2, z=0 ∨ z=1) z with h|h <;>
    simp [h,Char2Chowla.Part25d1.walshSign,sign,signZ2_zero,signZ2_one]

theorem leading_sign_norm (M a : (ZMod 2)[X]) (n : ℕ) :
    ‖sign (laurent M a (X^n))‖=1 := Part53HayesActualMass.sign_norm _

/-- The true additive Walsh frequency is the ray phase of the same monic
polynomial, times exactly the fixed leading-term Laurent sign. -/
theorem walsh_eq_actual_ray_phase {n k : ℕ} {M : (ZMod 2)[X]} (hm : M.Monic)
    (kn : k≤n) (a : (ZMod 2)[X]) (b : Digits k) (gamma x : Digits n)
    (expansion : ∀ i : Fin n, gamma i=ratBit M a i.val+upperBit b i)
    (u : IsUnit (AdjoinRoot.mk M (monicOf x).val)) :
    (walsh gamma x:ℂ) = sign (laurent M a (X^n)) *
      binaryPhase (AdjoinRoot.mk M a) b (u.unit,reverseUnit k (monicOf x).property.1) := by
  have g : gamma = (fun i : Fin n => ratBit M a i.val)+upperBit b := funext expansion
  rw [g,left_add,Complex.ofReal_mul]
  unfold binaryPhase
  change (walsh (fun i : Fin n => ratBit M a i.val) x:ℂ) * (walsh (upperBit b) x:ℂ) =
    sign (laurent M a (X^n)) *
      ((Part53FiniteGaussBinary.phase (AdjoinRoot.mk M a * (u.unit : AdjoinRoot M)):ℂ) *
        phase sign (digitWeight b) (reverseUnit k (monicOf x).property.1))
  rw [u.unit_spec,Part53FiniteGaussBinary.phase_mul_mk hm,inf_phase_digits,
    Part53U3BinMain.reverse_top kn]
  have inf_eq : walsh (upperBit b) x = walsh b (fun j : Fin k => (monicOf x).val.coeff (n-1-j.val)) := by
    unfold walsh
    rw [upper_pairing kn b x]
    congr
    exact funext (box_top_monic M kn x)
  rw [inf_eq,←mul_assoc]
  congr 1
  unfold walsh Part42c.primeSign Part42b.frequencyWord
  rw [pow_one,starting_sign,pairing_ratBit]
  push_cast
  change sign (laurent M a (tail x)) =
    sign (laurent M a (X^n)) * sign (laurent M a (monicOf x).val)
  have S (p q : ZMod 2) : sign (p+q)=sign p*sign q := by
    unfold sign
    rw [signZ2_add,Int.cast_mul]
  rw [←S]
  congr 1
  change laurent M a (tail x) = laurent M a (X^n) + laurent M a (X^n+tail x)
  rw [map_add,←add_assoc,CharTwo.add_self_eq_zero,zero_add]


/-- Any actual degree-n prime has a finite ray unit for deg M<n. -/
theorem prime_finite_unit {n : ℕ} {M : (ZMod 2)[X]} (hm : M.Monic)
    (d : M.natDegree<n) {P : (ZMod 2)[X]} (hP : Irreducible P) (en : P.natDegree=n) :
    IsUnit (AdjoinRoot.mk M P) := by
  apply (Part46l4.unit_mk_iff M P).mpr
  apply hP.coprime_iff_not_dvd.mpr
  intro h
  have hd := natDegree_le_of_dvd h hm.ne_zero
  omega

/-- Any monic z-rough polynomial has a finite ray unit if deg M<z. -/
theorem rough_finite_unit {K : Type*} [Field K] {z : ℕ} {M P : K[X]} (hm : M.Monic) (hp : P.Monic)
    (d : M.natDegree<z) (rough : Part53FixedRoughBinPrime.Rough z P) :
    IsUnit (AdjoinRoot.mk M P) := by
  apply (Part46l4.unit_mk_iff M P).mpr
  apply isCoprime_of_irreducible_dvd (fun ⟨_,hm0⟩ => hm.ne_zero hm0)
  intro Q hQ hQP hQM
  let R := normalize Q
  have rP : R ∣ P := by simpa [R] using hQP
  have rM : R ∣ M := by simpa [R] using hQM
  have rmon : R.Monic := monic_normalize hQ.ne_zero
  have rirr : Irreducible R := irreducible_normalize_iff.mpr hQ
  have deg := natDegree_le_of_dvd rM hm.ne_zero
  have hr := rough R ((Polynomial.mem_normalizedFactors_iff hp.ne_zero).mpr ⟨rirr,rmon,rP⟩)
  omega

/-- Independent of the selected witness of the finite unit: the phase is
evaluated at the exact `Option` ray point used in the arithmetic sums. -/
theorem walsh_eq_point {n k : ℕ} {M : (ZMod 2)[X]} (hm : M.Monic)
    (kn : k≤n) (a : (ZMod 2)[X]) (b : Digits k) (gamma x : Digits n)
    (expansion : ∀ i : Fin n, gamma i=ratBit M a i.val+upperBit b i)
    {g : Ray M k} (hg : point M k n (monicOf x)=some g) :
    (walsh gamma x:ℂ) = sign (laurent M a (X^n)) * binaryPhase (AdjoinRoot.mk M a) b g := by
  unfold point at hg
  split at hg
  · have eq := Option.some.inj hg
    rw [←eq]
    exact walsh_eq_actual_ray_phase hm kn a b gamma x expansion ‹_›
  · simp at hg

end
end SuperPolyChar2.Part53ActualRayPhase
#print axioms SuperPolyChar2.Part53ActualRayPhase.walsh_eq_actual_ray_phase
#print axioms SuperPolyChar2.Part53ActualRayPhase.walsh_eq_point
#print axioms SuperPolyChar2.Part53ActualRayPhase.rough_finite_unit
