import SuperPolyChar2.Part52MixedPrimeCount
import SuperPolyChar2.Part52ConditionedExpansion
import SuperPolyChar2.Part52ConditionedDensity

/-! # The actual conditional prime count inherits the mixed-class budget -/
namespace SuperPolyChar2.Part52ConditionedPrimeModel
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part48b Part47e Part52LocalDensity Part52DyadicCoefficients Part52DyadicBrackets
open Part52MixedPrimeCount Part52ConditionedDensity Part52ConditionedExpansion
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

noncomputable def modelDiscrepancy (n : ℕ) (g c a b : K[X]) : ℝ :=
  ‖(mixedCount n g c a b:ℂ)-
    (Iq K n:ℂ)/((residueUnitCount g:ℂ)*(residueUnitCount c:ℂ))‖

private theorem modelDiscrepancy_real (n : ℕ) (g c a b : K[X]) :
    modelDiscrepancy n g c a b =
      |(mixedCount n g c a b:ℝ)-
        (Iq K n:ℝ)*((residueUnitCount g:ℝ)⁻¹*(residueUnitCount c:ℝ)⁻¹)| := by
  unfold modelDiscrepancy
  let x : ℝ := (mixedCount n g c a b:ℝ)-
        (Iq K n:ℝ)*((residueUnitCount g:ℝ)⁻¹*(residueUnitCount c:ℝ)⁻¹)
  have E : Complex.ofReal x = (mixedCount n g c a b:ℂ)-
        (Iq K n:ℂ)/((residueUnitCount g:ℂ)*(residueUnitCount c:ℂ)) := by
    dsimp [x]
    push_cast
    rw [div_eq_mul_inv,mul_inv]
  have H : ‖Complex.ofReal x‖=|x| := (Complex.norm_real x).trans (Real.norm_eq_abs x)
  exact (congrArg norm E.symm).trans H

noncomputable def safeResidue (h m : K[X]) : K[X] :=
  if IsCoprime h m then -h else 1

noncomputable def supportedSets (h : K[X]) (z k : ℕ) : Finset (Finset K[X]) :=
  (densityPrimes h z).powerset.filter (fun A => coeff h z (deep k) A≠0)

set_option maxHeartbeats 1600000 in
private theorem model_error_finite (n z k : ℕ) (g a h : K[X]) :
    |conditionedUpper h (fun P => g∣P-a) n z k-
      (Iq K n:ℝ)*(residueUnitCount g:ℝ)⁻¹*model h z (deep k)| ≤
      ∑ A∈supportedSets h z k, modelDiscrepancy n g (∏ P∈A,P) a (-h) := by
  let S := supportedSets h z k
  let M (A : Finset K[X]) := ∏ P∈A,P
  let F (A : Finset K[X]) : ℝ := (mixedCount n g (M A) a (-h):ℝ) -
    (Iq K n:ℝ)*((residueUnitCount g:ℝ)⁻¹*(residueUnitCount (M A):ℝ)⁻¹)
  have ex : conditionedUpper h (fun P => g∣P-a) n z k =
      ∑ A∈(densityPrimes h z).powerset, coeff h z (deep k) A * (mixedCount n g (M A) a (-h):ℝ) := by
    unfold conditionedUpper
    simpa only [mixedCount,M,sub_neg_eq_add] using conditioned_prime_expansion g a h n z (deep k)
  have me : (Iq K n:ℝ)*(residueUnitCount g:ℝ)⁻¹*model h z (deep k) =
      ∑ A∈(densityPrimes h z).powerset,coeff h z (deep k) A*
      ((Iq K n:ℝ)*((residueUnitCount g:ℝ)⁻¹*(residueUnitCount (M A):ℝ)⁻¹)) := by
    rw [model_expansion,mul_sum]
    apply sum_congr rfl
    intro A ha
    rw [local_product_eq_totient (mem_powerset.mp ha)]
    dsimp [M]
    ring
  have eq : conditionedUpper h (fun P => g∣P-a) n z k -
      (Iq K n:ℝ)*(residueUnitCount g:ℝ)⁻¹*model h z (deep k) =
      ∑ A∈S,coeff h z (deep k) A * F A := by
    rw [ex,me,←sum_sub_distrib]
    simp_rw [←mul_sub]
    unfold S supportedSets F
    rw [sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases e : coeff h z (deep k) A=0 <;> simp [e]
  rw [eq]
  apply (abs_sum_le_sum_abs ..).trans
  have bound : (∑ A∈S, |coeff h z (deep k) A * F A|) ≤
      ∑ A∈S, modelDiscrepancy n g (M A) a (-h) := by
    apply sum_le_sum
    intro A _
    rw [abs_mul,modelDiscrepancy_real]
    exact mul_le_of_le_one_left (abs_nonneg _) (coeff_le_one h z (deep k) A)
  exact bound

set_option maxHeartbeats 1600000 in
private theorem model_error_embed {n z k R : ℕ} (room : 4*(k+2)*z≤R)
    (g a h : K[X]) (unit : ∀ P∈densityPrimes h z, IsCoprime g P) :
    (∑ A∈supportedSets h z k, modelDiscrepancy n g (∏ P∈A,P) a (-h)) ≤
      ∑ j : Fin (R+1), ∑ m∈(univ : Finset (SquarefreeModuli K j.val)).filter
        (fun m => IsCoprime g m.1.1), modelDiscrepancy n g m.1.1 a (safeResidue h m.1.1) := by
  let S := supportedSets h z k
  let M (A : Finset K[X]) := ∏ P∈A,P
  let Rows := Σ j : Fin (R+1), SquarefreeModuli K j.val
  have data (A : S) : (M A.1).Monic ∧ Squarefree (M A.1) ∧
      IsCoprime g (M A.1) ∧ (M A.1).natDegree≤R := by
    have sub := mem_powerset.mp (mem_filter.mp A.2).1
    have H := supported_modulus sub (fun _ _ => le_rfl) (mem_filter.mp A.2).2
    exact ⟨H.1,H.2.1,IsCoprime.prod_right (fun P hp => unit P (sub hp)),H.2.2.2.trans room⟩
  let e (A : S) : Rows :=
    ⟨⟨(M A.1).natDegree,Nat.lt_succ_of_le (data A).2.2.2⟩,
      ⟨⟨M A.1,(data A).1,rfl⟩,(data A).2.1⟩⟩
  have inj : Function.Injective e := by
    intro A B hh
    apply Subtype.ext
    exact modulus_injective_on_density h z (mem_filter.mp A.2).1 (mem_filter.mp B.2).1
      (congrArg (fun i : Rows => i.2.1.1) hh)
  let T (i : Rows) := if IsCoprime g i.2.1.1 then
    modelDiscrepancy n g i.2.1.1 a (safeResidue h i.2.1.1) else 0
  have H : (∑ A∈S,modelDiscrepancy n g (M A) a (-h)) ≤ ∑ i : Rows,T i := by
    rw [←sum_attach S]
    calc
      _ = ∑ i∈S.attach.image e,T i := by
        rw [sum_image inj.injOn]
        apply sum_congr rfl
        intro A _
        have hh := supported_modulus (mem_powerset.mp (mem_filter.mp A.2).1)
          (fun _ _ => le_rfl) (mem_filter.mp A.2).2
        change modelDiscrepancy n g (M A.1) a (-h) = T (e A)
        have Hcop := (data A).2.2.1
        change modelDiscrepancy n g (M A.1) a (-h) =
          (if IsCoprime g (M A.1) then
            modelDiscrepancy n g (M A.1) a (safeResidue h (M A.1)) else 0)
        rw [ite_eq_left Hcop,safeResidue,ite_eq_left hh.2.2.1]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by
        unfold T
        split_ifs
        · exact norm_nonneg _
        · exact le_rfl)
  apply H.trans_eq
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro j _
  rw [sum_filter]

theorem conditioned_model_error {n z k R : ℕ} (room : 4*(k+2)*z≤R)
    (g a h : K[X]) (unit : ∀ P∈densityPrimes h z, IsCoprime g P) :
    |conditionedUpper h (fun P => g∣P-a) n z k-
      (Iq K n:ℝ)*(residueUnitCount g:ℝ)⁻¹*model h z (deep k)| ≤
      ∑ j : Fin (R+1), ∑ m∈(univ : Finset (SquarefreeModuli K j.val)).filter
        (fun m => IsCoprime g m.1.1), modelDiscrepancy n g m.1.1 a (safeResidue h m.1.1) :=
  (model_error_finite n z k g a h).trans (model_error_embed room g a h unit)

end SuperPolyChar2.Part52ConditionedPrimeModel
#print axioms SuperPolyChar2.Part52ConditionedPrimeModel.conditioned_model_error
