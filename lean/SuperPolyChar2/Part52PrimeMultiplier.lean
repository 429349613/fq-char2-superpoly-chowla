import SuperPolyChar2.Part52DyadicCoefficients
import SuperPolyChar2.Part52PrimeBV
import SuperPolyChar2.Part52SieveDivision

/-! # Dyadic prime-to-model replacement for a fixed multiplier -/
namespace SuperPolyChar2.Part52PrimeMultiplier

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part48b Part52LocalDensity Part52DyadicCoefficients Part52PrimeDiscrepancy
open Part52PrimeSieveError
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

/-- Any concrete dyadic truncation dominated by the chosen starting
depth has the already verified progression budget on actual prime inputs. -/
theorem multiplier_model_error {R T n z k : ℕ}
    (rp : 0<R) (tp : 0<T) (room : 6*R≤n) (support : 4*(k+2)*z≤R)
    (U h : K[X]) (unit : ∀ P∈densityPrimes h z, IsCoprime U P)
    (c : ℕ→ℕ) (hc : ∀ j∈range (z+1), c j≤2*(k+j)+3) :
    (n:ℝ)*|(∑ P∈monicIrredFinsetK K n, actual h z c (U*P+h)) -
      (Iq K n:ℝ)*model h z c| ≤ scaledBudget K R T n := by
  classical
  let S := (densityPrimes h z).powerset.filter (fun A => coeff h z c A≠0)
  let M (A : Finset K[X]) := ∏ P∈A,P
  let a (m : K[X]) : K[X] :=
    if cop : IsCoprime U m ∧ IsCoprime h m then
      Classical.choose (Part52SieveDivision.inverse_residue (h := -h) cop.1)
    else 1
  have a_cop (m : K[X]) : IsCoprime (a m) m := by
    unfold a
    split_ifs with hc
    · exact (Classical.choose_spec (Part52SieveDivision.inverse_residue (h := -h) hc.1)).2.1 hc.2.neg_left
    · exact isCoprime_one_left
  have a_eq (m : K[X]) (hu : IsCoprime U m) (hh : IsCoprime h m) (P : K[X]) :
      m∣U*P+h ↔ m∣P-a m := by
    unfold a
    rw [dite_eq_left ⟨hu,hh⟩]
    simpa only [sub_neg_eq_add] using
      (Classical.choose_spec (Part52SieveDivision.inverse_residue (h := -h) hu)).2.2 P
  let D (A : Finset K[X]) := discrepancy n (M A) (a (M A))
  have primesEq : (∑ P∈monicIrredFinsetK K n, actual h z c (U*P+h)) =
      ∑ A∈(densityPrimes h z).powerset, coeff h z c A * (residueCount n (M A) (a (M A)):ℝ) := by
    simp_rw [actual_expansion]
    rw [sum_comm]
    apply sum_congr rfl
    intro A hA
    have hU : IsCoprime U (M A) :=
      IsCoprime.prod_right (fun P hp => unit P (mem_powerset.mp hA hp))
    have hh : IsCoprime h (M A) := by
      apply IsCoprime.prod_right
      intro P hp
      have hd := mem_filter.mp (mem_powerset.mp hA hp)
      obtain ⟨d,_,hP⟩ := mem_biUnion.mp hd.1
      exact ((mem_monicIrredFinsetK_iff.mp hP).2.1.coprime_iff_not_dvd.mpr hd.2.1).symm
    have E : (∑ P∈monicIrredFinsetK K n, if M A∣U*P+h then coeff h z c A else 0) =
        ∑ P∈monicIrredFinsetK K n, if M A∣P-a (M A) then coeff h z c A else 0 := by
      apply sum_congr rfl
      intro P _
      by_cases H : M A∣U*P+h
      · rw [ite_eq_left H,ite_eq_left ((a_eq _ hU hh P).mp H)]
      · rw [ite_eq_right H,ite_eq_right (fun w => H ((a_eq _ hU hh P).mpr w))]
    change (∑ P∈monicIrredFinsetK K n, if M A∣U*P+h then coeff h z c A else 0) = _
    rw [E]
    unfold residueCount
    simp only [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have modelEq : (Iq K n:ℝ)*model h z c =
      ∑ A∈(densityPrimes h z).powerset, coeff h z c A * localModel n (M A) := by
    rw [model_expansion,mul_sum]
    apply sum_congr rfl
    intro A hA
    rw [local_product_eq_totient (mem_powerset.mp hA)]
    unfold localModel M
    ring
  have tri : |(∑ P∈monicIrredFinsetK K n, actual h z c (U*P+h)) -
      (Iq K n:ℝ)*model h z c| ≤ ∑ A∈S,D A := by
    rw [primesEq,modelEq,←sum_sub_distrib]
    simp_rw [←mul_sub]
    have eq : (∑ A∈(densityPrimes h z).powerset,
        coeff h z c A * ((residueCount n (M A) (a (M A)):ℝ)-localModel n (M A))) =
        ∑ A∈S, coeff h z c A * ((residueCount n (M A) (a (M A)):ℝ)-localModel n (M A)) := by
      simp only [S,sum_filter]
      apply sum_congr rfl
      intro A _
      by_cases hA : coeff h z c A=0 <;> simp [hA]
    rw [eq]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro A _
    rw [abs_mul,←discrepancy_real]
    exact mul_le_of_le_one_left (norm_nonneg _) (coeff_le_one h z c A)
  let Rows := Σ j : Fin (R+1), SquarefreeModuli K j.val
  have data (A : S) :
      (M A.1).Monic ∧ Squarefree (M A.1) ∧ IsCoprime h (M A.1) ∧ (M A.1).natDegree≤R := by
    have H := supported_modulus (mem_powerset.mp (mem_filter.mp A.2).1) hc (mem_filter.mp A.2).2
    exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.trans support⟩
  let map (A : S) : Rows :=
    let j : Fin (R+1) := ⟨(M A.1).natDegree,Nat.lt_succ_of_le (data A).2.2.2⟩
    ⟨j,⟨⟨M A.1,(data A).1,rfl⟩,(data A).2.1⟩⟩
  have inj : Function.Injective map := by
    intro A B e
    apply Subtype.ext
    have he := congrArg (fun i : Rows => i.2.1.1) e
    exact modulus_injective_on_density h z (mem_filter.mp A.2).1 (mem_filter.mp B.2).1 he
  let term (i : Rows) : ℝ := discrepancy n i.2.1.1 (a i.2.1.1)
  have compare : ∑ A∈S,D A ≤ ∑ i : Rows,term i := by
    rw [←sum_attach S]
    calc
      _ = ∑ i∈S.attach.image map,term i := by
        rw [sum_image inj.injOn]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left (tri.trans compare) (Nat.cast_nonneg n)).trans
  rw [Fintype.sum_sigma]
  exact Part52.squarefree_prime_bv_bound rp tp room (fun _ m => a m.1.1) (fun _ m => a_cop m.1.1)

end SuperPolyChar2.Part52PrimeMultiplier

#print axioms SuperPolyChar2.Part52PrimeMultiplier.multiplier_model_error
