import SuperPolyChar2.Part63S86CaseTwoDyadic
import SuperPolyChar2.Part63EulerRelative

/-! Ordinary finite Mertens budget and packed-divisor Euler fallback for
the actual S86 Case 2 moduli. The cutoff may be zero. -/

namespace SuperPolyChar2.Part63.S86CaseTwo

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open EulerRelative Part52LocalDensity Part52ActualJointModel
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
private theorem band_sum (a z : ℕ) (f : ℕ → ℝ) :
    (∑ P ∈ primeBand K a z, f P.natDegree) =
       ∑ d ∈ Icc a z, (Iq K d:ℝ)*f d := by
  unfold primeBand
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro d _
    rw [sum_congr rfl (fun P hp => congrArg f (mem_monicIrredFinsetK_iff.mp hp).2.2)]
    simp [Iq,nsmul_eq_mul]
  · intro a _ b _ hne
    apply disjoint_left.mpr
    intro P ha hb
    exact hne ((mem_monicIrredFinsetK_iff.mp ha).2.2.symm.trans
      (mem_monicIrredFinsetK_iff.mp hb).2.2)

/-- Omitting the linear primes is paid by a fixed constant. At cutoffs
0 and 1 the product is 1 and the same estimate is valid. -/
theorem degreeTwo_mertens (z : ℕ) :
    (∏ P ∈ primeBand K 2 z, (1-1/size P)) ≤ 2*Real.exp 4/((z:ℝ)+1) := by
  by_cases hz : 2≤z
  · have qp : (0:ℝ) < qK K := qK_cast_pos
    have X : ∀ P ∈ primeBand K 2 z, 1/size P ≤ 1/2 := by
      intro P hp
      obtain ⟨d,hd,hP⟩ := mem_biUnion.mp hp
      have he := (mem_monicIrredFinsetK_iff.mp hP).2.2
      have H : (2:ℝ) ≤ size P := by
        unfold size
        rw [he]
        have HQ : (2:ℝ)≤qK K := qK_cast_ge_two
        have hdn : 1≤d := by have := (mem_Icc.mp hd).1; omega
        have H := pow_le_pow_right₀ (show (1:ℝ)≤qK K by linarith) hdn
        exact HQ.trans (by simpa only [pow_one] using H)
      apply (div_le_iff₀ (by unfold size; positivity)).mpr
      linarith
    apply ((Part52ProductEnvelope.log_product_bracket _ _ X).2).trans
    have hsum : (∑ P∈primeBand K 2 z,(1:ℝ)/size P) =
        ∑ d∈Icc 2 z,(Iq K d:ℝ)/(qK K:ℝ)^d := by
      unfold size
      rw [band_sum 2 z (fun d => (1:ℝ)/(qK K:ℝ)^d)]
      simp [div_eq_mul_inv]
    have hlow := Part32c.sum_Iq_div_qpow_ge (K:=K) (show 1≤(2:ℕ) by decide) hz
    rw [hsum]
    calc
      _ ≤ Real.exp (4-Real.log (((z:ℝ)+1)/2)) := by
        apply Real.exp_le_exp.mpr
        push_cast at hlow
        linarith only [hlow]
      _ = _ := by
        rw [Real.exp_sub, Real.exp_log (by positivity)]
        field_simp
  · have e : primeBand K 2 z = ∅ := by
      unfold primeBand
      rw [Icc_eq_empty_of_lt (by omega : z<2)]
      simp
    rw [e,prod_empty]
    have h : (z:ℝ)≤1 := by exact_mod_cast (show z≤1 by omega)
    apply (le_div_iff₀ (by positivity)).mpr
    have h1 := Real.one_le_exp (show (0:ℝ)≤4 by norm_num)
    linarith only [h,h1]

/-- With the short-degree cap erased by positivity, the sum over all
packed-divisor tags has a fixed polynomial cost in the cutoff ratio.
The original tags are squarefree polynomials indexed by their prime set. -/
theorem packed_tag_euler {n z : ℕ} (hz : z ≤ n) {A : ℝ} (hA : 0 ≤ A) :
    (∑ T ∈ (primeBand K (z+1) n).powerset, A^T.card * ∏ P∈T, 1/size P) ≤
      Real.exp A * (((n:ℝ)+1)/((z:ℝ)+1))^A := by
  let S := primeBand K (z+1) n
  let q : ℝ := qK K
  have qp : 0 < q := qK_cast_pos
  change (∑ T ∈ S.powerset, A^T.card * ∏ P∈T, 1/size P) ≤ _
  have E (T : Finset K[X]) :
      A^T.card * (∏ P∈T, (1:ℝ)/size P) = ∏ P∈T, A/size P := by
    rw [←prod_const,←prod_mul_distrib]
    exact prod_congr rfl (fun _ _ => by ring)
  simp_rw [E]
  rw [←prod_one_add]
  have H (P : K[X]) (_ : P ∈ S) : 1+A/size P ≤ Real.exp (A/size P) := by simpa only [add_comm] using Real.add_one_le_exp (A/size P)
  have non (P : K[X]) (_ : P ∈ S) : 0≤1+A/size P := by
    unfold size
    positivity
  apply (prod_le_prod₀ non H).trans
  rw [←Real.exp_sum]
  have s : ∑ P∈S, A/size P ≤ A*(1+Real.log (((n:ℝ)+1)/((z:ℝ)+1))) := by
    by_cases hh : z+1≤n
    · unfold S size
      simp only [show ∀ x : ℝ, A/x=A*(1/x) from fun _ => by ring]
      rw [←mul_sum,band_sum (z+1) n (fun d => (1:ℝ)/(qK K:ℝ)^d)]
      apply mul_le_mul_of_nonneg_left _ hA
      have I (d : ℕ) (hd : d∈Icc (z+1) n) :
          (Iq K d:ℝ)*(1/(qK K:ℝ)^d) ≤ (1:ℝ)/d := by
        have d0 : 0 < d := by have := (mem_Icc.mp hd).1; omega
        have dr : (0:ℝ)<d := by exact_mod_cast d0
        have hq : 0<(qK K:ℝ)^d := by positivity
        rw [mul_one_div]
        refine (div_le_div_iff₀ hq dr).mpr ?_
        rw [one_mul,mul_comm]
        exact_mod_cast Iq_upper_bound (K:=K) d0
      apply (sum_le_sum I).trans
      have T := Part32c.sum_inv_Icc_le_log (show 1≤z+1 by omega) hh
      push_cast at T
      have den : 0<(z:ℝ)+1 := by positivity
      have num : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
      have L : Real.log ((n:ℝ)/((z:ℝ)+1)) ≤ Real.log (((n:ℝ)+1)/((z:ℝ)+1)) :=
        Real.log_le_log (div_pos num den) (div_le_div_of_nonneg_right (by linarith) den.le)
      have U : (1:ℝ)/((z:ℝ)+1)≤1 := (div_le_one den).mpr (by linarith only [show (0:ℝ)≤z by positivity])
      linarith only [T,L,U]
    · have en : z=n := by omega
      rw [←en]
      have ez : S = ∅ := by
        unfold S primeBand
        rw [Icc_eq_empty_of_lt (show n<z+1 by omega)]
        simp
      rw [ez,sum_empty]
      rw [div_self (ne_of_gt (by positivity : 0<(z:ℝ)+1)),Real.log_one,add_zero,mul_one]
      exact hA
  have r0 : 0<((n:ℝ)+1)/((z:ℝ)+1) := by positivity
  apply (Real.exp_le_exp.mpr s).trans_eq
  rw [mul_add,mul_one,Real.exp_add,Real.rpow_def_of_pos r0,mul_comm A]

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.degreeTwo_mertens
#print axioms SuperPolyChar2.Part63.S86CaseTwo.packed_tag_euler
