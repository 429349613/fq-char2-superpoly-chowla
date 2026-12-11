import SuperPolyChar2.Part54CStripMajorant
import SuperPolyChar2.Part54CWeightedTransition

/-! # Actual signed Chen tables in the finite real Buchstab transition -/
namespace SuperPolyChar2.Part54CActualTransition
open Finset Polynomial Part55ChenThreshold Part55OrdinaryActualTables
open Part54CWeightedTransition Part54CStripMajorant Part46d Part47d
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical BigOperators

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def shiftedChen (h : K[X]) (n : ℕ) (G : K[X]) : ℝ :=
  chenWeight n (actualTables h n).lower (actualTables h n).upper G *
    Part55Chen.polyLiouvilleR G

omit [Fintype K] [CharP K 2] in
theorem add_ne_zero_at_degree {F h : K[X]} {n : ℕ}
    (d : F.natDegree=n) (hd : h.natDegree<n) : F+h ≠ 0 := by
  intro hz
  have H : F = -h := eq_neg_of_add_eq_zero_left hz
  have := congrArg natDegree H
  rw [d,natDegree_neg] at this
  omega

omit [CharP K 2] in
theorem tripleSupport_degree {F : K[X]} {z g : ℕ}
    (hF : F ∈ tripleSupport K z g) : F.natDegree=3*z+g := by
  unfold tripleSupport at hF
  obtain ⟨i,hi,hF⟩ := mem_biUnion.mp hF
  obtain ⟨j,hj,hF⟩ := mem_biUnion.mp hF
  obtain ⟨⟨⟨P,Q⟩,R⟩,m,rfl⟩ := mem_image.mp hF
  obtain ⟨m1,mR⟩ := mem_product.mp m
  obtain ⟨mP,mQ⟩ := mem_product.mp m1
  obtain ⟨p,_,dp⟩ := mem_monicIrredFinsetK_iff.mp mP
  obtain ⟨q,_,dq⟩ := mem_monicIrredFinsetK_iff.mp mQ
  obtain ⟨r,_,dr⟩ := mem_monicIrredFinsetK_iff.mp mR
  change (P*Q*R).natDegree = _
  rw [(p.mul q).natDegree_mul r,p.natDegree_mul q,dp,dq,dr]
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  omega

theorem actual_transition_le (h : K[X]) {n z y g : ℕ} (hd : h.natDegree<n)
    (hz : z≤y) (hn : n=3*z+g) (h4 : n<4*z) (h2 : 2*y<n) (h3 : n<3*(y+1)) :
    |(∑ F ∈ monicIrredFinsetK K n, shiftedChen h n (F+h)) -
      sieveSumReal (shiftedChen h n) h n z y| ≤
      (∑ F ∈ stripPolynomials K n y, majorant h (F+h) n) +
      2*(∑ F ∈ tripleSupport K z g, majorant h (F+h) n) := by
  let H (M : K[X]) := if M=0 then |shiftedChen h n M| else majorant h M n
  have dom (M : K[X]) : |shiftedChen h n M| ≤ H M := by
    by_cases hM : M=0
    · simp [H,hM]
    · simpa only [H,ite_eq_right hM,shiftedChen] using actual_majorant h M n hM
  have S : (∑ F ∈ stripPolynomials K n y, H (F+h)) =
      (∑ F ∈ stripPolynomials K n y, majorant h (F+h) n) := by
    apply sum_congr rfl
    intro F hF
    have nd := (mem_stripPolynomials.mp hF).2.1
    simp only [H,ite_eq_right (add_ne_zero_at_degree nd hd)]
  have T : (∑ F ∈ tripleSupport K z g, H (F+h)) =
      (∑ F ∈ tripleSupport K z g, majorant h (F+h) n) := by
    apply sum_congr rfl
    intro F hF
    have nd := (tripleSupport_degree hF).trans hn.symm
    simp only [H,ite_eq_right (add_ne_zero_at_degree nd hd)]
  simpa only [S,T] using weighted_transition_le (shiftedChen h n) H h dom hz hn h4 h2 h3

end SuperPolyChar2.Part54CActualTransition
#print axioms SuperPolyChar2.Part54CActualTransition.actual_transition_le
