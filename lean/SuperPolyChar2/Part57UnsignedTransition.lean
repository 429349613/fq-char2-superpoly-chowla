import SuperPolyChar2.Part57JointDebit

/-! # Binary transition for the unsigned Chen table

The absolute strip and triprime masses both vanish at the normalized scale.
This transfers the original schedule to any weight bounded by the same
majorant, without inferring an unsigned estimate from a signed cancellation.
-/

namespace SuperPolyChar2.Part57UnsignedTransition

open Polynomial Filter Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46d Part47d Part49c Part54CStripBinaryBox Part54CStripMajorant
open Part54CWeightedTransition Part54CActualTransition Part54CScheduledTransition
open Part54CStripAggregation Part54CTransitionWidths Part54CStripAux Part54CStripBoxes
open Part54CStripToBoxes Part54CStripFinalAssembly Part54CStripConcreteMain
open scoped Classical Topology

/-- The two positive majorant masses are controlled separately, before
any choice of a bounded signed or unsigned multiplier. -/
theorem normalized_support_masses :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * stripMass shift n / (qK F:ℝ)^n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^2 * tripleMass shift n / (qK F:ℝ)^n) atTop (𝓝 0) := by
  obtain ⟨C,C0,M⟩ := weighted_zero_mode_upper
  obtain ⟨L,_,E⟩ := Part54CStripErrorComplete.eventual_box_error
  have q : (qK F:ℝ)=2 := by norm_num [qK]
  have q1 : 1<(qK F:ℝ) := by rw [q]; norm_num
  have q0 : 0<(qK F:ℝ) := zero_lt_one.trans q1
  obtain ⟨b,hb,A⟩ := exp_error_absorb (L:=L) q1 (by norm_num : (95/100:ℝ)<1)
  have same (n : ℕ) : Part54CStripError.mainMass n = signedBoxMain n := by
    unfold Part54CStripError.mainMass signedBoxMain Part54CStripAggregation.expand
    refine sum_congr (Finset.ext fun _ => by simp only [mem_product]) ?_
    intro r _
    rfl
  have boxes : ∀ᶠ n : ℕ in atTop, ∀ i : ℕ,
      i∈Icc (topMark (qK F) shift.natDegree n+1) (n/2) ∨
      i∈Icc (Part47f.roughCut n) (n/3) →
      |boxMass shift n i - signedBoxMain n| ≤ (qK F:ℝ)^n/b^n := by
    filter_upwards [E,A] with n e a i hi
    exact le_trans (by simpa only [q,same] using e i hi) a
  obtain ⟨_,_,G⟩ := fast_geometry (q:=qK F) Fintype.one_lt_card shift.natDegree
  have fit : ∀ᶠ n : ℕ in atTop, shift.natDegree<n ∧ shift.natDegree<auxCut n ∧
      auxCut n≤Part47f.roughCut n ∧ Part47f.roughCut n≤topMark (qK F) shift.natDegree n ∧
      n=3*Part47f.roughCut n+(n-3*Part47f.roughCut n) := by
    filter_upwards [G,Part47f.cutoff_geometry (C:=0) le_rfl,eventually_ge_atTop (301:ℕ)]
      with n H W large
    have z := W.2.2.2.2.1
    refine ⟨?_,?_,?_,H.2.2.1,W.2.2.2.1⟩
    · rw [shift_natDegree]; omega
    · rw [shift_natDegree]; unfold auxCut; omega
    · unfold auxCut; omega
  constructor
  · apply strip_normalized_tendsto (C:=C) q0 hb
      (fun n => n/2-topMark (qK F) shift.natDegree n) _ (stripWidth_small shift)
    · filter_upwards [fit] with n hn
      apply sum_nonneg
      intro P hp
      have ne := add_ne_zero_at_degree (mem_stripPolynomials.mp hp).2.1 hn.1
      exact (abs_nonneg _).trans (actual_majorant shift (P+shift) n ne)
    · filter_upwards [fit,M,boxes] with n hn hm he
      let y := topMark (qK F) shift.natDegree n
      have cut : auxCut n≤y+1 := hn.2.2.1.trans (hn.2.2.2.1.trans (Nat.le_succ _))
      have cover := strip_majorant_le_boxes hn.1 hn.2.1 cut
      have B := strip_le_boxes _ _ (fun _ => signedBoxMain n) _ _ _ cover
        (fun _ _ => show signedBoxMain n ≤ C*(qK F:ℝ)^n/(n:ℝ)^3 from hm)
        (fun i hi => he i (Or.inl hi))
      rw [Nat.card_Icc] at B
      exact B.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast
        (show n/2+1-(y+1) ≤ n/2-y+1 by omega)) (by positivity))
  · apply strip_normalized_tendsto (C:=C) q0 hb
      (fun n => n/3-Part47f.roughCut n) _ tripleWidth_small
    · filter_upwards [fit] with n hn
      apply sum_nonneg
      intro P hp
      have ne := add_ne_zero_at_degree ((tripleSupport_degree hp).trans hn.2.2.2.2.symm) hn.1
      exact (abs_nonneg _).trans (actual_majorant shift (P+shift) n ne)
    · filter_upwards [fit,M,boxes] with n hn hm he
      let z := Part47f.roughCut n
      have sm : shift.natDegree<z := hn.2.1.trans_le hn.2.2.1
      have cover := triple_majorant_le_boxes shift_monic hn.1 sm hn.2.2.1 hn.2.2.2.2
      have B := strip_le_boxes _ _ (fun _ => signedBoxMain n) _ _ _ cover
        (fun _ _ => show signedBoxMain n ≤ C*(qK F:ℝ)^n/(n:ℝ)^3 from hm)
        (fun i hi => he i (Or.inr hi))
      rw [Nat.card_Icc] at B
      exact B.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast
        (show n/3+1-z ≤ n/3-z+1 by omega)) (by positivity))

/-- Zero is not a shifted argument on the eventual degree layers.
Only domination on nonzero polynomials is required. -/
theorem dominated_transition (w : ℕ → F[X] → ℝ)
    (dom : ∀ n M, M ≠ 0 → |w n M| ≤ majorant shift M n) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 *
      |Part55ChenThreshold.ordinary shift n (w n) -
        sieveSumReal (w n) shift n (Part47f.roughCut n) (topMark (qK F) shift.natDegree n)| /
        (qK F:ℝ)^n) atTop (𝓝 0) := by
  obtain ⟨hs,ht⟩ := normalized_support_masses
  have U := hs.add (ht.const_mul (2:ℝ))
  rw [mul_zero,add_zero] at U
  apply squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (by positivity)) _ U
  obtain ⟨_,_,G⟩ := fast_geometry (q:=qK F) Fintype.one_lt_card shift.natDegree
  filter_upwards [G,Part47f.cutoff_geometry (C:=0) le_rfl,eventually_gt_atTop shift.natDegree]
    with n hg hc hd
  let H (M : F[X]) := if M=0 then |w n M| else majorant shift M n
  have bound (M : F[X]) : |w n M| ≤ H M := by
    by_cases hM : M=0
    · simp [H,hM]
    · simpa only [H,ite_eq_right hM] using dom n M hM
  have B := weighted_transition_le (w n) H shift bound hg.2.2.1 hc.2.2.2.1
    hc.2.2.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1
  have S : (∑ P ∈ stripPolynomials F n (topMark (qK F) shift.natDegree n), H (P+shift)) =
      stripMass shift n := by
    apply sum_congr rfl
    intro P hp
    exact ite_eq_right (add_ne_zero_at_degree (mem_stripPolynomials.mp hp).2.1 hd)
  have T : (∑ P ∈ tripleSupport F (Part47f.roughCut n) (n-3*Part47f.roughCut n), H (P+shift)) =
      tripleMass shift n := by
    apply sum_congr rfl
    intro P hp
    exact ite_eq_right (add_ne_zero_at_degree ((tripleSupport_degree hp).trans hc.2.2.2.1.symm) hd)
  rw [S,T] at B
  calc
    _ ≤ (n:ℝ)^2 * (stripMass shift n + 2*tripleMass shift n) / (qK F:ℝ)^n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left B (sq_nonneg _)) (by positivity)
    _ = _ := by ring

/-- Unconditional unsigned transition for the same binary Chen table and
the same scheduled outer sieve as the signed Part 54C theorem. -/
theorem unsigned_chen_transition :
    Tendsto (fun n : ℕ => (n:ℝ)^2 *
      |Part55ChenThreshold.ordinary shift n (Part57JointDebit.weight n) -
        sieveSumReal (Part57JointDebit.weight n) shift n (Part47f.roughCut n)
          (topMark (qK F) shift.natDegree n)| / (qK F:ℝ)^n) atTop (𝓝 0) := by
  apply dominated_transition Part57JointDebit.weight
  intro n M hM
  simpa [Part57JointDebit.weight,abs_mul,Part55Chen.polyLiouvilleR,Part55Chen.liouvilleR,
    abs_pow] using actual_majorant shift M n hM

end SuperPolyChar2.Part57UnsignedTransition

#print axioms SuperPolyChar2.Part57UnsignedTransition.normalized_support_masses
#print axioms SuperPolyChar2.Part57UnsignedTransition.dominated_transition
#print axioms SuperPolyChar2.Part57UnsignedTransition.unsigned_chen_transition
