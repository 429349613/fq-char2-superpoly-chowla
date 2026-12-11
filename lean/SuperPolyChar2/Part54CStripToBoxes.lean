import SuperPolyChar2.Part54CStripPairCover
import SuperPolyChar2.Part54CStripBoxes
import SuperPolyChar2.Part54CTransitionFinalize

/-! # Actual balanced-semiprime majorant in the common unit pair boxes -/
namespace SuperPolyChar2.Part54CStripToBoxes
open Polynomial Finset Filter UniqueFactorizationMonoid Part46a Part46d Part54CStripBinaryBox Part54CStripPairCover
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part54CStripAux Part54CStripBoxes Part54CStripMajorant Part54CActualTransition Part54CTriprimeBoxCover
open scoped Classical Topology

private theorem rough_of_irreducible {K : Type*} [Field K] {z : ℕ}
    {P : K[X]} (hm : P.Monic) (hi : Irreducible P)
    (hs : z≤P.natDegree) : Rough z P := by
  intro Q hq
  obtain ⟨qi,qm,dvd⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hq
  have e := monic_prime_dvd_prime_eq qm hm qi.prime hi.prime dvd
  rwa [e]

theorem strip_majorant_le_boxes {n y : ℕ} (hd : shift.natDegree<n)
    (hsmall : shift.natDegree<auxCut n) (hcut : auxCut n≤y+1) :
    (∑ G ∈ stripPolynomials F n y, majorant shift (G+shift) n) ≤
      ∑ A ∈ Icc (y+1) (n/2), boxMass shift n A := by
  let H (M : F[X]) : ℝ := if M=0 then 0 else majorant shift M n
  have hn (M : F[X]) : 0≤H M := by
    by_cases e : M=0
    · simp [H,e]
    · simpa only [H,ite_eq_right e] using (abs_nonneg _).trans (actual_majorant shift M n e)
  have cover := weighted_strip_cover n y H hn
  have eq : (∑ G ∈ stripPolynomials F n y, H (G+shift)) =
      (∑ G ∈ stripPolynomials F n y, majorant shift (G+shift) n) := by
    apply sum_congr rfl
    intro G hg
    exact ite_eq_right (add_ne_zero_at_degree (mem_stripPolynomials.mp hg).2.1 hd)
  rw [eq] at cover
  refine cover.trans (sum_le_sum ?_)
  intro A hA
  have hAn : A≤n := (mem_Icc.mp hA).2.trans (Nat.div_le_self n 2)
  have sub : primePairRow n A ⊆ roughPairRow F (auxCut n) n A := by
    intro p hp
    obtain ⟨hp1,hp2⟩ := mem_product.mp hp
    obtain ⟨m1,i1,d1⟩ := mem_monicIrredFinsetK_iff.mp hp1
    obtain ⟨m2,i2,d2⟩ := mem_monicIrredFinsetK_iff.mp hp2
    obtain ⟨lo,hi⟩ := mem_Icc.mp hA
    exact mem_product.mpr
      ⟨mem_roughMonics.mpr ⟨m1,d1,rough_of_irreducible m1 i1 (by omega)⟩,
        mem_roughMonics.mpr ⟨m2,d2,rough_of_irreducible m2 i2 (by omega)⟩⟩
  calc
    _ ≤ ∑ p ∈ roughPairRow F (auxCut n) n A, H (p.1*p.2+shift) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => hn _)
    _ = ∑ p ∈ roughPairRow F (auxCut n) n A, majorant shift (p.1*p.2+shift) n := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨p1,p2⟩ := mem_product.mp hp
      obtain ⟨m1,d1,_⟩ := mem_roughMonics.mp p1
      obtain ⟨m2,d2,_⟩ := mem_roughMonics.mp p2
      have hdeg : (p.1*p.2).natDegree=n := by rw [m1.natDegree_mul m2,d1,d2]; omega
      exact ite_eq_right (add_ne_zero_at_degree hdeg hd)
    _ ≤ _ := rough_cover_le_box shift_monic hd hsmall le_rfl hAn

open Part49c Part54CScheduledTransition Part54CTransitionFinalize

private theorem degree_sum_bound (A B : ℕ) (mass : ℕ → ℝ) {R : ℝ}
    (bound : ∀ i∈Icc A B, mass i ≤ R) :
    (∑ i∈Icc A B, mass i) ≤ ((B+1-A:ℕ):ℝ)*R := by
  calc
    _ ≤ ∑ _i∈Icc A B, R := sum_le_sum bound
    _ = _ := by simp [Nat.card_Icc,nsmul_eq_mul]

/-- The exact common per-box estimate suffices on the union of the two
actual scheduled windows. No assumption on the sign of the original
weighted sum is needed. -/
theorem actual_transition_of_pointwise_boxes {b C : ℝ} (hb : 1<b) (C0 : 0≤C)
    (boxes : ∀ᶠ n : ℕ in atTop, ∀ A : ℕ,
      A∈Icc (topMark (qK F) shift.natDegree n+1) (n/2) ∨
      A∈Icc (Part47f.roughCut n) (n/3) →
      boxMass shift n A ≤ C*(qK F:ℝ)^n/(n:ℝ)^3 + (qK F:ℝ)^n/b^n) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * transitionError shift n / (qK F:ℝ)^n) atTop (𝓝 0) := by
  have q2 : 2≤qK F := Fintype.one_lt_card
  obtain ⟨_,_,G⟩ := fast_geometry (q:=qK F) q2 shift.natDegree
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
  apply actual_transition_from_box_bounds shift hb (C:=C) (D:=C)
  · filter_upwards [fit,boxes] with n f E
    let y := topMark (qK F) shift.natDegree n
    let R := C*(qK F:ℝ)^n/(n:ℝ)^3 + (qK F:ℝ)^n/b^n
    have R0 : 0≤R := by unfold R; positivity
    have hcut : auxCut n≤y+1 := by have := f.2.2.1; have := f.2.2.2.1; omega
    change stripMass shift n ≤ ((n/2-y+1:ℕ):ℝ)*R
    calc
      _ ≤ ∑ A∈Icc (y+1) (n/2), boxMass shift n A := strip_majorant_le_boxes f.1 f.2.1 hcut
      _ ≤ ((n/2+1-(y+1):ℕ):ℝ)*R :=
        degree_sum_bound _ _ _ (fun i hi=>E i (Or.inl hi))
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast
          (show n/2+1-(y+1) ≤ n/2-y+1 by omega)) R0
  · filter_upwards [fit,boxes] with n f E
    let z := Part47f.roughCut n
    let R := C*(qK F:ℝ)^n/(n:ℝ)^3 + (qK F:ℝ)^n/b^n
    have R0 : 0≤R := by unfold R; positivity
    have sm : shift.natDegree<z := f.2.1.trans_le f.2.2.1
    change tripleMass shift n ≤ ((n/3-z+1:ℕ):ℝ)*R
    calc
      _ ≤ ∑ A∈Icc z (n/3), boxMass shift n A :=
        triple_majorant_le_boxes shift_monic f.1 sm f.2.2.1 f.2.2.2.2
      _ ≤ ((n/3+1-z:ℕ):ℝ)*R :=
        degree_sum_bound _ _ _ (fun i hi=>E i (Or.inr hi))
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast
          (show n/3+1-z ≤ n/3-z+1 by omega)) R0

end SuperPolyChar2.Part54CStripToBoxes

#print axioms SuperPolyChar2.Part54CStripToBoxes.strip_majorant_le_boxes
#print axioms SuperPolyChar2.Part54CStripToBoxes.actual_transition_of_pointwise_boxes
