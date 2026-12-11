import SuperPolyChar2.Part54CStripRectangleCRT
import SuperPolyChar2.Part54CStripRectangleSupport

/-! # Error bound for the actual binary affine rectangle -/
namespace SuperPolyChar2.Part54CStripActualRectangle
open Finset Polynomial Char2Chowla.Part27a1 UniqueFactorizationMonoid
open Part53FiniteGaussBinary Part54CBinaryFourier
open Part54CStripRectangle Part54CStripRectangleSupport
open scoped Classical
noncomputable section

local instance (a : ℕ) : Fintype (degreeLT F a) := fintypeDegreeLTK F a

set_option maxHeartbeats 800000 in
theorem binary_error {c : F[X]} [Fintype (AdjoinRoot c)] [Fintype (AdjoinRoot c)ˣ]
    (hc : c.Monic) (hs : Squarefree c) (hm : 0<c.natDegree)
    (a b : ℕ) (ha : a ≤ c.natDegree) (hb : b ≤ c.natDegree)
    (p q : AdjoinRoot c) (h j target : (AdjoinRoot c)ˣ) :
    |(∑ u : (AdjoinRoot c)ˣ, indicator a p h (u:AdjoinRoot c) *
        indicator b q j (↑(target*u⁻¹):AdjoinRoot c)) -
        (2:ℝ)^(a+b) * (Fintype.card (AdjoinRoot c)ˣ:ℝ)/(2:ℝ)^(2*c.natDegree)| ≤
      (4:ℝ)^(normalizedFactors c).toFinset.card * Real.sqrt ((2:ℝ)^c.natDegree) := by
  let R := AdjoinRoot c
  let m := c.natDegree
  let f : R → ℝ := indicator a p h
  let g : R → ℝ := indicator b q j
  let U := degreeLT F (m-a) × degreeLT F (m-b)
  let e : U ↪ (R × R) :=
    ⟨fun x => (dualEmbed hc a h x.1,dualEmbed hc b j x.2), by
      intro x y H
      exact Prod.ext ((dualEmbed hc a h).injective (congrArg Prod.fst H))
        ((dualEmbed hc b j).injective (congrArg Prod.snd H))⟩
  let A (k : R) := Part54CStripFourier.transform phaseR f k
  let B (l : R) := Part54CStripFourier.transform phaseR g l
  let L (k l : R) := (Part56KloostermanCRT.complete phase k (l*(target:R)) : ℝ)
  let T (z : R × R) := A z.1*B z.2*L z.1 z.2
  have e0 : e 0=0 := Prod.ext (dualEmbed_zero hc a h) (dualEmbed_zero hc b j)
  have hvanish (z : R × R) (hz : ∀ x : U, e x ≠ z) : T z=0 := by
    by_cases H : ∃ k, dualEmbed hc a h k=z.1
    · obtain ⟨k,hk⟩ := H
      have J : ¬ ∃ l, dualEmbed hc b j l=z.2 := by
        rintro ⟨l,hl⟩
        exact hz (k,l) (Prod.ext hk hl)
      have E := indicator_transform_abs hc hm b hb q j z.2
      rw [ite_eq_right J,abs_eq_zero] at E
      change B z.2=0 at E
      simp [T,E]
    · have E := indicator_transform_abs hc hm a ha p h z.1
      rw [ite_eq_right H,abs_eq_zero] at E
      change A z.1=0 at E
      simp [T,E]
  have reind := supported_sum_sub_zero e e0 T hvanish
  have hA (k : degreeLT F (m-a)) : |A (dualEmbed hc a h k)| = (2:ℝ)^a := by
    exact (indicator_transform_abs hc hm a ha p h _).trans (ite_eq_left ⟨k,rfl⟩)
  have hB (l : degreeLT F (m-b)) : |B (dualEmbed hc b j l)| = (2:ℝ)^b := by
    exact (indicator_transform_abs hc hm b hb q j _).trans (ite_eq_left ⟨l,rfl⟩)
  have zphase : phaseR (0:R)=1 := by simp [phaseR,phase_zero hc]
  have a0 : A 0=(2:ℝ)^a := by
    have W := hA 0
    rw [dualEmbed_zero] at W
    have Apos : 0 ≤ A 0 := by
      unfold A Part54CStripFourier.transform f indicator
      simp only [zero_mul,zphase,mul_one]
      exact sum_nonneg (fun _ _ => by split <;> norm_num)
    exact (abs_of_nonneg Apos).symm.trans W
  have b0 : B 0=(2:ℝ)^b := by
    have W := hB 0
    rw [dualEmbed_zero] at W
    have Bpos : 0 ≤ B 0 := by
      unfold B Part54CStripFourier.transform g indicator
      simp only [zero_mul,zphase,mul_one]
      exact sum_nonneg (fun _ _ => by split <;> norm_num)
    exact (abs_of_nonneg Bpos).symm.trans W
  have l0 : L 0 0=(Fintype.card (AdjoinRoot c)ˣ:ℝ) := by
    unfold L Part56KloostermanCRT.complete
    simp [phase_zero hc]
  have E0 : T 0=(2:ℝ)^(a+b)*(Fintype.card (AdjoinRoot c)ˣ:ℝ) := by
    change A 0 * B 0 * L 0 0 = _
    rw [a0,b0,l0,pow_add]
  have E := actual_completion hc hm target f g
  have Eq : (∑ u : (AdjoinRoot c)ˣ, f (u:R)*g (↑(target*u⁻¹):R)) -
      (2:ℝ)^(a+b)*(Fintype.card (AdjoinRoot c)ˣ:ℝ)/(2:ℝ)^(2*m) =
      (∑ x ∈ Part54CStripGcd.rows F (m-a) (m-b), T (e x))/(2:ℝ)^(2*m) := by
    rw [E,card_residue hc,Nat.cast_pow,show ((2:ℕ):ℝ)=2 by norm_num,
      ←pow_mul,mul_comm m 2]
    have EP := Fintype.sum_prod_type T
    change (∑ z : R×R,T z) =
      ∑ k : R, ∑ l : R, Part54CStripFourier.transform phaseR f k *
        Part54CStripFourier.transform phaseR g l *
          (Part56KloostermanCRT.complete phase k (l*(target:R)) : ℝ) at EP
    rw [←EP]
    change ((∑ z : R × R,T z)/(2:ℝ)^(2*m)) - _ = _
    rw [←sub_div,←E0,reind]
    congr 1
    apply sum_congr
    · ext x
      simp only [Part54CStripGcd.rows,mem_erase,mem_univ,and_true]
      rfl
    · intro x _
      rfl
  have hω : (irredSuppK c).card = (normalizedFactors c).toFinset.card := by
    apply congrArg Finset.card
    ext s
    simp only [irredSuppK, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hc.ne_zero]
    let _ : DecidableEq F := Classical.decEq F
    exact Polynomial.mem_normalizedFactors_iff hc.ne_zero
  have hq : qK F=2 := rfl
  have r := error_of_reindexed_rows m a b ha hb hc hs rfl
    _ _ (fun x => A (e x).1) (fun x => B (e x).2) (fun x => L (e x).1 (e x).2)
    (by rw [hq]; exact Eq)
    (fun x => by rw [hq]; exact (hA x.1).le)
    (fun x => by rw [hq]; exact (hB x.2).le)
    ?_
  · simpa only [hq, Nat.cast_ofNat,hω] using r
  · intro x _
    rw [hq,hω]
    push_cast
    have H := Part54CStripRectangleCRT.scaled_complete hc hs x.1.val x.2.val h⁻¹ (j⁻¹*target)
    change |(Part56KloostermanCRT.complete phase
      (AdjoinRoot.mk c x.1.val * (↑h⁻¹:R))
      ((AdjoinRoot.mk c x.2.val * (↑j⁻¹:R))*(target:R)) : ℝ)| ≤ _
    simpa only [Units.val_mul,mul_assoc] using H

end
end SuperPolyChar2.Part54CStripActualRectangle
#print axioms SuperPolyChar2.Part54CStripActualRectangle.binary_error
