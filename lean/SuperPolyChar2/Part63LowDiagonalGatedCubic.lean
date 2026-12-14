import SuperPolyChar2.Part63LowDiagonalFrozenCubic
import SuperPolyChar2.Part63LowDiagonalGate
import SuperPolyChar2.Part41fGoodFibre

/-! Short retained Möbius gate, summed over the entire square-translation
box. A short tag only selects compatible frozen classes; class count
does not multiply the cubic error. -/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part39a Part36b1b
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeDegreeLTK

def compactLowCubicRate (K : Type*) [Field K] [Fintype K] (ρ H : ℕ) : ℝ :=
  (2 / Real.sqrt ((qK K:ℝ)^ρ) + 511 * ((qK K:ℝ)^H)⁻¹)^((512:ℝ)⁻¹)

omit [Fintype K] in
private theorem compactLow_gate_residue [CharP K 2] {R Rf : K[X]}
    (hR : R ∣ Rf) (π Z s Q e w x : K[X]) :
    R ∣ compactLowActualRow s Q e (Z+π*(w+Rf*x)^2) ↔
    R ∣ compactLowActualRow s Q e (Z+π*w^2) := by
  have h : compactLowActualRow s Q e (Z+π*(w+Rf*x)^2) =
      compactLowActualRow s Q e (Z+π*w^2) + (s^2*Q*π)*(Rf*x)^2 := by
    unfold compactLowActualRow
    rw [CharTwo.add_sq]
    ring
  have hdiv : R ∣ (s^2*Q*π)*(Rf*x)^2 :=
    dvd_mul_of_dvd_right ((hR.trans (dvd_mul_right Rf x)).trans (dvd_pow_self _ (by decide))) _
  rw [h]
  exact ⟨fun hh => by simpa using dvd_sub hh hdiv,fun hh => dvd_add hh hdiv⟩

private theorem compactLow_box_const_mask_average {Rf : K[X]} {m N : ℕ}
    (hRf : Rf.Monic) (hm : Rf.natDegree ≤ m) (hN : 0 < N) (f : K[X] → ℝ)
    (A : K[X] → Prop) [DecidablePred A] {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ (w : degreeLT K Rf.natDegree) (x : degreeLT K (m-Rf.natDegree)),
      A (w.val+Rf*x.val) ↔ A w.val)
    (hf : ∀ w : degreeLT K Rf.natDegree,
      |wAvg (fun x : degreeLT K (m-Rf.natDegree) => f (w.val+Rf*x.val))|^N ≤ B) :
    |wAvg (fun W : degreeLT K m => if A W.val then f W.val else 0)| ≤ B^((N:ℝ)⁻¹) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h := Part41f.abs_box_mean_le_of_residue hRf hm (fun W => if A W then f W else 0)
    (B^((N:ℝ)⁻¹)) (fun w => by
      simp only [hA]
      by_cases hw : A w.val
      · simp only [hw,ite_true]
        have hR := (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) hB
          hN').mpr (by simpa only [Real.rpow_natCast] using hf w)
        simpa only [wAvg,card_degreeLTK,Nat.cast_pow] using hR
      · simp only [hw,ite_false,sum_const_zero,zero_div,abs_zero]
        positivity)
  simpa only [wAvg,card_degreeLTK,Nat.cast_pow] using h

/-- Summation of the actual short Möbius tags. The quadratic fibre bound
is applied after fixing the genuine residue condition R∣A(W). -/
private theorem compactLow_short_gate_mean_bound {h : K[X]} {H m : ℕ}
    (F : K[X] → K[X]) (f : K[X] → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ R ∈ compactLowShortTags h H,
      |wAvg (fun v : degreeLT K m => if R ∣ F v.val then f v.val else 0)| ≤ B) :
    |wAvg (fun v : degreeLT K m => compactLowShortGate h H (F v.val) * f v.val)| ≤
      ((monicDivisorsK h).card:ℝ)*B := by
  let S := compactLowShortTags h H
  have hEq : wAvg (fun v : degreeLT K m => compactLowShortGate h H (F v.val) * f v.val) =
      ∑ R ∈ S,(muK R:ℝ)*wAvg (fun v : degreeLT K m =>
        if R ∣ F v.val then f v.val else 0) := by
    unfold wAvg compactLowShortGate
    simp only [sum_mul]
    rw [sum_comm,sum_div]
    apply sum_congr rfl
    intro R _
    rw [← mul_div_assoc,mul_sum]
    congr 1
    apply sum_congr rfl
    intro v _
    by_cases h : R ∣ F v.val <;> simp [h]
  rw [hEq]
  calc
    _ ≤ ∑ R ∈ S, |(muK R:ℝ) * wAvg (fun v : degreeLT K m =>
        if R ∣ F v.val then f v.val else 0)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S,B := by
      apply sum_le_sum
      intro R hR
      rw [abs_mul, ← one_mul B]
      exact mul_le_mul (by exact_mod_cast abs_muK_le_one R) (hb R hR)
        (abs_nonneg _) (by norm_num)
    _ ≤ _ := by
      have hsub : S ⊆ monicDivisorsK h := (filter_subset ..).trans (filter_subset ..)
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) hB

set_option maxHeartbeats 1000000 in
/-- The original short-gated low-axis main term on a retained good
two-witness fibre. This calls the real cubic bound for every retained
short tag and sums all frozen classes before replacing the genuine gate. -/
theorem compactLow_good_shortgate_full [CharP K 2] {a r k m H : ℕ} {π Z h : K[X]}
    (hp : IsMonicOfDegree π r) (hπ : Irreducible π)
    (hZ : IsMonicOfDegree Z a) (ha : r+2*m=a+1) (hk : r+a=2*k+1)
    (hk₀ : 1 ≤ k) (hH : 1 ≤ H) (hh : h ≠ 0)
    (s Q e P : Fin 2 → K[X]) (ρ : Fin 2 → ℕ)
    (hs : ∀ i, (s i).Monic) (hQm : ∀ i, (Q i).Monic)
    (hQsq : ∀ i, Squarefree (Q i))
    (hπQ : ∀ i, ¬ π ∣ Q i)
    (hπA : ∀ i, ¬ π ∣ compactLowActualRow (s i) (Q i) (e i) Z)
    (heC : ∀ i, IsCoprime ((s i)^2*Q i) (e i))
    (he : ∀ i, (e i).degree < ((2*(s i).natDegree+(Q i).natDegree+a:ℕ):WithBot ℕ))
    (hPw : ∀ i, P i ∈ compactLowWitnessPool (ρ i) ((s 1)^2*Q 1) ((s 0)^2*Q 0))
    (hρ : Function.Injective ρ)
    (hGood :
      let C := fun i => compactLowOdd π (s i) (Q i) (e i) Z
      (∀ i, P i ∣ C i ∧ ¬(P i)^2 ∣ C i) ∧ ¬ P 0 ∣ C 1 ∧
        (∀ i, (sqfullPartK (C i)).natDegree ≤ H))
    (hGap : ∀ i, 2*(s i).natDegree+(Q i).natDegree+r+6*H+2 ≤ ρ i)
    (hRoom : 2*ρ 0+5*H+2 ≤ m) (hOther : ρ 1+6*H+2 ≤ m) :
    |wAvg (fun v : degreeLT K m =>
      compactLowShortGate h H (compactLowActualRow (s 0) (Q 0) (e 0) (Z+π*v.val^2)) *
      ∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) (Z+π*v.val^2)):ℝ))| ≤
        ((monicDivisorsK h).card:ℝ)*compactLowCubicRate K (ρ 0) H := by
  let F (w : K[X]) := compactLowActualRow (s 0) (Q 0) (e 0) (Z+π*w^2)
  let g (w : K[X]) := ∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) (Z+π*w^2)):ℝ)
  refine compactLow_short_gate_mean_bound F g (by unfold compactLowCubicRate; positivity) ?_
  intro R hR
  obtain ⟨hS,hRh⟩ := mem_filter.mp hR
  obtain ⟨hR',_⟩ := mem_filter.mp hS
  have hRm := ((mem_monicDivisorsK hh).mp hR').1
  let C := fun i => compactLowOdd π (s i) (Q i) (e i) Z
  let Rf := compactLowFreeze C R
  have hRf : Rf.Monic := compactLowFreeze_monic C hRm
  have hRfD : Rf.natDegree ≤ 5*H+2 := compactLowFreeze_degree C hRm hRh hGood.2.2
  unfold compactLowCubicRate
  refine compactLow_box_const_mask_average (m := m) (N := 512) hRf (by omega) (by decide)
    g (fun W => R ∣ F W)
    (B := 2/Real.sqrt ((qK K:ℝ)^(ρ 0))+511*((qK K:ℝ)^H)⁻¹) (by positivity) ?_ ?_
  · intro w x
    exact compactLow_gate_residue (dvd_lcm_right (Part41e.freezeMod C) R) π Z
      (s 0) (Q 0) (e 0) w.val x.val
  · exact compactLow_good_fibre_cubic hp hπ hZ ha hk hk₀ hH s Q e P ρ hs hQm hQsq
      hπQ hπA heC he hPw hρ hRm hRh hGood hGap hRoom hOther

end
end SuperPolyChar2.Part63
