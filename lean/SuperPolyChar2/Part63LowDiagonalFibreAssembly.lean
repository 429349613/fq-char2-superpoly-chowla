import SuperPolyChar2.Part63LowDiagonalWitnessMask
import SuperPolyChar2.Part63LowDiagonalPhysicalFibres
import SuperPolyChar2.Part63LowDiagonalGatedCubic
import SuperPolyChar2.Part63LowDiagonalThickTail

/-! Summing the actual low-diagonal marked contributions after the
full Z ↔ (U,W) bijection. No conditioning on the original h-unit gate is
used by the variance or the two bad-row masses. -/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part32a Part39a Part36b1b
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

omit [Fintype K] [CharP K 2] in
private theorem compactLow_axis_affine_mask_fixed (π L e Z W : K[X]) :
    π ∣ L*(Z+π*W^2)+e ↔ π ∣ L*Z+e := by
  have he : L*(Z+π*W^2)+e = (L*Z+e)+π*(L*W^2) := by ring
  rw [he]
  constructor
  · intro h
    have hd := dvd_sub h (dvd_mul_right π (L*W^2))
    rwa [show (L*Z+e)+π*(L*W^2)-π*(L*W^2) = L*Z+e by ring] at hd
  · intro h
    exact dvd_add h (dvd_mul_right ..)

omit [Fintype K] [CharP K 2] in
private theorem compactLow_axis_product_mask_fixed {π : K[X]} (hπ : Irreducible π)
    (D M e f Z W : K[X]) :
    π ∣ (M*(Z+π*W^2)+e)*(D*(Z+π*W^2)+f) ↔ π ∣ (M*Z+e)*(D*Z+f) := by
  rw [hπ.prime.dvd_mul,hπ.prime.dvd_mul,compactLow_axis_affine_mask_fixed,
    compactLow_axis_affine_mask_fixed]

/-- Exact single-axis marked average, on full Z. Both the witness weight
and π∤AB are constant on each physical square fibre; only f varies. -/
theorem compactLow_masked_axis_reindex {π D M s₀ Q₀ e s₁ Q₁ f : K[X]} {a r m k ρ σ : ℕ}
    (hp : IsMonicOfDegree π r) (hπ : Irreducible π) (hr : 0 < r)
    (hm : r+2*m=a+1) (hk : r+a=2*k+1) :
    ∃ base : MonicDegK K k → MonicDegK K a,
    (∀ U, axisD π (base U).val = U.val) ∧
    ∀ g : K[X] → ℝ,
    (𝔼 Z : MonicDegK K a, g Z.val * compactLowMaskedValue ρ σ D M s₀ Q₀ e s₁ Q₁ f π Z) =
      𝔼 U : MonicDegK K k,
        (𝔼 w : degreeLT K m, g ((base U).val+π*w.val^2)) *
          (if π ∣ (M*(base U).val+e)*(D*(base U).val+f) then 0 else
            compactLowConductorWitness ρ σ D M s₀ Q₀ e s₁ Q₁ f π U.val) := by
  obtain ⟨base,E,hE⟩ := compactLow_axis_fibre_equiv hp hπ hr hm hk
  refine ⟨base,?_,?_⟩
  · intro U
    have he := (hE U 0).1
    change (E (U,0)).val = (base U).val+π*(0:K[X])^2 at he
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at he
    rw [← he,(hE U 0).2]
  · intro g
    calc
      _ = 𝔼 p : MonicDegK K k × degreeLT K m,
          g ((base p.1).val+π*p.2.val^2) *
            (if π ∣ (M*(base p.1).val+e)*(D*(base p.1).val+f) then 0 else
              compactLowConductorWitness ρ σ D M s₀ Q₀ e s₁ Q₁ f π p.1.val) := by
        symm
        apply Fintype.expect_equiv E
        rintro ⟨U,w⟩
        simp only [compactLowMaskedValue,compactLowRawValue]
        rw [(hE U w).2,(hE U w).1,compactLow_axis_product_mask_fixed hπ]
      _ = _ := by
        rw [← univ_product_univ,expect_product]
        apply expect_congr rfl
        intro U _
        rw [expect_mul]

omit [Fintype K] [CharP K 2] in
theorem compactLow_witness_count_card (S : Finset K[X]) (F : K[X]) :
    compactLowWitnessCount S F = ((S.filter (· ∣ F)).card:ℝ) := by
  unfold compactLowWitnessCount
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

omit [Fintype K] [CharP K 2] in
theorem compactLow_cross_count_card (S : Finset K[X]) (C₀ C₁ : K[X]) :
    compactLowCrossCount S C₀ C₁ = (((S.filter (· ∣ C₀)).filter (· ∣ C₁)).card:ℝ) := by
  unfold compactLowCrossCount
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext P
  simp only [mem_filter]
  tauto

omit [CharP K 2] in
private theorem compactLow_individual_witness_cap {D M F : K[X]} {ρ : ℕ}
    (hρ : 0 < ρ) (hF : F ≠ 0) :
    compactLowWitnessCount (compactLowWitnessPool ρ D M) F ≤ ((F.natDegree/ρ:ℕ):ℝ) := by
  rw [compactLow_witness_count_card]
  have hsub : (compactLowWitnessPool ρ D M).filter (· ∣ F) ⊆
      (monicIrredFinsetK K ρ).filter (· ∣ F) := by
    intro P hP
    obtain ⟨hp,hd⟩ := mem_filter.mp hP
    exact mem_filter.mpr ⟨(mem_lowDiagonalWitnessSet.mp hp).1,hd⟩
  exact_mod_cast (card_le_card hsub).trans (Part33a.card_irred_dvd_le hF hρ)

omit [Fintype K] [CharP K 2] in
private theorem compactLow_simple_of_small_squarefull {F P : K[X]}
    (hF : F ≠ 0) (hPm : P.Monic) (hP : Irreducible P)
    (hd : (sqfullPartK F).natDegree < P.natDegree) : ¬ P^2 ∣ F := by
  intro h2
  have hm := (pow_dvd_iff_multK_le hPm hP.prime hF 2).mp h2
  have hi := (mem_irredSuppK_iff hF).mpr
    ⟨hPm,hP,(dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans h2⟩
  have hdiv : P ∣ sqfullPartK F :=
    (dvd_pow_self _ (by omega : multK F P ≠ 0)).trans
      (dvd_prod_of_mem (fun Q => Q^multK F Q) (mem_filter.mpr ⟨hi,hm⟩))
  exact (not_le_of_gt hd) (natDegree_le_of_dvd hdiv (sqfullPartK_monic F).ne_zero)

/-- Finite weighted split: a bad entire row is charged to thickness,
and a bad selected mark is charged to its own collision count. -/
private theorem compactLow_mark_pair_split {I J : Type*} (S : Finset I) (T : Finset J)
    (bad : Prop) [Decidable bad] (collision : I → Prop) [DecidablePred collision]
    {x A B : ℝ} (_hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B) (hxB : x ≤ B)
    (hxA : ∀ p ∈ S, ∀ q ∈ T, ¬ bad → ¬ collision p → x ≤ A) :
    x * S.card * T.card ≤ S.card*T.card*A +
      B*(if bad then (S.card:ℝ)*T.card else 0) +
        B*((S.filter collision).card:ℝ)*T.card := by
  have hcardS : (0:ℝ) ≤ S.card := by positivity
  have hcardT : (0:ℝ) ≤ T.card := by positivity
  have hBT : (0:ℝ) ≤ B*((S.filter collision).card:ℝ)*T.card := by positivity
  by_cases h : bad
  · rw [ite_eq_left h]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxB hcardS) hcardT
    nlinarith only [h1,hBT,show 0 ≤ (S.card:ℝ)*T.card*A by positivity]
  · rw [ite_eq_right h,mul_zero,add_zero]
    let S₀ := S.filter (fun p => ¬ collision p)
    let S₁ := S.filter collision
    have hcard : (S.card:ℝ) = (S₀.card:ℝ)+S₁.card := by
      exact_mod_cast (card_filter_add_card_filter_not collision (s := S)).symm.trans
        (Nat.add_comm ..)
    have hGood : x * S₀.card * T.card ≤ A*S₀.card*T.card := by
      calc
        _ = ∑ p ∈ S₀, ∑ _q ∈ T,x := by simp [mul_comm,mul_left_comm,mul_assoc]
        _ ≤ ∑ _p ∈ S₀, ∑ _q ∈ T,A := by
          apply sum_le_sum
          intro p hp
          apply sum_le_sum
          intro q hq
          exact hxA p (mem_filter.mp hp).1 q hq h (mem_filter.mp hp).2
        _ = _ := by simp [mul_comm,mul_left_comm,mul_assoc]
    have hcoll := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hxB (by positivity : (0:ℝ) ≤ S₁.card)) hcardT
    have hA₀ : (S₀.card:ℝ) ≤ S.card := by exact_mod_cast card_filter_le _ _
    have hA1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hA₀ hcardT) hA
    change x * S.card * T.card ≤ S.card*T.card*A + B*S₁.card*T.card
    calc
      _ = x*S₀.card*T.card+x*S₁.card*T.card := by rw [hcard]; ring
      _ ≤ A*S₀.card*T.card+B*S₁.card*T.card := add_le_add hGood hcoll
      _ ≤ _ := by nlinarith only [hA1]

omit [CharP K 2] in
theorem compactLow_short_gate_abs {h : K[X]} (H : ℕ) (F : K[X]) :
    |compactLowShortGate h H F| ≤ ((monicDivisorsK h).card:ℝ) := by
  unfold compactLowShortGate
  calc
    _ ≤ ∑ R ∈ compactLowShortTags h H, |if R ∣ F then (muK R:ℝ) else 0| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _R ∈ compactLowShortTags h H,(1:ℝ) := by
      apply sum_le_sum
      intro R hR
      split_ifs
      · exact_mod_cast abs_muK_le_one R
      · norm_num
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast card_le_card (show compactLowShortTags h H ⊆ monicDivisorsK h from
        (filter_subset ..).trans (filter_subset ..))

omit [CharP K 2] in
private theorem compactLow_short_product_abs {h : K[X]} (H : ℕ) (A : Fin 2 → K[X]) :
    |compactLowShortGate h H (A 0) * ∏ i, (muK (A i):ℝ)| ≤ ((monicDivisorsK h).card:ℝ) := by
  rw [abs_mul,Finset.abs_prod,← mul_one ((monicDivisorsK h).card:ℝ)]
  exact mul_le_mul (compactLow_short_gate_abs H _) (Finset.prod_le_one₀
    (fun _ _ => abs_nonneg _) (fun i _ => by exact_mod_cast abs_muK_le_one (A i)))
    (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by positivity)

set_option maxHeartbeats 2200000 in
/-- All good and bad low-diagonal marked fibres on one physical axis.
The shape and rate are explicit. The actual π∤AB mask is kept, the
short R gate is kept, and no extra bound is assumed on those fibres. -/
theorem compactLow_marked_short_main_le {a r k m H u : ℕ} {π h : K[X]}
    (hp : IsMonicOfDegree π r) (hir : Irreducible π) (hr : 0 < r)
    (hm : r+2*m=a+1) (hk : r+a=2*k+1) (hk₀ : 1 ≤ k) (hH : 1 ≤ H) (hh : h ≠ 0)
    (s Q e : Fin 2 → K[X]) (ρ : Fin 2 → ℕ)
    (hs : ∀ i, (s i).Monic) (hQm : ∀ i, (Q i).Monic) (hQsq : ∀ i, Squarefree (Q i))
    (he : ∀ i, (e i).degree < ((2*(s i).natDegree+(Q i).natDegree+a:ℕ):WithBot ℕ))
    (hπ : IsCoprime π (((s 1)^2*Q 1)*((s 0)^2*Q 0)*h))
    (hh₀ : IsCoprime ((s 0)^2*Q 0) h) (hh₁ : IsCoprime ((s 1)^2*Q 1) h)
    (hlift : ((s 0)^2*Q 0)*e 1 = ((s 1)^2*Q 1)*e 0+h)
    (hρ : Function.Injective ρ)
    (hGap : ∀ i, 2*(s i).natDegree+(Q i).natDegree+r+6*H+2 ≤ ρ i)
    (hRoom : 2*ρ 0+5*H+2 ≤ m) (hOther : ρ 1+6*H+2 ≤ m)
    (hsu : ∀ i, (s i).natDegree ≤ u) (hku : 3*u ≤ k) (hHu : 3*u ≤ H)
    (hFit : ∀ i, (s i).natDegree+(Q i).natDegree+2*u ≤ k) :
    let D := (s 1)^2*Q 1
    let M := (s 0)^2*Q 0
    let Δ := compactLowCrossDet π (s 0) (Q 0) (e 0) (s 1) (Q 1) (e 1)
    let B i : ℝ := ((((s i).natDegree+(Q i).natDegree+k)/ρ i:ℕ):ℝ)
    |𝔼 Z : MonicDegK K a,
      (compactLowShortGate h H (M*Z.val+e 0) *
        (∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) Z.val):ℝ))) *
      compactLowMaskedValue (ρ 0) (ρ 1) D M (s 0) (Q 0) (e 0) (s 1) (Q 1) (e 1) π Z| ≤
      ((monicDivisorsK h).card:ℝ) *
        (B 0*B 1*(compactLowCubicRate K (ρ 0) H +
          (((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 0).natDegree) +
           ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 1).natDegree))) +
          B 1 * ((Δ.natDegree/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0))) := by
  intro D M Δ B
  let T : ℝ := (monicDivisorsK h).card
  let A (i : Fin 2) (F : K[X]) := compactLowActualRow (s i) (Q i) (e i) F
  let F (z : K[X]) := compactLowShortGate h H (A 0 z) * ∏ i, (muK (A i z):ℝ)
  let C (i : Fin 2) (U : MonicDegK K k) := longConductor π (s i) (Q i) (e i) U.val
  let S (i : Fin 2) := compactLowWitnessPool (ρ i) D M
  let V (i : Fin 2) (U : MonicDegK K k) := compactLowWitnessCount (S i) (C i U)
  let X (U : MonicDegK K k) := compactLowCrossCount (S 0) (C 0 U) (C 1 U)
  let bad (U : MonicDegK K k) := H < (sqfullPartK (C 0 U)).natDegree ∨ H < (sqfullPartK (C 1 U)).natDegree
  let I (U : MonicDegK K k) : ℝ := if bad U then 1 else 0
  let Cgood : ℝ := T*compactLowCubicRate K (ρ 0) H
  have hT : 0 ≤ T := by positivity
  have hG : 0 ≤ Cgood := by unfold Cgood compactLowCubicRate; positivity
  have hB (i : Fin 2) : 0 ≤ B i := by positivity
  have hρpos (i : Fin 2) : 0 < ρ i := by have h := hGap i; omega
  have hCU (i : Fin 2) (U : MonicDegK K k) :=
    compact_axis_conductor_degree (hs i) (hQm i) hp U hk (he i)
  have hVU (i : Fin 2) (U : MonicDegK K k) : V i U ≤ B i := by
    have hC' := hCU i U
    have hdC : (C i U).natDegree = (s i).natDegree+(Q i).natDegree+k := hC'.natDegree_eq
    unfold V B
    rw [←hdC]
    exact compactLow_individual_witness_cap (hρpos i) hC'.monic.ne_zero
  have hVU₀ (i : Fin 2) (U : MonicDegK K k) : 0 ≤ V i U := by
    unfold V
    rw [compactLow_witness_count_card]
    positivity
  have hX₀ (U : MonicDegK K k) : 0 ≤ X U := by
    unfold X
    rw [compactLow_cross_count_card]
    positivity
  have hπQ (i : Fin 2) : ¬ π ∣ Q i := by
    intro hdiv
    have hmul : Q i ∣ D*M*h := by
      fin_cases i
      · exact ⟨D*(s 0)^2*h,by change D*M*h = Q 0*(D*(s 0)^2*h); unfold M; ring⟩
      · exact ⟨(s 1)^2*M*h,by change D*M*h = Q 1*((s 1)^2*M*h); unfold D; ring⟩
    exact hir.not_isUnit (hπ.isUnit_of_dvd (hdiv.trans hmul))
  have heC (i : Fin 2) : IsCoprime ((s i)^2*Q i) (e i) := by
    obtain ⟨hM,hD⟩ := compactLow_lift_offsets_coprime hh₁ hh₀ hlift
    fin_cases i
    · exact hM
    · exact hD
  obtain ⟨base,hBase,hEq⟩ := compactLow_masked_axis_reindex
    (D := D) (M := M) (s₀ := s 0) (Q₀ := Q 0) (e := e 0)
    (s₁ := s 1) (Q₁ := Q 1) (f := e 1) (ρ := ρ 0) (σ := ρ 1) hp hir hr hm hk
  let g (U : MonicDegK K k) := wAvg (fun w : degreeLT K m => F ((base U).val+π*w.val^2))
  have hmean (U : MonicDegK K k) : (𝔼 w : degreeLT K m, F ((base U).val+π*w.val^2)) = g U := by
    rw [expect_eq_sum_div_card,card_univ]
    rfl
  have hbound (U : MonicDegK K k) : |g U| ≤ T := by
    rw [← hmean]
    refine (abs_expect_le _ _).trans ?_
    rw [← expect_const (s := (univ : Finset (degreeLT K m))) ⟨0,mem_univ _⟩ T]
    exact expect_le_expect fun w _ =>
      compactLow_short_product_abs H (fun i => A i ((base U).val+π*w.val^2))
  have hPoint (U : MonicDegK K k) :
      |g U * (if π ∣ A 0 (base U).val * A 1 (base U).val then 0 else V 0 U * V 1 U)| ≤
        B 0*B 1*Cgood + T*(B 0*B 1*I U) + T*(X U)*B 1 := by
    by_cases hMask : π ∣ A 0 (base U).val * A 1 (base U).val
    · rw [ite_eq_left hMask,mul_zero,abs_zero]
      exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (hB 0) (hB 1)) hG)
        (mul_nonneg hT (mul_nonneg (mul_nonneg (hB 0) (hB 1)) (by unfold I; split_ifs <;> norm_num))))
        (mul_nonneg (mul_nonneg hT (hX₀ U)) (hB 1))
    · rw [ite_eq_right hMask,abs_mul,abs_of_nonneg (mul_nonneg (hVU₀ 0 U) (hVU₀ 1 U)),← mul_assoc]
      let S₀ := (S 0).filter (· ∣ C 0 U)
      let S₁ := (S 1).filter (· ∣ C 1 U)
      have hz0 : (S₀.card:ℝ) = V 0 U := (compactLow_witness_count_card _ _).symm
      have hz1 : (S₁.card:ℝ) = V 1 U := (compactLow_witness_count_card _ _).symm
      have hx' : ((S₀.filter (· ∣ C 1 U)).card:ℝ) = X U := (compactLow_cross_count_card _ _ _).symm
      have hGoodPoint (P₀ : K[X]) (hp₀ : P₀ ∈ S₀) (P₁ : K[X]) (hp₁ : P₁ ∈ S₁)
          (hTgood : ¬bad U) (hColl : ¬P₀ ∣ C 1 U) : |g U| ≤ Cgood := by
        obtain ⟨hp₀,hdiv0⟩ := mem_filter.mp hp₀
        obtain ⟨hp₁,hdiv1⟩ := mem_filter.mp hp₁
        let P (i : Fin 2) := if i = 0 then P₀ else P₁
        have hPw (i : Fin 2) : P i ∈ S i := by
          fin_cases i
          · exact hp₀
          · exact hp₁
        have hPath (i : Fin 2) : compactLowOdd π (s i) (Q i) (e i) (base U).val = C i U := by
          unfold compactLowOdd compactLowActualRow C
          rw [← longConductor_eq_axisD,hBase]
        have hThickness (i : Fin 2) : (sqfullPartK (C i U)).natDegree ≤ H := by
          fin_cases i
          · exact le_of_not_gt (fun h => hTgood (.inl h))
          · exact le_of_not_gt (fun h => hTgood (.inr h))
        have hsimple (i : Fin 2) : ¬ (P i)^2 ∣ C i U := by
          obtain ⟨hpm,hirr,hd,_⟩ := compactLowWitnessPool_spec.mp (hPw i)
          have hdeg : (sqfullPartK (C i U)).natDegree < (P i).natDegree := by
            rw [hd]
            have h0 := hThickness i
            have h1 := hGap i
            omega
          exact compactLow_simple_of_small_squarefull (hCU i U).monic.ne_zero hpm hirr hdeg
        have hdiv (i : Fin 2) : P i ∣ C i U := by
          fin_cases i
          · exact hdiv0
          · exact hdiv1
        have hNoPi (i : Fin 2) : ¬ π ∣ A i (base U).val := by
          fin_cases i
          · exact fun d => hMask (dvd_mul_of_dvd_left d _)
          · exact fun d => hMask (dvd_mul_of_dvd_right d _)
        have hZ : IsMonicOfDegree (base U).val a := ⟨(base U).property.2,(base U).property.1⟩
        have h := compactLow_good_shortgate_full hp hir hZ hm hk hk₀ hH hh s Q e P ρ
          hs hQm hQsq hπQ hNoPi heC he hPw hρ
          (by
            dsimp only
            simp only [hPath]
            exact ⟨fun i => ⟨hdiv i,hsimple i⟩,hColl,hThickness⟩)
          hGap hRoom hOther
        exact h
      have Hsplit := compactLow_mark_pair_split S₀ S₁ (bad U) (· ∣ C 1 U)
        (abs_nonneg (g U)) hG hT (hbound U) hGoodPoint
      rw [hz0,hz1,hx'] at Hsplit
      refine Hsplit.trans (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul (hVU 0 U) (hVU 1 U) (hVU₀ 1 U) (hB 0)) hG)
        ?_) ?_)
      · apply mul_le_mul_of_nonneg_left _ hT
        by_cases h : bad U
        · simp only [h,ite_true,I,mul_one]
          exact mul_le_mul (hVU 0 U) (hVU 1 U) (hVU₀ 1 U) (hB 0)
        · simp [h,I]
      · exact mul_le_mul_of_nonneg_left (hVU 1 U) (mul_nonneg hT (hX₀ U))
  have hThickness := compactLow_true_thick_pair_mean hp hk (hs 0) (hQm 0) (hs 1) (hQm 1)
    (hQsq 0) (hQsq 1) (he 0) (he 1) hπ hh₀ hh₁ hlift (hsu 0) (hsu 1) hku hHu (hFit 0) (hFit 1)
  have hColl := compactLow_cross_witness_tail (k := k) (hρpos 0) hir hπ hlift
  change |𝔼 Z : MonicDegK K a, F Z.val * compactLowMaskedValue (ρ 0) (ρ 1) D M
    (s 0) (Q 0) (e 0) (s 1) (Q 1) (e 1) π Z| ≤ _
  rw [hEq F]
  simp_rw [hmean]
  change |𝔼 U : MonicDegK K k, g U *
    (if π ∣ A 0 (base U).val * A 1 (base U).val then 0 else V 0 U * V 1 U)| ≤ _
  calc
    _ ≤ 𝔼 U : MonicDegK K k, (B 0*B 1*Cgood + T*(B 0*B 1*I U) + T*X U*B 1) :=
      (abs_expect_le _ _).trans (expect_le_expect fun U _ => hPoint U)
    _ ≤ _ := by
      have hU : (univ : Finset (MonicDegK K k)).Nonempty :=
        ⟨⟨Polynomial.X^k,(monic_X (R:=K)).pow _,by simp⟩,mem_univ _⟩
      simp only [expect_add_distrib,expect_const hU,← mul_expect,← expect_mul]
      have h1 : (𝔼 U : MonicDegK K k, I U) ≤
          ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 0).natDegree) +
            ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 1).natDegree) := hThickness
      have h2 : (𝔼 U : MonicDegK K k, X U) ≤
          ((Δ.natDegree/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0)) := hColl
      calc
        _ ≤ B 0*B 1*Cgood +
          T*(B 0*B 1*(((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 0).natDegree) +
            ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 1).natDegree))) +
          T*(((Δ.natDegree/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0)))*B 1 := by
            exact add_le_add (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h1 (mul_nonneg (hB 0) (hB 1))) hT))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hT) (hB 1))
        _ = _ := by
          unfold Cgood T
          ring

end
end SuperPolyChar2.Part63
