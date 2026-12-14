import SuperPolyChar2.Part64LowMarkedMain
import SuperPolyChar2.Part64LowAverageStatement
import SuperPolyChar2.Part63LowDiagonalActualAverage
import SuperPolyChar2.Part63LowDiagonalGate
import SuperPolyChar2.Part63WitnessVariance

/-! The low-diagonal witness is inserted on the full sample before the
short h-divisor sum. In particular τ(h) multiplies only an exponential
error, never the sublinear-axis variance. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part32a Part39a Part36b1b
open SuperPolyChar2.Part63
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

private theorem compactLow_axisWitness_abs_le {I X : Type*}
    (A : Finset I) (hA : A.Nonempty) (p B : ℝ) (hp : 0 ≤ p)
    (W : I → X → ℝ) (Z : X) (hW : ∀ π ∈ A, |W π Z| ≤ B) :
    |axisWitness A p W Z| ≤ B/p := by
  rw [axisWitness,abs_div,abs_of_nonneg hp]
  exact div_le_div_of_nonneg_right
    ((abs_expect_le _ _).trans (by
      rw [← expect_const hA B]
      apply expect_le_expect
      exact hW)) hp

private theorem compactLow_insert_abs_le {I X : Type*}
    (A : Finset I) (S : Finset X) (p : ℝ) (W : I → X → ℝ) (f : X → ℝ) (v : ℝ)
    (hf : ∀ X ∈ S, |f X| ≤ 1)
    (hv : (𝔼 Z ∈ S, (axisWitness A p W Z-1)^2) ≤ v) :
    |(𝔼 Z ∈ S, f Z) - (𝔼 Z ∈ S, f Z*axisWitness A p W Z)| ≤ √v := by
  have hv0 : (0:ℝ) ≤ (𝔼 Z ∈ S, (axisWitness A p W Z-1)^2) :=
    expect_nonneg fun Z _ => sq_nonneg _
  have hf1 : (𝔼 Z ∈ S, (f Z)^2) ≤ 1 := by
    by_cases hS : S.Nonempty
    · rw [← expect_const hS (1:ℝ)]
      apply expect_le_expect
      intro Z hz
      rw [← sq_abs,← one_pow 2]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf Z hz) _
    · simp [not_nonempty_iff_eq_empty.mp hS]
  have h0 := (axisWitness_insert_sq_le A S p W f).trans
    ((mul_le_mul_of_nonneg_right hf1 hv0).trans ((one_mul _).le.trans hv))
  have h := Real.sqrt_le_sqrt h0
  rw [Real.sqrt_sq_eq_abs] at h
  rwa [abs_sub_comm]

set_option maxHeartbeats 1800000 in
/-- The genuine low-diagonal average over all monic Z, before any sum
over outer degrees. No short gate, witness, or thick-row hypothesis
is left on the left-hand side. The errors are split in the order
required for moving h: variance first, then long tags, then the
three good/collision/thick short-tag masses. -/
theorem goldbachLow_actual_average : GoldbachLowActualAverageStatement K := by
  unfold GoldbachLowActualAverageStatement
  obtain ⟨Cq,hCq,hgate⟩ := compactLow_weighted_gate_floor (K := K)
  refine ⟨Cq,hCq,?_⟩
  intro n a r k m u h hn hh hdeg ha hk₀ hr hra hm hk s Q e ρ hs hQm hQsq he₀ he₁ hh₀ hh₁
    hlift hρ hGap hRoom hOther hρFit hsu hku hHu hFit Axes hAxes hAxis hC D M C B B₁ H L
  let A (Z : K[X]) := M*Z+e 0
  let IsU (Z : MonicDegK K a) := IsCoprime h (D*A Z.val)
  let μ (Z : MonicDegK K a) := ∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) Z.val):ℝ)
  let F (Z : MonicDegK K a) := if IsU Z then μ Z else 0
  let G (Z : MonicDegK K a) := compactLowShortGate h H (A Z.val)*μ Z
  let W := compactLowMaskedValue (a := a) (ρ 0) (ρ 1) D M (s 0) (Q 0) (e 0) (s 1) (Q 1) (e 1)
  let Y := axisWitness Axes C W
  let Rv := 2*(B+C)^2/((Axes.card:ℝ)*C^2)+4*B^2/(C^2*(qK K:ℝ)^r)
  let Rg := Cq*(B/C)*(qK K:ℝ)^(-(1/4000:ℝ)*(n:ℝ))
  let Rt := ((monicDivisorsK h).card:ℝ) *
        (B*(compactLowCubicRate K (ρ 0) H +
          (((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 0).natDegree) +
           ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 1).natDegree))) +
          B₁ * ((L/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0)))
  change |𝔼 Z, F Z| ≤ √Rv+Rg+Rt/C
  have hHr : 1 ≤ H := by unfold H; omega
  have hρr (i : Fin 2) : r ≤ ρ i := by have h := hGap i; omega
  have hρpos (i : Fin 2) : 0 < ρ i := hr.trans_le (hρr i)
  have hC0 : 0 ≤ C := by unfold C compactLowWitnessDensity; positivity
  have hB0 : 0 ≤ B := by unfold B compactLowWitnessCap; positivity
  have hB₁ : 0 ≤ B₁ := by unfold B₁; positivity
  have hμ (Z : MonicDegK K a) : |μ Z| ≤ 1 := by
    unfold μ
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
      (fun i _ => by exact_mod_cast abs_muK_le_one (compactLowActualRow (s i) (Q i) (e i) Z.val))
  have hW (π : K[X]) (hp : π ∈ Axes) (Z : MonicDegK K a) : |W π Z| ≤ B := by
    unfold W compactLowMaskedValue
    split_ifs
    · rw [abs_zero]
      exact hB0
    · exact goldbachLow_two_conductor_raw_cap (hAxis π hp).1 (hAxis π hp).2.2.2 hk
        (hρpos 0) (hρpos 1) (hs 0) (hQm 0) (hs 1) (hQm 1) he₀ he₁ Z
  have hnd {π : K[X]} (hp : π ∈ Axes) : ¬π ∣ D*M :=
    fun h => (hAxis π hp).2.1.not_isUnit ((hAxis π hp).2.2.1.isUnit_of_dvd (dvd_mul_of_dvd_left h _))
  have hV : (𝔼 Z : MonicDegK K a,(Y Z-1)^2) ≤ Rv :=
    goldbachLow_actual_masked_variance Axes hAxes
      (fun π hp => ⟨(hAxis π hp).1,(hAxis π hp).2.1,hnd hp,(hAxis π hp).2.2.2⟩)
      hr hra hm hk (hρr 0) (hρr 1) (fun hz => (by decide : (0:Fin 2) ≠ 1) (hρ hz))
      hρFit (hs 0) (hQm 0) (hs 1) (hQm 1) rfl rfl he₀ he₁ hC
  have hVar := compactLow_insert_abs_le Axes (univ : Finset (MonicDegK K a)) C W F Rv
    (fun Z _ => by unfold F; split_ifs <;> simp [hμ Z]) hV
  have hG : |(𝔼 Z : MonicDegK K a, F Z*Y Z) - (𝔼 Z : MonicDegK K a, G Z*Y Z)| ≤ Rg := by
    have hw (Z : MonicDegK K a) : |μ Z*Y Z| ≤ B/C := by
      rw [abs_mul]
      exact (mul_le_mul (hμ Z) (compactLow_axisWitness_abs_le Axes hAxes C B hC0 W Z
        (fun π hp => hW π hp Z)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hhg := hgate (b := e 0) hn hh hdeg hh₁.symm hh₀ ha (fun Z => μ Z*Y Z) (B/C)
      (div_nonneg hB0 hC0) hw
    rw [← expect_sub_distrib, compactLow_full_expect, abs_div,
      abs_of_nonneg (show (0:ℝ) ≤ (qK K:ℝ)^a by positivity)]
    have hSum : (∑ Z : MonicDegK K a, (F Z*Y Z-G Z*Y Z)) =
        ∑ Z : MonicDegK K a,
          ((if IsCoprime h (D*(M*Z.val+e 0)) then μ Z*Y Z else 0)-
            compactLowShortGate h H (M*Z.val+e 0)*(μ Z*Y Z)) := by
      apply sum_congr rfl
      intro Z _
      simp only [F,G,IsU,A,ite_mul,zero_mul,mul_assoc]
    rwa [hSum]
  have hRT : |𝔼 Z : MonicDegK K a, G Z*Y Z| ≤ Rt/C := by
    rw [compactLow_expect_axisWitness,abs_div,abs_of_nonneg hC0]
    apply div_le_div_of_nonneg_right _ hC0
    refine (abs_expect_le _ _).trans ?_
    rw [← expect_const hAxes Rt]
    apply expect_le_expect
    intro π hp
    obtain ⟨hmπ,hir,hπ,ht⟩ := hAxis π hp
    have h0 := goldbachLow_marked_short_main_le hmπ hir hr hm hk hk₀ hHr hh
      s Q e ρ hs hQm hQsq he₀ he₁ ht hπ hh₀ hh₁ hlift
      hρ hGap hRoom hOther hsu hku hHu hFit
    have hΔ := compactLow_cross_det_degree (π := π) hlift
    have hdl : (compactLowCrossDet π (s 0) (Q 0) (e 0) (s 1) (Q 1) (e 1)).natDegree ≤ L := by
      unfold L
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
      rw [Nat.mul_comm,←hmπ.natDegree_eq]
      exact hΔ
    refine h0.trans ?_
    dsimp only
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_le_div_right hdl) hB₁) (by positivity))
  let x := 𝔼 Z : MonicDegK K a, F Z
  let y := 𝔼 Z : MonicDegK K a, F Z*Y Z
  let z := 𝔼 Z : MonicDegK K a, G Z*Y Z
  change |x| ≤ _
  calc
    _ = |(x-y)+(y-z)+z| := by ring_nf
    _ ≤ |x-y|+|y-z|+|z| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hVar hG) hRT

end
end SuperPolyChar2.Part64

