import SuperPolyChar2.Part53AdmissibleU3Assembly
import SuperPolyChar2.Part53LimitAssembly

/-! # Actual almost-all strict-u=3 Möbius and Liouville rough ratios -/
namespace SuperPolyChar2.Part53AdmissibleU3Ratio
open Polynomial Finset Filter
open Part53HayesBinary Part53ArithmeticBoxes Part53AdmissibleError
open Part53U3CorrelationNormalization Part53AdmissibleU3Assembly
open Part53TwinNormalizationTransfer
open Part53FixedRoughBinPrime (Population)
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 850000

/-- The actual finite bad fraction: a nonpositive denominator is always
bad, irrespective of the convention used for division by zero. -/
def maskedRatioFailures (N D : (n : ℕ) → Digits n → ℝ) (target ε : ℝ) (n : ℕ) : ℝ :=
  (((admissible n).filter (fun x => D n x≤0 ∨ ε < |N n x/D n x-target|)).card:ℝ) /
    (admissible n).card

private theorem profile_mean_square
    (W : ℕ → (ZMod 2)[X]) (height : ℕ → ℕ) (s : Population)
    (sigma : (n : ℕ) → Digits n → ℝ) (a : ℝ) (e : ℕ → ℝ)
    (v : Tendsto (fun n : ℕ => (∑ x : Digits n,
      (scaledActual s n x-scaledBox W height s n x)^2) /
        (Fintype.card (Digits n):ℝ)) atTop (𝓝 0))
    (e0 : Tendsto e atTop (𝓝 0))
    (u : ∀ᶠ n in atTop, ∀ x ∈ admissible n, |scaledBox W height s n x-a*sigma n x| ≤ e n) :
    Tendsto (fun n : ℕ => (∑ x ∈ admissible n,(scaledActual s n x-a*sigma n x)^2) /
      ((admissible n).card:ℝ)) atTop (𝓝 0) := by
  let U (n : ℕ) : Finset (ZMod 2)[X] := (univ : Finset (Digits n)).map (tailEmbedding n)
  let S (n : ℕ) : Finset (ZMod 2)[X] := (admissible n).map (tailEmbedding n)
  let A (n : ℕ) (h : (ZMod 2)[X]) := scaledActual s n (freeCoeffs n h)
  let B (n : ℕ) (h : (ZMod 2)[X]) := scaledBox W height s n (freeCoeffs n h)
  let C (n : ℕ) (h : (ZMod 2)[X]) := a*sigma n (freeCoeffs n h)
  have hS : ∀ᶠ n in atTop, S n ⊆ U n ∧ (1/4:ℝ)*((U n).card:ℝ) ≤ (S n).card := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    refine ⟨map_subset_map.mpr (subset_univ _),?_⟩
    dsimp only [U,S]
    rw [card_map,card_map,card_univ,admissible_quarter hn]
  have hv : Tendsto (fun n => (∑ h ∈ U n,(A n h-B n h)^2)/((U n).card:ℝ)) atTop (𝓝 0) := by
    refine v.congr ?_
    intro n
    simp only [U,sum_map,card_map,card_univ,A,B]
    change _ = (∑ x : Digits n, (scaledActual s n (freeCoeffs n (tail x))-scaledBox W height s n (freeCoeffs n (tail x)))^2)/(Fintype.card (Digits n):ℝ)
    simp only [freeCoeffs_tail]
  have hu : ∀ᶠ n in atTop, ∀ h∈S n, |B n h-C n h| ≤ e n := by
    filter_upwards [u] with n hn h hh
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hh
    change |scaledBox W height s n (freeCoeffs n (tail x))-a*sigma n (freeCoeffs n (tail x))| ≤ e n
    rw [freeCoeffs_tail]
    exact hn x hx
  have H := mean_square_of_variance_and_uniform U S A B C e
    (by norm_num : (0:ℝ)<1/4) hS hv e0 hu
  refine H.congr ?_
  intro n
  simp only [S,sum_map,card_map,A,C]
  change (∑ x∈admissible n,(scaledActual s n (freeCoeffs n (tail x))-a*sigma n (freeCoeffs n (tail x)))^2)/((admissible n).card:ℝ) = _
  simp only [freeCoeffs_tail]

/-- The exact negative Dickman–Buchstab constant for strict u=3. -/
def u3Target : ℝ := -(1-Real.log 2)/(1+Real.log 2)

private theorem u3Target_mul_R : u3Target*(1+Real.log 2) = -(1-Real.log 2) := by
  unfold u3Target
  have hp : 0<(1+Real.log 2 : ℝ) := by linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
  field_simp

private theorem ratio_of_profile_errors
    (N D N0 D0 : (n : ℕ) → Digits n → ℝ) (target c ε : ℝ) (cp : 0<c) (ep : 0<ε)
    (floor : ∀ᶠ n in atTop, ∀ x∈admissible n,c≤D0 n x)
    (model : ∀ n x, N0 n x=target*D0 n x)
    (eD : Tendsto (fun n : ℕ => (∑ x∈admissible n,(D n x-D0 n x)^2) /
      ((admissible n).card:ℝ)) atTop (𝓝 0))
    (eN : Tendsto (fun n : ℕ => (∑ x∈admissible n,(N n x-N0 n x)^2) /
      ((admissible n).card:ℝ)) atTop (𝓝 0)) :
    Tendsto (maskedRatioFailures N D target ε) atTop (𝓝 0) := by
  let AD (n : ℕ) := (∑ x∈admissible n,(D n x-D0 n x)^2)/((admissible n).card:ℝ)
  let AN (n : ℕ) := (∑ x∈admissible n,(N n x-N0 n x)^2)/((admissible n).card:ℝ)
  let E (n : ℕ) := (∑ x∈admissible n,(N n x-target*D n x)^2)/((admissible n).card:ℝ)
  have EL : Tendsto E atTop (𝓝 0) := by
    have H := (eN.add (eD.const_mul (target^2))).const_mul 2
    simp only [mul_zero,add_zero] at H
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ H
    apply Eventually.of_forall
    intro n
    have b : (∑ x∈admissible n,(N n x-target*D n x)^2) ≤
        2*((∑ x∈admissible n,(N n x-N0 n x)^2)+
          target^2*(∑ x∈admissible n,(D n x-D0 n x)^2)) := by
      rw [mul_sum,←sum_add_distrib,mul_sum]
      apply sum_le_sum
      intro x _
      rw [model n x]
      nlinarith only [sq_nonneg ((N n x-target*D0 n x)+target*(D n x-D0 n x))]
    change E n ≤ 2*(AN n+target^2*AD n)
    unfold E AN AD
    simpa only [add_div,mul_div_assoc] using
      div_le_div_of_nonneg_right b (by positivity : 0≤((admissible n).card:ℝ))
  have H := (eD.const_mul (4/c^2)).add (EL.const_mul (4/(ε*c)^2))
  simp only [mul_zero,add_zero] at H
  refine squeeze_zero' (Eventually.of_forall fun _ => by unfold maskedRatioFailures; positivity) ?_ H
  filter_upwards [floor] with n hn
  have B := Part53RatioConcentration.bad_count (admissible n) (N n) (D n) (D0 n) target c ε cp ep hn
  have b := div_le_div_of_nonneg_right B (by positivity : 0≤((admissible n).card:ℝ))
  change maskedRatioFailures N D target ε n ≤ (4/c^2)*AD n+(4/(ε*c)^2)*E n
  apply b.trans_eq
  unfold AD E
  rw [sum_add_distrib]
  have hD : (∑ x∈admissible n,4*(D n x-D0 n x)^2/c^2) =
      (4/c^2)*(∑ x∈admissible n,(D n x-D0 n x)^2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  have hN : (∑ x∈admissible n,4*(N n x-target*D n x)^2/(ε*c)^2) =
      (4/(ε*c)^2)*(∑ x∈admissible n,(N n x-target*D n x)^2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  rw [hD,hN,add_div,mul_div_assoc,mul_div_assoc]

/-- One signed population at a time. Both the actual μ and λ profiles
can use this *same* theorem and the same unsigned rough denominator. -/
theorem actual_ratio_of_box_estimates
    (W : ℕ → (ZMod 2)[X]) (height : ℕ → ℕ) (s : Population)
    (sigma : (n : ℕ) → Digits n → ℝ) (eR eM : ℕ → ℝ)
    {c ε : ℝ} (cp : 0<c) (ep : 0<ε)
    (lower : ∀ᶠ n in atTop, ∀ x∈admissible n, c ≤ sigma n x)
    (vR : Tendsto (fun n : ℕ => (∑ x : Digits n,
      (scaledActual .rough n x-scaledBox W height .rough n x)^2) /
        (Fintype.card (Digits n):ℝ)) atTop (𝓝 0))
    (vM : Tendsto (fun n : ℕ => (∑ x : Digits n,
      (scaledActual s n x-scaledBox W height s n x)^2) /
        (Fintype.card (Digits n):ℝ)) atTop (𝓝 0))
    (eR0 : Tendsto eR atTop (𝓝 0)) (eM0 : Tendsto eM atTop (𝓝 0))
    (uR : ∀ᶠ n in atTop, ∀ x∈admissible n,
      |scaledBox W height .rough n x-(1+Real.log 2)*sigma n x|≤eR n)
    (uM : ∀ᶠ n in atTop, ∀ x∈admissible n,
      |scaledBox W height s n x-(-(1-Real.log 2))*sigma n x|≤eM n) :
    Tendsto (maskedRatioFailures (fun n x => shiftedProfile s n (tail x))
      (fun n x => ((Part53ActualU3Twins.roughShift n (tail x)).card:ℝ)) u3Target ε) atTop (𝓝 0) := by
  have hD := profile_mean_square W height .rough sigma (1+Real.log 2) eR vR eR0 uR
  have hN := profile_mean_square W height s sigma (-(1-Real.log 2)) eM vM eM0 uM
  have a1 : (1:ℝ)≤1+Real.log 2 := by linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
  have fl : ∀ᶠ n in atTop, ∀ x∈admissible n,c≤(1+Real.log 2)*sigma n x := by
    filter_upwards [lower] with n hn x hx
    exact (hn x hx).trans (le_mul_of_one_le_left (cp.le.trans (hn x hx)) a1)
  have mdl (n : ℕ) (x : Digits n) :
      (-(1-Real.log 2))*sigma n x = u3Target*((1+Real.log 2)*sigma n x) := by
    rw [←mul_assoc,u3Target_mul_R]
  have H := ratio_of_profile_errors (scaledActual s) (scaledActual .rough)
    (fun n x => (-(1-Real.log 2))*sigma n x) (fun n x => (1+Real.log 2)*sigma n x)
    u3Target c ε cp ep fl mdl hD hN
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have ps : 0<powerScale n := by unfold powerScale; positivity
  unfold maskedRatioFailures
  have E : ((admissible n).filter (fun x =>
      scaledActual .rough n x≤0 ∨ ε < |scaledActual s n x/scaledActual .rough n x-u3Target|)) =
      ((admissible n).filter (fun x => ((Part53ActualU3Twins.roughShift n (tail x)).card:ℝ)≤0 ∨
        ε < |shiftedProfile s n (tail x)/(Part53ActualU3Twins.roughShift n (tail x)).card-u3Target|)) := by
    ext x
    simp only [mem_filter,scaledActual_eq,shiftedProfile_rough,div_le_iff₀ ps,zero_mul,
      div_div_div_cancel_right₀ ps.ne']
  rw [E]

end
end SuperPolyChar2.Part53AdmissibleU3Ratio
#print axioms SuperPolyChar2.Part53AdmissibleU3Ratio.actual_ratio_of_box_estimates
