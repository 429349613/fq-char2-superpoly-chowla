import SuperPolyChar2.ExtensionHayes
import SuperPolyChar2.ExtensionNonunit
import SuperPolyChar2.ExtensionPatternLimit
import SuperPolyChar2.ExtensionTwist

/-!
# Binary rough-layer estimates from classical character and prime estimates

The analytic inputs are explicit propositions. The character estimate and
the rational approximation suffice for the centered estimate. Only passage
to relative errors and ratios also uses the prime-pair mean square.
-/
namespace SuperPolyChar2.ExtensionEstimates
open Polynomial Finset Filter Char2Chowla.Part27a1
open Part53ArithmeticBoxes Part53HayesBinary Part53FixedRoughBinPrime
open Part53GeneralPooledLimit ExtensionPatterns ExtensionPatternLimit
open ExtensionHayes ExtensionNonunit ExtensionPollack ExtensionTransfer ExtensionTwist
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

private theorem budget {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : |b| ≤ 2*n*1) :
    (1+|b|)^2 ≤ (n:ℝ)^6 ∧ ((1+|b|)*n)^2 ≤ (n:ℝ)^6 := by
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hm : 1+|b| ≤ (n:ℝ)^2 := by nlinarith
  have h1 : (1:ℝ) ≤ n := by linarith
  have h : ((1+|b|)*n)^2 ≤ (n:ℝ)^6 := by
    calc
      _ ≤ ((n:ℝ)^2*n)^2 := by gcongr
      _ = _ := by ring
  exact ⟨(pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) h1) 2).trans h,h⟩

/-- Assembly is uniform in the factorization weight and in its centering
constant. In particular the weight may depend on n. -/
theorem assemble {u : ℝ} (hu : 1<u) (hay : HayesInput) (gor : GorodetskyInput) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : B[X] → ℝ) (b : ℝ), GoodWeight n W →
      (∑ x, ExtensionTransfer.residual n W b x) = 0 →
      (∀ x : Digits n, W (monicOf x).val ≠ 0 → Rough (strictCut u n) (monicOf x).val) →
      TransferInputs n W b u ((n:ℝ)^6) := by
  filter_upwards [prime_input hay,twist_input gor,eventually_ge_atTop (3:ℕ)] with n pr tw hn
  intro W b hw hc hs
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨S,e,c,hp⟩ := pr ((n:ℝ)^6) (pow_le_pow_right₀ h1 (by decide : (4:ℕ)≤6))
  have hW : ∀ x : Digits n, |W (monicOf x).val| ≤ 1 := fun x => hw.2 (monicOf x)
  have hn0 : 0<n := by omega
  obtain ⟨b1,b2⟩ := budget hn (ExtensionNonunit.normalization hn0 W hc (by norm_num) hW)
  obtain ⟨T,hT⟩ := tw W b S _ hw b1 hp.1 hp.2.1
  exact ⟨S,e,c,T,_,hp,hT,weight_input hu hn0 W hp.1 hp.2.1 hc (by norm_num) hW hs b2⟩

theorem layer_inputs {u : ℝ} (hu : 1<u) (hay : HayesInput) (gor : GorodetskyInput)
    (g : Population) :
    ∀ᶠ n : ℕ in atTop,
      TransferInputs n (ExtensionRatio.layerWeight g u n) (ExtensionRatio.factor g u n) u ((n:ℝ)^6) := by
  filter_upwards [assemble hu hay gor,eventually_ge_atTop (1:ℕ)] with n h hn
  apply h _ _ (layer_good _ _ _) (ExtensionRatio.mass_centered _ _ hn)
  intro x hx
  by_contra hz
  exact hx (ite_eq_right hz)

theorem pattern_inputs {u : ℝ} (hu : 1<u) (hay : HayesInput) (gor : GorodetskyInput) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ patterns u n,
      TransferInputs n (weight n p) (classFactor n p) u ((n:ℝ)^6) := by
  filter_upwards [assemble hu hay gor,eventually_ge_atTop (1:ℕ)] with n h hn
  intro p hp
  apply h _ _ (pattern_good n p) (ExtensionRatio.centered_of_total hn (weight_sum B n p))
  intro x hx
  have hmem : (monicOf x).val ∈ patternClass B n p := by
    by_contra hz
    exact hx (ite_eq_right hz)
  exact (mem_filter.mp (pattern_rough hu hp hmem)).2

/-- The centered mean square uses only the two character sum inputs. -/
theorem rough_centered_bound {u η : ℝ} (hu : 1<u) (hη : η < 1/2) (hc : η < 2/u)
    (hay : HayesInput) (gor : GorodetskyInput) (g : Population) :
    ∀ᶠ n : ℕ in atTop,
      (∑ h : Digits n, (ExtensionRatio.shiftError g u n h)^2)/(2:ℝ)^n ≤ ((2:ℝ)^(-η))^n :=
  ExtensionRatio.layer_transfer hη hc 6 g (layer_inputs hu hay gor g)

/-- Exponential comparison with the exact finite ratio. -/
theorem rough_ratio_bound {u η : ℝ} (hu : 1<u) (hη : η < 1/2) (hc : η < 2/u)
    (hay : HayesInput) (gor : GorodetskyInput) (poll : PollackInput) (g : Population) :
    ∀ᶠ n : ℕ in atTop, ExtensionRatio.variance g u n ≤ 11664*((2:ℝ)^(-η))^n :=
  ExtensionRatio.ratio_transfer hu hη hc 6 g (layer_inputs hu hay gor)
    (normalized_pair_bound poll hη)

/-- The maximum is taken inside the average, over all admissible degree
patterns and both conventions on squarefreeness. -/
theorem pattern_bound {u η : ℝ} (hu : 1<u) (hη : η < 1/2) (hc : η < 2/u)
    (hay : HayesInput) (gor : GorodetskyInput) (poll : PollackInput) :
    ∀ᶠ n : ℕ in atTop, meanWorst u n ≤ ((2:ℝ)^(-η))^n :=
  simultaneous hu hη hc poll 6 (pattern_inputs hu hay gor)

end
end SuperPolyChar2.ExtensionEstimates
