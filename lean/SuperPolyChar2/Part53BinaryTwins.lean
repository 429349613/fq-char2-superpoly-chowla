import SuperPolyChar2.Part53U3ScreenSchedule
import SuperPolyChar2.Part53U3FullVariance
import SuperPolyChar2.Part53AdmissibleU3Assembly

/-! # Unconditional, zero-Weil binary u=3 almost-all twin asymptotic -/
namespace SuperPolyChar2.Part53BinaryTwins
open Polynomial Filter Finset
open Part53HayesBinary Part53ArithmeticBoxes Part53TwinNormalizationTransfer Part53U3ScreenSchedule
open Part53AdmissibleU3Assembly Part53U3FullVariance Part53RoughU3Constants
open Part53FixedRoughBinPrime
open scoped Classical Topology
noncomputable section

/-- The actual binary pair count is asymptotic to its moving-box
singular scale in probability on the binary admissible slice. -/
theorem strict_u3_moving_twins :
    ∃ w : ℕ → ℕ, Tendsto w atTop atTop ∧
      InProbOne admissible (fun n x => twins n x/movingScale w w (fun n _ => w n) n x) := by
  obtain ⟨w,wm,wn,wl,ws,we⟩ := exists_screen_schedule
  let W (n : ℕ) := screen (w n)
  let sig (n : ℕ) (x : Digits n) := screenMultiplier (w n) (tail x)
  let E (n : ℕ) : ℝ := screenTotalError (w n) n
  have vari (s : Population) : Tendsto (fun n : ℕ => (∑ x : Digits n,
      (scaledActual s n x-scaledBox W w s n x)^2)/(Fintype.card (Digits n):ℝ))
      atTop (𝓝 0) := by
    apply (actual_binary_offbox_variance w wn wl s).congr
    intro n
    exact (scaled_variance_identity W w s (wn n)).symm
  have lb : ∀ᶠ n in atTop, ∀ x ∈ admissible n, (1:ℝ) / 9 ≤ sig n x := by
    filter_upwards [ws] with n hn x hx
    exact screenMultiplier_lower hn.2.1 (mem_filter.mp hx).2
  have prin (s : Population) : ∀ᶠ n : ℕ in atTop, ∀ x : Digits n,
      |scaledBox W w s n x - sig n x*(psgn s+Real.log 2)| ≤ E n := by
    filter_upwards [ws] with n hn x
    unfold scaledBox
    rw [dite_eq_left (wn n)]
    exact principal_error_le (wn n) hn.1 x s
  have pR : ∀ᶠ n in atTop, ∀ x∈admissible n,
      |scaledBox W w .rough n x-(1+Real.log 2)*sig n x| ≤ E n := by
    apply (prin .rough).mono
    intro n h x hx
    have ht := h x
    have eq : psgn .rough=1 := by norm_num [psgn,primeSign]
    rwa [eq,mul_comm (sig n x)] at ht
  have pM : ∀ᶠ n in atTop, ∀ x∈admissible n,
      |scaledBox W w .moebius n x-(-(1-Real.log 2))*sig n x| ≤ E n := by
    apply (prin .moebius).mono
    intro n h x hx
    have ht := h x
    have eq : psgn .moebius + Real.log 2 = -(1-Real.log 2) := by
      simp [psgn,primeSign]
      ring
    rwa [eq,mul_comm (sig n x)] at ht
  have moving := twins_of_actual_box_estimates W w sig E E (by norm_num : 0<(1:ℝ)/9)
    lb (vari .rough) (vari .moebius) we we pR pM
  let m (n : ℕ) (_ : ↥(Part53MovingSingularBridge.passed n (w n))) := w n
  refine ⟨w,wl,?_⟩
  intro ε ε0
  apply (moving ε ε0).congr'
  filter_upwards [ws] with n hn
  unfold failures movingScale
  have eq (x : Digits n) : sig n x =
      Part53MovingSingularBridge.actualMultiplier (Part53MovingSingularBridge.passed n (w n))
        (m n) (Part53MovingSingularBridge.passed_monic n (w n)) (w n) (tail x) :=
    screenMultiplier_eq_passed n (w n) hn.2.1 (tail x)
  simp_rw [eq,m]

/-- Actual degree-n binary prime pairs normalized by the full finite
singular product through degree n−1 and I₂(n)/n. -/
theorem strict_u3_almost_all_twins :
    InProbOne admissible (fun n x => twins n x/fullPrimeScale n x) := by
  obtain ⟨w,hw,H⟩ := strict_u3_moving_twins
  exact actual_twins_prime_normalized_of_moving w w hw (fun n _ => w n) H

/-- In particular, the proportion of binary admissible shifts without a
prime pair tends to zero. This is not a fixed-shift assertion. -/
theorem almost_all_admissible_positive :
    Tendsto (fun n : ℕ => (((admissible n).filter (fun x => twins n x=0)).card:ℝ) /
      ((admissible n).card:ℝ)) atTop (𝓝 0) := by
  have H := strict_u3_almost_all_twins (1/2) (by norm_num)
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ H
  apply Eventually.of_forall
  intro n
  unfold failures
  apply div_le_div_of_nonneg_right _ (by positivity)
  have sub : (admissible n).filter (fun x => twins n x=0) ⊆
      (admissible n).filter (fun x => (1/2:ℝ)< |twins n x/fullPrimeScale n x-1|) := by
    intro x hx
    obtain ⟨ha,h0⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨ha,?_⟩
    norm_num [h0]
  exact_mod_cast card_le_card sub

end
end SuperPolyChar2.Part53BinaryTwins
#print axioms SuperPolyChar2.Part53BinaryTwins.strict_u3_moving_twins
#print axioms SuperPolyChar2.Part53BinaryTwins.strict_u3_almost_all_twins

#print axioms SuperPolyChar2.Part53BinaryTwins.almost_all_admissible_positive
