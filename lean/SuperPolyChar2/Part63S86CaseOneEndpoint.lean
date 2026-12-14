import SuperPolyChar2.Part63S86CaseOneFrequency
import SuperPolyChar2.Part63S86CaseOneTail
import SuperPolyChar2.Part63S86CaseTwoGatedBridge
namespace SuperPolyChar2.Part63.S86.CaseOne
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part52BinMoments SuperPolyChar2.Part52JointBinBound
open SuperPolyChar2.Part52BinnedEventPolynomial SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52InputBins SuperPolyChar2.Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]


open SuperPolyChar2.Part63.EulerRelative
open SuperPolyChar2.Part47e
open Filter
open scoped Topology FourierTransform
variable [CharP K 2]

def phaseProduct (n : ℕ) (t : ℝ) (Y : K[X]) :=
  ∏ P ∈ irredSuppK Y, phase n t P

/-- Direct frequency bound on every actual box, including the additive
Euler-character correction coming from primes dividing h. -/
theorem box_spectrum {x : ℝ} (hx : 20000 < x) {n : ℕ} (hy : 1 ≤ (n:ℝ)/x)
    (paid : DiscrepancyPaid K x n) {h U : K[X]} (hadm : MovingPrimePower.Admissible n h)
    (hum : U.Monic) (hc : IsCoprime h U) (hu : 5*U.natDegree ≤ 2*n)
    {r : ℕ} (hr : r ≤ ⌊x⌋₊) {d : Fin r → ℕ} (hd : ∀ i, (n:ℝ)/x ≤ d i)
    (he : (∑ i, d i) = n - U.natDegree) (t : ℝ) :
    (n:ℝ) * boxMass h U (phaseProduct n t) d ≤
      ((principalCost K + 1) * movingSingular h * (ratio U)^2 * volume K d) *
        (1+|t|)^(YExp+1) := by
  let z := freqCut n t
  let m := n/100 + 12*z
  let a := ⌈(n:ℝ)/x⌉₊
  let W := tagBudget K x n
  let u := phase (K:=K) n t
  let E := moduli (h*U) n z u
  let β := upperCoeff (h*U) z u
  let V := movingSingular h * (ratio U)^2 * (1+|t|)^(YExp+1)
  let H := principalCost K * V / n
  let err := ((m:ℝ)+1)*W*(((m:ℝ)+1+h.natDegree)^r+r*(m:ℝ)*Real.exp 3)/(qK K:ℝ)^a
  have hn : 0 < n := by
    by_contra! h'
    simp only [show n=0 by omega, Nat.cast_zero,zero_div] at hy
    linarith
  have n0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha : 0 < a := Nat.ceil_pos.mpr (by linarith)
  have hz : 1000*z ≤ n := by
    have hh := freqCut_degrees (δ:=1) (by norm_num) le_rfl n t t
    unfold z
    omega
  have hm : 1000*m ≤ 22*n := by unfold m; omega
  have hd' (i) : a ≤ d i := Nat.ceil_le.mpr (hd i)
  have hroom : 2*(m+a) ≤ ∑ i,d i := by rw [he]; exact degree_room hx hy hm hu
  have hem (M) (hM : M∈E) : M.Monic ∧ IsCoprime h M ∧ M.natDegree ≤ m := by
    obtain ⟨h1,h2,h3⟩ := modulus_spec hM
    exact ⟨h1,h2.of_isCoprime_of_dvd_left (dvd_mul_right ..),h3⟩
  have hw : 0 ≤ W := by unfold W tagBudget; positivity
  have hu0 (P : K[X]) : 0 ≤ u P := freqWeight_nonneg .. 
  have hb (M) (hM : M∈E) : |β M| ≤ W := coeff_budget hM hu0 (by linarith)
  have hg (P) (hp : P ∈ primeBox h d) :
      phaseProduct n t (U*(∏ i,P i)+h) ≤ expansion E β (U*(∏ i,P i)+h) :=
    shifted_box_sieve hadm.2.1 hum hc (by omega) z hu0
      (fun _ => freqWeight_le_two ..) (phase_low hn t) P hp
  have hs := movingSingular_ge_ninth hadm.2.2
  have hs0 : 0 ≤ movingSingular h := by linarith
  have hv : 1/9 ≤ V := by
    exact hs.trans (le_trans
      (le_mul_of_one_le_right hs0 (one_le_pow₀ (ratio_ge_one hum)))
      (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg t)))))
  have hp := principalCost_nonneg K
  have hpH : 0 ≤ H := by unfold H V; positivity
  have hmain : (∑ M∈E, β M * density U M) ≤ H := by
    apply (le_div_iff₀' n0).mpr
    apply (phase_principal hadm.1 hadm.2.2 hum hn t).trans_eq
    unfold V
    ring
  have herr : (n:ℝ)*err ≤ V := by
    have hdg : h.natDegree ≤ n := by
      have h' := hadm.2.1
      rw [degree_eq_natDegree hadm.1] at h'
      exact (WithBot.coe_lt_coe.mp h').le
    exact (paid m r _ (by omega) hr hdg).trans hv
  have hh := common_power hadm.1 U ha hd' hroom E β hem hw hb hg hpH hmain
  apply (mul_le_mul_of_nonneg_left hh n0.le).trans
  change (n:ℝ)*((H+err)*volume K d) ≤ _
  rw [← mul_assoc, mul_add,show (n:ℝ)*H = principalCost K*V by unfold H;field_simp]
  apply (mul_le_mul_of_nonneg_right (add_le_add le_rfl herr) (volume_nonneg d)).trans_eq
  unfold V
  ring


open MeasureTheory (Integrable integral_nonneg integral_mono_of_nonneg integral_const_mul
  integral_finsetSum ae_of_all)

def boxCost (K : Type*) [Field K] [Fintype K] : ℝ :=
  (principalCost K + 1) * FourierMoment spliceSchwartz (YExp+1)

omit [CharP K 2] in
theorem boxCost_nonneg (K : Type*) [Field K] [Fintype K] :
    0 ≤ boxCost K :=
  mul_nonneg (add_nonneg (principalCost_nonneg K) zero_le_one)
    (integral_nonneg fun _ => by positivity)

/-- The exact opposite-side weight is the fixed smooth splice, with
its factor n restored. The true arithmetic estimates are applied under
the Fourier integral; no all-frequency coefficient sum is assumed. -/
theorem fixed_box {x : ℝ} (hx : 20000 < x) {n : ℕ} (hy : 1 ≤ (n:ℝ)/x)
    (paid : DiscrepancyPaid K x n) {h U : K[X]} (hadm : MovingPrimePower.Admissible n h)
    (hum : U.Monic) (hc : IsCoprime h U) (hu : 5*U.natDegree ≤ 2*n)
    {r : ℕ} (hr : r ≤ ⌊x⌋₊) {d : Fin r → ℕ} (hd : ∀ i, (n:ℝ)/x ≤ d i)
    (he : (∑ i, d i) = n - U.natDegree) :
    boxMass h U (fun Y => |fixedGammaUnnormalized n Y|) d ≤
      boxCost K * movingSingular h * (ratio U)^2 * volume K d := by
  let Y (P : Fin r → K[X]) := U*(∏ i,P i) + h
  let A (P : Fin r → K[X]) (t : ℝ) := (n:ℝ)*S86CaseTwo.spectrum spliceSchwartz n (Y P) t
  let L (t : ℝ) := ‖(𝓕 spliceSchwartz : SchwartzMap ℝ ℂ) t‖
  let B (t : ℝ) := (1+|t|)^(YExp+1) * L t
  let C := (principalCost K + 1)*movingSingular h*(ratio U)^2*volume K d
  have hi : Integrable B := schwartz_weighted_L1 (𝓕 spliceSchwartz) _
  have ha (P) : Integrable (A P) := (spectrum_integrable spliceSchwartz n (Y P)).const_mul _
  have hform (P) (hp : P ∈ primeBox h d) :
      |fixedGammaUnnormalized n (Y P)| ≤ ∫ t : ℝ, A P t := by
    have hm := (shifted_box_spec hadm.2.1 hum hc (by omega) hp).1
    unfold fixedGammaUnnormalized A
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n),fixedGamma_abs,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (schwartz_mobius_majorant hm spliceSchwartz n 0)
      (Nat.cast_nonneg n)
  have hpoint (t) : (∑ P ∈ primeBox h d, A P t) ≤ C * B t := by
    have e : (∑ P ∈ primeBox h d, A P t) =
        (n:ℝ)*boxMass h U (phaseProduct n t) d * L t := by
      rw [boxMass,mul_sum,sum_mul]
      apply sum_congr rfl
      intro P _
      unfold A S86CaseTwo.spectrum phaseProduct L phase Y
      ring
    rw [e]
    exact (mul_le_mul_of_nonneg_right (box_spectrum hx hy paid hadm hum hc hu hr hd he t)
      (norm_nonneg _)).trans_eq (mul_assoc ..)
  apply (sum_le_sum hform).trans
  rw [← integral_finsetSum _ (fun P _ => ha P)]
  apply (integral_mono_of_nonneg (ae_of_all _ (fun t =>
    sum_nonneg fun P _ => mul_nonneg (Nat.cast_nonneg n) (spectrum_nonneg _ _ _ t)))
    (hi.const_mul C) (ae_of_all _ hpoint)).trans_eq
  rw [integral_const_mul]
  change C * FourierMoment spliceSchwartz (YExp+1) = _
  unfold C boxCost
  ring


/-- The genuine BoxEstimate, requiring no auxiliary arithmetic hypotheses. -/
theorem actual_boxes {x : ℝ} (hx : 20000 < x) {n : ℕ} (hy : 1 ≤ (n:ℝ)/x)
    (paid : DiscrepancyPaid K x n) {h : K[X]} (hadm : MovingPrimePower.Admissible n h) :
    BoxEstimate x n h (fun Y => |fixedGammaUnnormalized n Y|) (s86MovingScale n h * boxCost K) := by
  intro U hum hc hu _ r _ hr d hd he
  apply (fixed_box hx hy paid hadm hum hc hu hr hd he).trans_eq
  have hdeg : U.natDegree ≤ n := by omega
  rw [volume_eq,he, ← mul_div_assoc]
  apply congrArg (fun t : ℝ => t / ∏ i,(d i:ℝ))
  unfold s86MovingScale ThreeSmallest.sieve ratio size
  have hp := pow_pos (qK_cast_pos (K:=K)) U.natDegree
  rw [show (qK K:ℝ)^n = (qK K:ℝ)^(n - U.natDegree) * (qK K:ℝ)^U.natDegree from
    by rw [←pow_add,Nat.sub_add_cancel hdeg]]
  field_simp

/-- Case 1 over the actual family, with squareful large factors assigned
to the exceptional family. Uniform in every admissible moving h; the
eventual n threshold may depend on x, but the final constant does not. -/
theorem s86_caseOne_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 20000 < x →
      ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
        (∑ F ∈ family x n h, entry x n h (fun Y => |fixedGammaUnnormalized n Y|) F) ≤
          s86MovingScale n h * (C * smoothCollarRate x) := by
  obtain ⟨C,hC,hb⟩ := family_bound
  refine ⟨boxCost K * C,mul_nonneg (boxCost_nonneg K) hC,?_⟩
  intro x hx
  filter_upwards [paid_eventually (K:=K) hx,eventually_ge_atTop ⌈x⌉₊] with n hp hn
  intro h ha
  have hy : 1 ≤ (n:ℝ)/x := by
    rw [le_div_iff₀ (by linarith : 0 < x),one_mul]
    exact Nat.ceil_le.mp hn
  have hB : 0 ≤ s86MovingScale n h * boxCost K := by
    have hs := (by norm_num : (0:ℝ) ≤ 1/9).trans (movingSingular_ge_ninth ha.2.2)
    exact mul_nonneg (mul_nonneg (by positivity) hs) (boxCost_nonneg K)
  exact (hb x hx n hy h _ _ (fun _ => abs_nonneg _) hB (actual_boxes hx hy hp ha)).trans_eq
    (by ring)

end
end SuperPolyChar2.Part63.S86.CaseOne

#print axioms SuperPolyChar2.Part63.S86.CaseOne.box_spectrum
#print axioms SuperPolyChar2.Part63.S86.CaseOne.boxCost_nonneg
#print axioms SuperPolyChar2.Part63.S86.CaseOne.fixed_box
#print axioms SuperPolyChar2.Part63.S86.CaseOne.actual_boxes
#print axioms SuperPolyChar2.Part63.S86.CaseOne.s86_caseOne_uniform