/-
Copyright Visio-Vanitas.
SPDX-License-Identifier: Apache-2.0
Uses the polynomial port of the finite parity structure from
ZeroZ0ChenWeightedLiouville.lean, goldbach-sieve-parity-toolkit.
The real threshold handoff and arithmetic comparison below are new.
-/
import SuperPolyChar2.Part55ChenDivisorBudgets
import SuperPolyChar2.Part55ConditionalTwin
import SuperPolyChar2.Part52PrimeDiscrepancy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Quantitative fixed-shift Chen gate with the 0.5207 inputs displayed -/
namespace SuperPolyChar2.Part55ChenThreshold
open Filter Finset Polynomial Char2Chowla.Part27a1
open scoped BigOperators Classical Topology
noncomputable section

def z0 : ℝ := 98/1000
def y0 : ℝ := 386/1000
def level : ℝ := 5207/10000
def switchLevel : ℝ := 49999/100000
def switchCut : ℝ := 49/100
def zDegree (n : ℕ) : ℕ := 98*n/1000
def yDegree (n : ℕ) : ℕ := 386*n/1000

def fLower : ℝ := 5610375/10000000
def middleUpper : ℝ := 4949294/10000000
def switchedUpper : ℝ := 660262/10000000
def ordinaryLower : ℝ := fLower-middleUpper
def tolerance : ℝ := 1/100000

/-- Exact rational arithmetic only: this verifies that the reported
directed rational endpoints imply the required real numerical margin.
It does not claim to certify the quadrature-to-integral link in Lean. -/
theorem rational_endpoints :
    fLower ≤ (561037523480768974995915:ℝ)/1000000000000000000000000 ∧
    (494929345600682420288507:ℝ)/1000000000000000000000000 ≤ middleUpper ∧
    (66026175887315821330325:ℝ)/1000000000000000000000000 ≤ switchedUpper := by
  norm_num [fLower,middleUpper,switchedUpper]

theorem rational_surplus :
    2*(1/50000:ℝ) < ordinaryLower-switchedUpper-4*tolerance := by
  norm_num [ordinaryLower,fLower,middleUpper,switchedUpper,tolerance]

/-- The actual two dimension-one functions are normalized by e^EulerGamma.
No license is taken to replace them by arbitrary scalar budget constants. -/
def middleModel (F : ℝ → ℝ) : ℝ :=
  ∫ t in z0..y0, F ((level-t)/z0)/(2*t)

def switchedModel : ℝ :=
  (2*z0/switchLevel) *
    ∫ t in z0..min y0 (1-2*y0), Real.log ((1-t-y0)/y0)/(t*(1-t))

/-- Analytic endpoint obligations matching the three quadratures of
the exact rational script. The integrals are real interval integrals. -/
structure AnalyticEndpoints (f F : ℝ → ℝ) : Prop where
  lowerF : fLower ≤ f (level/z0)
  upperBand : middleModel F ≤ middleUpper
  upperSwitch : switchedModel ≤ switchedUpper

theorem analytic_model_surplus (f F : ℝ → ℝ) (H : AnalyticEndpoints f F) :
    2*(1/50000:ℝ) < (f (level/z0)-middleModel F)-switchedModel-4*tolerance := by
  linarith only [H.lowerF,H.upperBand,H.upperSwitch,rational_surplus,
    show ordinaryLower=fLower-middleUpper by rfl]

variable {K : Type*} [Field K] [Fintype K]

def chenWeight (n : ℕ) (lower : K[X] → ℝ) (upper : K[X] → K[X] → ℝ)
    (G : K[X]) : ℝ :=
  Part55Chen.weighted (lower G) (Part55Chen.polyBand (zDegree n) (yDegree n) G) (upper G)

def ordinary (h : K[X]) (n : ℕ) (W : K[X] → ℝ) : ℝ :=
  ∑ P ∈ monicIrredFinsetK K n, W (P+h)

def signed (h : K[X]) (n : ℕ) (W : K[X] → ℝ) : ℝ :=
  ∑ P ∈ monicIrredFinsetK K n, W (P+h) * Part55Chen.polyLiouvilleR (P+h)

def switchedCount (h : K[X]) (n : ℕ) : ℝ :=
  ∑ P ∈ monicIrredFinsetK K n, if Part55Chen.tripleStar (zDegree n) (yDegree n) (P+h)
    then 1 else 0

def repeatCount (h : K[X]) (n : ℕ) : ℝ :=
  ∑ P ∈ monicIrredFinsetK K n, if Part55Chen.repeatBand (zDegree n) (yDegree n) (P+h)
    then 1 else 0

/-- Exact weighted balance for the actual polynomial prime and shifted
prime finite sets at the fixed Chen cutoffs, not an abstract identity. -/
theorem polynomial_balance (h : K[X]) {n : ℕ}
    (hn : h.natDegree < n) (hy : n < 3*yDegree n)
    (lo : K[X] → ℝ) (up : K[X] → K[X] → ℝ)
    (hlo : ∀ P ∈ monicIrredFinsetK K n,
      lo (P+h) ≤ if Part55Chen.roughFactors (zDegree n) (P+h) then 1 else 0)
    (hup : ∀ P ∈ monicIrredFinsetK K n,
      ∀ p ∈ Part55Chen.polyBand (zDegree n) (yDegree n) (P+h), 0 ≤ up (P+h) p)
    (hR : ∀ P ∈ monicIrredFinsetK K n, Part55Chen.roughFactors (zDegree n) (P+h) →
      ∀ p ∈ Part55Chen.polyBand (zDegree n) (yDegree n) (P+h), 1 ≤ up (P+h) p) :
    ordinary h n (chenWeight n lo up) - signed h n (chenWeight n lo up) ≤
      2*((Part55ConditionalTwin.twinLayer h n).card:ℝ) + switchedCount h n + repeatCount h n := by
  have H := Part55Chen.shifted_prime_sum hy hn (fun P => lo (P+h))
    (fun P p => up (P+h) p) hlo hup hR
  have te : (∑ P ∈ monicIrredFinsetK K n, if Irreducible (P+h) then (1:ℝ) else 0) =
      ((Part55ConditionalTwin.twinLayer h n).card:ℝ) := by
    rw [← sum_filter]
    simp [Part55ConditionalTwin.twinLayer]
  simpa only [te,ordinary,signed,chenWeight,switchedCount,repeatCount] using H

/-- Finite real input budgets imply a quantitative lower bound for the
actual twin count. They do not assert an unsigned or signed sieve theorem. -/
theorem finite_twin_budget_5207 (h : K[X]) (n : ℕ)
    (lo : K[X] → ℝ) (up : K[X] → K[X] → ℝ) {scale : ℝ}
    (sp : 0 < scale)
    (bal : ordinary h n (chenWeight n lo up)-signed h n (chenWeight n lo up) ≤
      2*((Part55ConditionalTwin.twinLayer h n).card:ℝ)+switchedCount h n+repeatCount h n)
    (hOrd : (ordinaryLower-tolerance)*scale ≤ ordinary h n (chenWeight n lo up))
    (hSigned : signed h n (chenWeight n lo up) ≤ tolerance*scale)
    (hSw : switchedCount h n ≤ (switchedUpper+tolerance)*scale)
    (hRep : repeatCount h n ≤ tolerance*scale) :
    scale/50000 ≤ ((Part55ConditionalTwin.twinLayer h n).card:ℝ) := by
  have gap := mul_lt_mul_of_pos_right rational_surplus sp
  linarith only [gap,bal,hOrd,hSigned,hSw,hRep]


/-- Finite polynomial coefficient tables for the two split sieve weights. -/
structure Tables (K : Type*) [Field K] where
  lowerSupport : Finset K[X]
  band : Finset K[X]
  upperSupport : K[X] → Finset K[X]
  lowerCoeff : K[X] → ℝ
  upperCoeff : K[X] → K[X] → ℝ

namespace Tables
open Part55ChenDivisorBudgets

variable (T : Tables K)

def lower (G : K[X]) : ℝ := divisorWeight T.lowerSupport T.lowerCoeff G

def upper (G p : K[X]) : ℝ := divisorWeight (T.upperSupport p) (T.upperCoeff p) (G /ₘ p)

def support : Finset K[X] := collectedSupport T.lowerSupport T.band T.upperSupport

def coeff : K[X] → ℝ :=
  collectedCoeff T.lowerSupport T.band T.upperSupport T.lowerCoeff T.upperCoeff

/-- Pure support bounds do not imply the analytic sieve bracketing
efficiency; the latter is a separate obligation below. -/
structure Good (z y : ℕ) : Prop where
  smallLower : ∀ m ∈ T.lowerSupport, Small z m
  bandSpec : ∀ p, p ∈ T.band ↔
    p.Monic ∧ Irreducible p ∧ z ≤ p.natDegree ∧ p.natDegree < y
  smallUpper : ∀ p ∈ T.band, ∀ d ∈ T.upperSupport p, Small z d
  lowerBound : ∀ m ∈ T.lowerSupport, |T.lowerCoeff m| ≤ 1
  upperBound : ∀ p ∈ T.band, ∀ d ∈ T.upperSupport p, |T.upperCoeff p d| ≤ 1

omit [Fintype K] in
theorem chen_eq_divisorWeight {n : ℕ} (G : K[X]) (hn : G ≠ 0)
    (H : T.Good (zDegree n) (yDegree n)) :
    chenWeight n T.lower T.upper G = divisorWeight T.support T.coeff G := by
  unfold chenWeight lower upper support coeff
  rw [← filter_eq_polyBand T.band G hn _ _ H.bandSpec]
  exact actual_divisor_expansion _ _ _ _ _ _ (fun p hp => ((H.bandSpec p).mp hp).1)

omit [Fintype K] in
theorem coeff_le_one {z y : ℕ} (H : T.Good z y) (m : K[X]) :
    |T.coeff m| ≤ 1 :=
  actual_coeff_le_one _ _ _ _ _ H.smallLower
    (fun p hp => ⟨((H.bandSpec p).mp hp).1,((H.bandSpec p).mp hp).2.1,
      ((H.bandSpec p).mp hp).2.2.1⟩) H.smallUpper H.lowerBound H.upperBound m

/-- The finite ordinary progression discrepancy reaches the actual
Chen weight with no support-size or multiplicity loss. -/
theorem ordinary_progression (h : K[X]) {n : ℕ} (hn : h.natDegree<n)
    (H : T.Good (zDegree n) (yDegree n)) (model : K[X] → ℝ) :
    |ordinary h n (chenWeight n T.lower T.upper) - ∑ m ∈ T.support, T.coeff m*model m| ≤
      ∑ m ∈ T.support, |(∑ P ∈ monicIrredFinsetK K n,
        if m ∣ P+h then (1:ℝ) else 0)-model m| := by
  have E : ordinary h n (chenWeight n T.lower T.upper) =
      ∑ P ∈ monicIrredFinsetK K n, divisorWeight T.support T.coeff (P+h) := by
    apply sum_congr rfl
    intro P hp
    obtain ⟨hm,hd,_⟩ := mem_monicIrredFinsetK.mp hp
    have hlt : h.degree < P.degree := by
      rw [Polynomial.degree_eq_natDegree hm.ne_zero,hd]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hn)
    exact T.chen_eq_divisorWeight (P+h) (hm.add_of_left hlt).ne_zero H
  rw [E]
  simpa only [mul_one] using progression_budget (monicIrredFinsetK K n)
    T.support T.coeff (fun P => P+h) (fun _ => (1:ℝ)) model (fun m _ => T.coeff_le_one H m)

end Tables


/-- Normalized dimension-one upper profile on the arguments used in
the certificate (1 ≤ s ≤ 4.32). The two pieces are exactly the
delay-equation formulas on that interval. -/
def normalizedF (s : ℝ) : ℝ :=
  if s ≤ 3 then 2/s else
    (2 + ∫ t in (3:ℝ)..s, 2*Real.log (t-2)/(t-1))/s

/-- Normalized dimension-one lower profile on the third segment
used at level/z0 (4 ≤ s ≤ 5.314). -/
def normalizedf (s : ℝ) : ℝ :=
  (2*Real.log 3 + ∫ t in (4:ℝ)..s, normalizedF (t-1))/s


/-- The exact profile arguments lie in the segments on which the
documented delay-equation formulas apply. -/
theorem certificate_ranges :
    4 ≤ level/z0 ∧ level/z0 < 5314/1000 ∧
    1 ≤ (level-y0)/z0 ∧ (level-z0)/z0 < 432/100 ∧
    1 ≤ switchLevel/switchCut ∧ switchLevel/switchCut < 2 := by
  norm_num [level,z0,y0,switchLevel,switchCut]

/-- Deliberate boundary of the Lean certificate: these premises are
enclosures for the actual real integrals (not merely rational numbers).
The script-to-integral inequalities still require a separate proof. -/
theorem endpoints_of_real_enclosures
    (hf : (561037523480768974995915:ℝ)/1000000000000000000000000 ≤
      normalizedf (level/z0))
    (hM : middleModel normalizedF ≤
      (494929345600682420288507:ℝ)/1000000000000000000000000)
    (hS : switchedModel ≤ (66026175887315821330325:ℝ)/1000000000000000000000000) :
    AnalyticEndpoints normalizedf normalizedF :=
  ⟨rational_endpoints.1.trans hf,hM.trans rational_endpoints.2.1,
    hS.trans rational_endpoints.2.2⟩

def ordinaryLevelDegree (n : ℕ) : ℕ := 5207*n/10000

/-- Canonical prime progression main term I_q(n)/Phi(m). -/
def primeModel (n : ℕ) (m : K[X]) : ℝ :=
  (Iq K n : ℝ)/(Part47e.residueUnitCount m : ℝ)

theorem prime_discrepancy_eq [CharP K 2] (h m : K[X]) (n : ℕ) :
    Part52PrimeDiscrepancy.discrepancy n m (-h) =
      |(∑ P ∈ monicIrredFinsetK K n, if m ∣ P+h then (1:ℝ) else 0)-primeModel n m| := by
  unfold Part52PrimeDiscrepancy.discrepancy primeModel
  have E : (monicIrredFinsetK K n).filter (fun P => m ∣ P - -h) =
      (monicIrredFinsetK K n).filter (fun P => m ∣ P+h) := by
    ext P
    simp
  rw [E, ← sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  simpa only [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,Real.norm_eq_abs] using
    (Complex.norm_real (((monicIrredFinsetK K n).filter (fun P => m ∣ P+h)).card -
      (Iq K n : ℝ)/(Part47e.residueUnitCount m : ℝ)))

/-- This is the fixed-shift 0.5207 *conditional* theorem with the
actual sieve tables and actual twin, triple, and squareful events.
The ordinary input consists of two separate obligations: consistency
of the dimension-one f/F main term with the polynomials' coefficient
tables, and aggregate prime-residue discrepancy. The switched input
is independent; the Liouville requirement is one-sided and has no
rough mask. The analytic interval enclosures are explicit premises. -/
theorem fixed_shift_twin_at_5207 [CharP K 2] (h : K[X]) (T : ℕ → Tables K)
    (scale : ℕ → ℝ) (quad : AnalyticEndpoints normalizedf normalizedF)
    (sp : ∀ᶠ n in atTop, 0 < scale n)
    (good : ∀ᶠ n in atTop, (T n).Good (zDegree n) (yDegree n))
    (lowerBracket : ∀ᶠ n in atTop, ∀ P ∈ monicIrredFinsetK K n,
      (T n).lower (P+h) ≤ if Part55Chen.roughFactors (zDegree n) (P+h) then 1 else 0)
    (upperBracket : ∀ᶠ n in atTop, ∀ P ∈ monicIrredFinsetK K n,
      ∀ p ∈ Part55Chen.polyBand (zDegree n) (yDegree n) (P+h), 0 ≤ (T n).upper (P+h) p)
    (upperRough : ∀ᶠ n in atTop, ∀ P ∈ monicIrredFinsetK K n,
      Part55Chen.roughFactors (zDegree n) (P+h) →
      ∀ p ∈ Part55Chen.polyBand (zDegree n) (yDegree n) (P+h), 1 ≤ (T n).upper (P+h) p)
    (ordinaryMain : ∀ᶠ n in atTop,
      (normalizedf (level/z0)-middleModel normalizedF-tolerance/2)*scale n ≤
        ∑ m ∈ (T n).support, (T n).coeff m*primeModel n m)
    (ordinaryAP : ∀ᶠ n in atTop,
      (∀ m ∈ (T n).support, m.Monic ∧ Squarefree m ∧ IsCoprime (-h) m ∧
        m.natDegree ≤ ordinaryLevelDegree n) ∧
      (∑ m ∈ (T n).support, Part52PrimeDiscrepancy.discrepancy n m (-h)) ≤
        (tolerance/2)*scale n)
    (switch : ∀ᶠ n in atTop, switchedCount h n ≤ (switchedModel+tolerance)*scale n)
    (sign : ∀ᶠ n in atTop, signed h n (chenWeight n (T n).lower (T n).upper) ≤ tolerance*scale n)
    (repeats : ∀ᶠ n in atTop, repeatCount h n ≤ tolerance*scale n) :
    ∀ᶠ n in atTop, scale n/50000 ≤ ((Part55ConditionalTwin.twinLayer h n).card:ℝ) ∧
      (Part55ConditionalTwin.twinLayer h n).Nonempty := by
  filter_upwards [eventually_gt_atTop h.natDegree, eventually_ge_atTop (100:ℕ), sp, good,
    lowerBracket, upperBracket, upperRough, ordinaryMain, ordinaryAP, switch, sign, repeats]
    with n hn n100 hs hg hl hu hr hM hAP hSw hSign hRep
  have hy : n < 3*yDegree n := by unfold yDegree; omega
  have balance := polynomial_balance h hn hy (T n).lower (T n).upper hl hu hr
  have hAP' := hAP.2
  simp_rw [prime_discrepancy_eq] at hAP'
  have hO := ((T n).ordinary_progression h hn hg (primeModel n)).trans hAP'
  have hk : (ordinaryLower:ℝ) ≤ normalizedf (level/z0)-middleModel normalizedF := by
    dsimp only [ordinaryLower]
    linarith only [quad.lowerF,quad.upperBand]
  have ordB : (ordinaryLower-tolerance)*scale n ≤
      ordinary h n (chenWeight n (T n).lower (T n).upper) := by
    have g := mul_le_mul_of_nonneg_right hk hs.le
    linarith only [g, hM, neg_le_of_abs_le hO]
  have swiB : switchedCount h n ≤ (switchedUpper+tolerance)*scale n :=
    hSw.trans (mul_le_mul_of_nonneg_right (add_le_add_left quad.upperSwitch tolerance) hs.le)
  have Twin := finite_twin_budget_5207 h n (T n).lower (T n).upper hs balance ordB hSign swiB hRep
  refine ⟨Twin,card_pos.mp ?_⟩
  exact_mod_cast (div_pos hs (by norm_num : (0:ℝ)<50000)).trans_le Twin

end
end SuperPolyChar2.Part55ChenThreshold
#print axioms SuperPolyChar2.Part55ChenThreshold.rational_endpoints
#print axioms SuperPolyChar2.Part55ChenThreshold.rational_surplus
#print axioms SuperPolyChar2.Part55ChenThreshold.polynomial_balance
#print axioms SuperPolyChar2.Part55ChenThreshold.finite_twin_budget_5207

#print axioms SuperPolyChar2.Part55ChenThreshold.analytic_model_surplus
#print axioms SuperPolyChar2.Part55ChenThreshold.Tables.ordinary_progression
#print axioms SuperPolyChar2.Part55ChenThreshold.fixed_shift_twin_at_5207


#print axioms SuperPolyChar2.Part55ChenThreshold.prime_discrepancy_eq


#print axioms SuperPolyChar2.Part55ChenThreshold.endpoints_of_real_enclosures


