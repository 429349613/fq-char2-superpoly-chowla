import SuperPolyChar2.Part42o2LogPrimeSampling
import SuperPolyChar2.Part42r4CompositeEndpoint
import SuperPolyChar2.Part42zNarrowLiouville

/-! # Exponential estimates for actual prime-pair averages on proportional intervals -/
namespace SuperPolyChar2.Part42o
open Polynomial Finset Filter Char2Chowla.Part27a1
open Part40d Part40f
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
/-- Real prime masks can be inserted in any bound for complex weights on monic inputs. -/
theorem real_bound_of_complex (f : K[X]→ℤ) (h : K[X]) (A B : ℕ) {R : ℝ}
    (H : ∀ α β : K[X]→ℂ, (∀ a, ‖α a‖≤1) → (∀ b, ‖β b‖≤1) → ‖weightedShift f h A B α β‖ ≤ R)
    (α β : K[X]→ℝ) (hα : ∀ x, |α x|≤1) (hβ : ∀ x, |β x|≤1) :
    |realWeightedShift f h A B α β|≤R := by
  have hu := H (fun x => (α x:ℂ)) (fun y => (β y:ℂ))
    (fun x => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hα x)
    (fun y => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hβ y)
  simpa only [weightedShift_ofReal,Complex.norm_real,Real.norm_eq_abs] using hu

/-- Each positive lower bound on the short-side proportion gives an exponential
rate in total degree. The normalization uses the actual two prime counts. -/
theorem prime_sampling_lower_of_typeII (f : K[X]→ℤ) {v C θ : ℝ}
    (hv : 0<v) (hC : 0≤C) (hθ : 0<θ)
    (H : ∀ᶠ A : ℕ in atTop, ∀ B≤A/30000, ∀ h : K[X], h≠0 → h.natDegree<A+B →
      ∀ α β : K[X]→ℂ, (∀ a, ‖α a‖≤1) → (∀ b, ‖β b‖≤1) →
        ‖weightedShift f h A B α β‖≤1/Real.sqrt ((qK K:ℝ)^B)+C*Real.exp (-v*A)) :
    ∃ u L : ℝ, 0<u ∧ 0<L ∧ ∀ᶠ A : ℕ in atTop, ∀ B≤A/30000, 1≤B →
      θ*((A:ℝ)+B)≤B → ∀ h : K[X], h≠0 → h.natDegree<A+B →
        |primePairMean f h A B|≤L*Real.exp (-u*((A:ℝ)+B)) := by
  let q : ℝ := qK K
  have hq : 1<q := by dsimp [q];exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  have hlog := Real.log_pos hq
  let r := min ((Real.log q/2)*θ) (v/2) / 2
  have hr : 0<r := div_pos (lt_min (mul_pos (half_pos hlog) hθ) (half_pos hv)) (by norm_num)
  refine ⟨r,16*(1+C)/r^2,hr,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with A hA hA1 B hB hB1 hband h h0 hd
  apply primePairMean_linear_band hA1 hB1 (by positivity : 0≤1+C) (half_pos hlog) (half_pos hv) hθ hband
  intro α β hα hβ
  have hAreal := real_bound_of_complex f h A B (hA B hB h h0 hd) α β hα hβ
  apply hAreal.trans
  have hshort : 1/Real.sqrt (q^B) = Real.exp (-(Real.log q/2)*B) := by
    rw [Part41k.inv_sqrt_nat_pow q (zero_lt_one.trans hq),Real.rpow_def_of_pos (zero_lt_one.trans hq)]
    congr 1;ring
  change 1/Real.sqrt (q^B)+C*Real.exp (-v*A) ≤ _
  rw [hshort]
  have hle : (B:ℝ)≤A := by exact_mod_cast (hB.trans (Nat.div_le_self A 30000))
  have he := Real.exp_le_exp.mpr (show -v*(A:ℝ)≤-(v/2)*((A:ℝ)+B) by
    nlinarith only [mul_le_mul_of_nonneg_left hle hv.le])
  have hp := mul_le_mul_of_nonneg_left he hC
  nlinarith only [hp,mul_nonneg hC (Real.exp_pos (-(Real.log q/2)*B)).le,
    Real.exp_pos (-(v/2)*((A:ℝ)+B))]

/-- Uniform shifted Möbius cancellation on prime pairs over every fixed
finite characteristic-two field. The short factor can have any fixed
positive proportion within the displayed range. -/
theorem mobius_prime_pair_lower (θ : ℝ) (hθ : 0<θ) :
    ∃ u L : ℝ, 0<u ∧ 0<L ∧ ∀ᶠ A : ℕ in atTop, ∀ B≤A/30000, 1≤B →
      θ*((A:ℝ)+B)≤B → ∀ h : K[X], h≠0 → h.natDegree<A+B →
        |primePairMean muK h A B|≤L*Real.exp (-u*((A:ℝ)+B)) := by
  obtain ⟨v,hv,H⟩ := Part42r.composite_typeII_lower_exponential (K:=K)
  exact prime_sampling_lower_of_typeII muK hv (Real.sqrt_nonneg _) hθ H

/-- The same prime-pair normalization and height range for Liouville. -/
theorem liouville_prime_pair_lower (θ : ℝ) (hθ : 0<θ) :
    ∃ u L : ℝ, 0<u ∧ 0<L ∧ ∀ᶠ A : ℕ in atTop, ∀ B≤A/30000, 1≤B →
      θ*((A:ℝ)+B)≤B → ∀ h : K[X], h≠0 → h.natDegree<A+B →
        |primePairMean lambdaK h A B|≤L*Real.exp (-u*((A:ℝ)+B)) := by
  obtain ⟨v,C,hv,hC,H⟩ := Part42z.liouville_typeII_lower_exponential (K:=K)
  exact prime_sampling_lower_of_typeII lambdaK hv hC.le hθ H

end SuperPolyChar2.Part42o
