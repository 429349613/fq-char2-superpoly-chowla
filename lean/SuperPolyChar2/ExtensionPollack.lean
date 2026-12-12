import SuperPolyChar2.ExtensionRatio

/-!
# Exponential normalization of the prime-pair mean square

The sole input here is the specialization of Pollack's Theorem 1.1
to q = 2 and both leading coefficients equal to one. Its sum ranges over
all nonzero shifts of degree less than n. The output retains just the
admissible shifts and uses the full-layer denominator.
-/

namespace SuperPolyChar2.ExtensionPollack

open Finset Filter Part53HayesBinary Part53ArithmeticBoxes
open Part53InfiniteSingular Part53TwinNormalizationTransfer
open scoped Classical Topology

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Signed, unnormalized error in counting prime pairs. -/
def rawError (n : ℕ) (h : Digits n) : ℝ :=
  twins n h - singularSeries (tail h) * (2:ℝ)^n / (n:ℝ)^2

/-- Pollack, The exceptional set in the polynomial Goldbach problem,
Theorem 1.1, specialized to the binary prime-pair case. -/
def PollackInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (∑ h ∈ (univ : Finset (Digits n)).erase 0, (rawError n h)^2) ≤
      C * (2:ℝ)^((5*(n:ℝ)+1)/2) / (n:ℝ)

/-- The admissibility restriction can only lower the sum of squares. -/
theorem normalize_pair_sum {n : ℕ} (hn : 0 < n) :
    (∑ h ∈ nonzeroAdmissible n, (ExtensionRatio.pairError n h)^2)/(2:ℝ)^n ≤
    ((n:ℝ)^4/((2:ℝ)^n)^3) *
      ∑ h ∈ (univ : Finset (Digits n)).erase 0, (rawError n h)^2 := by
  have sub : nonzeroAdmissible n ⊆ (univ : Finset (Digits n)).erase 0 := by
    intro h hh
    exact mem_erase.mpr ⟨(mem_erase.mp hh).1,mem_univ _⟩
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  rw [Finset.sum_div, Finset.mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
  apply le_of_eq
  refine Finset.sum_congr rfl (fun h _ => ?_)
  unfold ExtensionRatio.pairError ExtensionRatio.scaledPairs rawError
  field_simp
  ring

private theorem exponent_identity (n : ℕ) :
    (2:ℝ)^((5*(n:ℝ)+1)/2) =
      (2:ℝ)^(1/2:ℝ) * (((2:ℝ)^n)^3 * ((2:ℝ)^(-(1/2:ℝ)))^n) := by
  rw [show (5*(n:ℝ)+1)/2 = 1/2 + (3*(n:ℝ) + (-(1/2:ℝ))*(n:ℝ)) by ring,
    Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
    Real.rpow_mul_natCast (by norm_num),Real.rpow_mul_natCast (by norm_num)]
  rw [show (2:ℝ)^(3:ℝ) = 2^3 by norm_num, ← pow_mul, mul_comm 3 n, pow_mul]

/-- The loss after normalization is a cubic power of the degree. -/
theorem cubic_loss_bound (h : PollackInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (∑ a ∈ nonzeroAdmissible n, (ExtensionRatio.pairError n a)^2)/(2:ℝ)^n ≤
        C * ((n:ℝ)^3 * ((2:ℝ)^(-(1/2:ℝ)))^n) := by
  obtain ⟨C,hC,hpoll⟩ := h
  refine ⟨C * (2:ℝ)^(1/2:ℝ), by positivity, ?_⟩
  filter_upwards [hpoll, eventually_gt_atTop (0:ℕ)] with n hp hn
  refine (normalize_pair_sum hn).trans ?_
  refine (mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ (n:ℝ)^4/((2:ℝ)^n)^3)).trans ?_
  rw [exponent_identity]
  apply le_of_eq
  field_simp

/-- Any strict exponent below one half absorbs the cubic loss. -/
theorem normalized_pair_bound (h : PollackInput) {η : ℝ} (hη : η < 1/2) :
    ∀ᶠ n : ℕ in atTop,
      (∑ a ∈ nonzeroAdmissible n, (ExtensionRatio.pairError n a)^2)/(2:ℝ)^n ≤
        ((2:ℝ)^(-η))^n := by
  obtain ⟨C,_,hp⟩ := cubic_loss_bound h
  have hlt : (2:ℝ)^(-(1/2:ℝ)) / 2^(-η) < 1 := by
    rw [div_lt_one (by positivity)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 3 (by positivity) hlt).const_mul C
  rw [mul_zero] at ht
  filter_upwards [hp,ht.eventually (ge_mem_nhds (show (0:ℝ)<1 by norm_num))] with n hn hsmall
  refine hn.trans ?_
  change C * ((n:ℝ)^3 * ((2:ℝ)^(-(1/2:ℝ)) / 2^(-η))^n) ≤ 1 at hsmall
  rwa [div_pow,← mul_div_assoc,← mul_div_assoc,div_le_one (by positivity)] at hsmall

end
end SuperPolyChar2.ExtensionPollack
