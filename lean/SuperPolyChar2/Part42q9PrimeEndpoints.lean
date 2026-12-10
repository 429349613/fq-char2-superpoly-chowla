import SuperPolyChar2.Part39rShiftedSemiprime
import SuperPolyChar2.Part39xMovingLiouvilleSemiprime
import SuperPolyChar2.Part42q8RetainedWide
import SuperPolyChar2.Part42o3ArithmeticSemiprimes

/-! # Prime-pair normalization in the two admissible quarter-band height regimes -/
namespace SuperPolyChar2.Part42q
open Polynomial Filter Char2Chowla.Part27a1 Part40d Part42o
open scoped Classical Topology
private abbrev F₂ := ZMod 2

/-- A supplied binary complex-weight estimate at degree n bounds either low
shifts or a moving monic target after insertion of the two prime masks. -/
theorem binary_prime_bound {f : F₂[X]→ℤ} {h : F₂[X]} {A B n : ℕ} {c : ℝ}
    (hc : 0<c) (hn : A+B≤n)
    (H : ∀ α β : F₂[X]→ℂ, (∀ a, ‖α a‖≤1) → (∀ b, ‖β b‖≤1) →
      ‖weightedShift f h A B α β‖≤(2:ℝ)^(-(B:ℝ)/2)+(2:ℝ)^(-c*n)) :
    qWeightBound f h A B 1 c := by
  intro α β hα hβ
  have h₀ := real_bound_of_complex f h A B H α β hα hβ
  rw [show qK F₂=2 by decide,Nat.cast_ofNat,one_mul]
  apply h₀.trans (add_le_add_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) _)
  have hh : (A:ℝ)+B≤n := by exact_mod_cast hn
  exact mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr hc.le)

/-- On a fixed positive subinterval in the interior band the short diagonal
and the two reciprocal prime densities are absorbed into a true exponential. -/
theorem binary_prime_proportional {f : F₂[X]→ℤ} {h : F₂[X]} {A B n : ℕ} {c θ : ℝ}
    (hc : 0<c) (hθ : 0<θ) (hA : 1≤A) (hB : 1≤B)
    (hn : A+B≤n) (hn' : n≤A+B+1) (hθn : θ*(n:ℝ)≤B)
    (H : ∀ α β : F₂[X]→ℂ, (∀ a, ‖α a‖≤1) → (∀ b, ‖β b‖≤1) →
      ‖weightedShift f h A B α β‖≤(2:ℝ)^(-(B:ℝ)/2)+(2:ℝ)^(-c*n)) :
    let r := min ((Real.log 2/2)*θ) (c*Real.log 2)/2
    |primePairMean f h A B|≤(16/r^2)*Real.exp (-(r/2)*(n:ℝ)) := by
  let r := min ((Real.log 2/2)*θ) (c*Real.log 2)/2
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hr : 0<r := half_pos (lt_min (mul_pos (half_pos hl) hθ) (mul_pos hc hl))
  have hab : (A:ℝ)+B≤n := by exact_mod_cast hn
  have ht := (mul_le_mul_of_nonneg_left hab hθ.le).trans hθn
  have hh := binary_prime_bound hc hn H
  have hraw := primePairMean_linear_band (f:=f) (h:=h) hA hB (C:=1) (by norm_num)
    (half_pos hl) (mul_pos hc hl) hθ ht (by
      intro α β hα hβ
      have H₀ := hh α β hα hβ
      simp only [show qK F₂=2 by decide,Nat.cast_ofNat,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)] at H₀
      convert! H₀ using 3 <;> ring)
  change _ ≤ (16*1/r^2)*Real.exp (-r*((A:ℝ)+B)) at hraw
  rw [mul_one] at hraw
  have hg : (n:ℝ) ≤ 2*((A:ℝ)+B) := by exact_mod_cast (by omega : n≤2*(A+B))
  change _ ≤ (16/r^2)*Real.exp (-(r/2)*(n:ℝ))
  exact hraw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left hg hr.le])) (by positivity))

/-- Identification with the shifted binary prime-pair sum used earlier. -/
theorem shifted_prime_pair_eq (A B : ℕ) :
    Part39r.shiftedPrimePair A B = primePairMean muK (1:F₂[X]) A B := by
  simp only [Part39r.shiftedPrimePair,primePairMean,mul_comm]

theorem moving_prime_pair_eq {K : Type*} [Field K] [Fintype K] (h : K[X]) (A B : ℕ) :
    Part39v.movingPrimePair h A B = primePairMean muK h A B := by
  simp only [Part39v.movingPrimePair,primePairMean,mul_comm,add_comm]

theorem moving_liouville_prime_pair_eq {K : Type*} [Field K] [Fintype K] (h : K[X]) (A B : ℕ) :
    Part39x.movingLiouvillePrimePair h A B = primePairMean lambdaK h A B := by
  simp only [Part39x.movingLiouvillePrimePair,primePairMean,mul_comm,add_comm]

def QuarterEstimate (f : F₂[X]→ℤ) (ε : ℝ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B → (B:ℝ)≤(1/4-ε)*n →
    ∀ h : F₂[X], binaryHeight n A B h → ∀ α β : F₂[X]→ℂ, (∀ x, ‖α x‖≤1) → (∀ x, ‖β x‖≤1) →
      ‖weightedShift f h A B α β‖≤(2:ℝ)^(-(B:ℝ)/2)+(2:ℝ)^(-c*n)

theorem quarter_estimate_of_retained {f : F₂[X]→ℤ} (hf : ∀ z, |f z|≤1)
    {ε : ℝ} (hε : 0<ε)
    (narrow : ∀ S : ℕ, 40000≤S → NormBranch f binaryHeight S (fun n B => 20*B≤n))
    (wide : ∀ S : ℕ, 40000≤S → RetainedWide f S) : QuarterEstimate f ε := by
  obtain ⟨c,hc,H⟩ := glue_bandwidth hε narrow (fun S hS =>
    normBranch_of_squared (wide_branch_of_signed hf S hS
      (signedWide_of_retained hf S hS (wide S hS))))
  refine ⟨c,hc,?_⟩
  filter_upwards [H] with n hn A B hB hband h hh α β hα hβ
  have hs : A+B≤n ∧ n≤A+B+1 := by
    rcases hh with ⟨_,_,he⟩ | ⟨_,_,he⟩ <;> omega
  simpa only [show qK F₂=2 by decide,Nat.cast_ofNat] using hn A B hB hs.1 hs.2 hband h hh α β hα hβ

theorem proportional_prime_pairs_of_quarter {f : F₂[X]→ℤ} {ε θ : ℝ} (hθ : 0<θ) (Hf : QuarterEstimate f ε) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B →
    θ*(n:ℝ)≤B → (B:ℝ)≤(1/4-ε)*n → ∀ h : F₂[X], binaryHeight n A B h →
      |primePairMean f h A B|≤C*Real.exp (-c*(n:ℝ)) := by
  obtain ⟨c,hc,H⟩ := Hf
  let r := min ((Real.log 2/2)*θ) (c*Real.log 2)/2
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hr : 0<r := half_pos (lt_min (mul_pos (half_pos hl) hθ) (mul_pos hc hl))
  refine ⟨r/2,16/r^2,half_pos hr,by positivity,?_⟩
  filter_upwards [H] with n hn A B hA hB hθn hband h hh
  have hs : A+B≤n ∧ n≤A+B+1 := by
    rcases hh with ⟨_,_,he⟩ | ⟨_,_,he⟩ <;> omega
  exact binary_prime_proportional hc hθ hA hB hs.1 hs.2 hθn (hn A B hB hband h hh)

theorem logarithmic_prime_pairs_of_quarter {f : F₂[X]→ℤ} {ε : ℝ} (Hf : QuarterEstimate f ε) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B →
    5*Real.log ((A:ℝ)+B)≤Real.log 2*B → (B:ℝ)≤(1/4-ε)*n → ∀ h : F₂[X], binaryHeight n A B h →
      |primePairMean f h A B|≤C*((2:ℝ)^(-(3/20)*(B:ℝ))+(2:ℝ)^(-c*((A:ℝ)+B))) := by
  obtain ⟨c,hc,H⟩ := Hf
  let C₁ := 4/((3/20)*Real.log 2)
  let C₂ := 32/(c*Real.log 2)^2
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h₁ : 0<C₁ := by dsimp [C₁];positivity
  have h₂ : 0<C₂ := by dsimp [C₂];positivity
  refine ⟨c/2,max C₁ C₂,half_pos hc,lt_max_of_lt_left h₁,?_⟩
  filter_upwards [H] with n hn A B hA hB hlog hband h hh
  have hs : A+B≤n := by rcases hh with ⟨_,_,he⟩ | ⟨_,_,he⟩ <;> omega
  have hreal := binary_prime_bound hc hs (hn A B hB hband h hh)
  have hp := primePairMean_five_log hA hB zero_le_one hc (by simpa only [show qK F₂=2 by decide,Nat.cast_ofNat] using hlog) hreal
  simp only [show qK F₂=2 by decide,Nat.cast_ofNat,mul_one] at hp
  rw [mul_add]
  exact hp.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity)))

/-- Direct prime-mask restriction at every positive short degree.
Both inverse density factors are charged explicitly. -/
theorem all_prime_degrees_of_quarter {f : F₂[X]→ℤ} {ε : ℝ} (Hf : QuarterEstimate f ε) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B →
    (B:ℝ)≤(1/4-ε)*n → ∀ h : F₂[X], binaryHeight n A B h →
      |primePairMean f h A B|≤4*(A:ℝ)*B*((2:ℝ)^(-(B:ℝ)/2)+(2:ℝ)^(-c*((A:ℝ)+B))) := by
  obtain ⟨c,hc,H⟩ := Hf
  refine ⟨c,hc,?_⟩
  filter_upwards [H] with n hn A B hA hB hband h hh
  have hs : A+B≤n := by rcases hh with ⟨_,_,he⟩ | ⟨_,_,he⟩ <;> omega
  have hreal := binary_prime_bound hc hs (hn A B hB hband h hh)
  simpa only [show qK F₂=2 by decide,Nat.cast_ofNat,one_mul] using primePairMean_all_degrees hA hB hreal

end SuperPolyChar2.Part42q
