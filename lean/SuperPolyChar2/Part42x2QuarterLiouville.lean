import SuperPolyChar2.Part42z6NarrowLiouvilleEndpoint
import SuperPolyChar2.Part42v3ScheduledLiouville
import SuperPolyChar2.Part42q9PrimeEndpoints

/-! # The binary Liouville Type II estimate below one quarter -/
namespace SuperPolyChar2.Part42x
open Filter Polynomial Char2Chowla.Part27a1 Part40d Part42q Part42o
open scoped Classical Topology
private abbrev F := ZMod 2

/-- Both full monic inputs carry arbitrary complex weights of norm at most
one. The short diagonal has coefficient one throughout the binary band. -/
theorem liouville_quarter_band {ε : ℝ} (hε : 0<ε) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B → (B:ℝ)≤(1/4-ε)*n →
    ∀ h : F[X], binaryHeight n A B h → ∀ α β : F[X]→ℂ,
    (∀ a, ‖α a‖≤1) → (∀ b, ‖β b‖≤1) →
      ‖weightedShift lambdaK h A B α β‖≤(2:ℝ)^(-(B:ℝ)/2)+(2:ℝ)^(-c*n) :=
  quarter_estimate_of_retained (fun z => Part34.abs_lamK_le_one z) hε
    Part42z.narrow_liouville Part42v.retained_wide_liouville

/-- Shifted and moving additive targets have the same exponentially small
prime-pair average when the short factor occupies a fixed positive proportion. -/
theorem prime_pair_liouville_quarter_band {ε θ : ℝ} (hε : 0<ε) (hθ : 0<θ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B →
    θ*(n:ℝ)≤B → (B:ℝ)≤(1/4-ε)*n → ∀ h : F[X], binaryHeight n A B h →
      |primePairMean lambdaK h A B|≤C*Real.exp (-c*(n:ℝ)) :=
  proportional_prime_pairs_of_quarter hθ (liouville_quarter_band hε)

theorem prime_pair_liouville_quarter_logarithmic {ε : ℝ} (hε : 0<ε) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B →
    5*Real.log ((A:ℝ)+B)≤Real.log 2*B → (B:ℝ)≤(1/4-ε)*n → ∀ h : F[X], binaryHeight n A B h →
      |primePairMean lambdaK h A B|≤C*((2:ℝ)^(-(3/20)*(B:ℝ))+(2:ℝ)^(-c*((A:ℝ)+B))) :=
  logarithmic_prime_pairs_of_quarter (liouville_quarter_band hε)

/-- Moving binary Goldbach semiprime average with its original normalizer. -/
theorem moving_liouville_prime_pairs {ε θ : ℝ} (hε : 0<ε) (hθ : 0<θ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B → A+B+1=n →
    θ*(n:ℝ)≤B → (B:ℝ)≤(1/4-ε)*n → ∀ N : MonicDegK F n,
      |Part39x.movingLiouvillePrimePair N.1 A B|≤C*Real.exp (-c*(n:ℝ)) := by
  obtain ⟨c,C,hc,hC,H⟩ := prime_pair_liouville_quarter_band hε hθ
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [H] with n Hn A B hA hB hs hθn hband N
  rw [moving_liouville_prime_pair_eq]
  exact Hn A B hA hB hθn hband N.1 (Or.inr ⟨N.2.1,N.2.2,hs⟩)

theorem prime_pair_liouville_all_degrees {ε : ℝ} (hε : 0<ε) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B →
    (B:ℝ)≤(1/4-ε)*n → ∀ h : F[X], binaryHeight n A B h →
      |primePairMean lambdaK h A B|≤4*(A:ℝ)*B*((2:ℝ)^(-(B:ℝ)/2)+(2:ℝ)^(-c*((A:ℝ)+B))) :=
  all_prime_degrees_of_quarter (liouville_quarter_band hε)

end SuperPolyChar2.Part42x
