import SuperPolyChar2.Part42r8NarrowEndpoint
import SuperPolyChar2.Part42v2ScheduledSlopeMoment
import SuperPolyChar2.Part42q9PrimeEndpoints

/-! # The binary Möbius Type II estimate below one quarter -/
namespace SuperPolyChar2.Part42x
open Polynomial Filter Char2Chowla.Part27a1
open Part40d Part42o Part42q
open scoped Classical Topology

private abbrev F := ZMod 2

/-- The true normalized complex-weight estimate over the full pair of monic
spaces. Its threshold is uniform in both degrees, the shift and the weights. -/
theorem mobius_quarter_band {ε : ℝ} (hε : 0<ε) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B → (B:ℝ)≤(1/4-ε)*n →
    ∀ h : F[X], binaryHeight n A B h → ∀ α β : F[X]→ℂ, (∀ x, ‖α x‖≤1) → (∀ x, ‖β x‖≤1) →
      ‖weightedShift muK h A B α β‖≤(2:ℝ)^(-(B:ℝ)/2)+(2:ℝ)^(-c*n) :=
  quarter_estimate_of_retained abs_muK_le_one hε Part42r.narrow_mobius Part42v.retained_wide_mobius

/-- The standard low-height and moving monic targets, in the original binary
bilinear normalization. A single rate works for both choices. -/
theorem shifted_and_moving_mobius {ε : ℝ} (hε : 0<ε) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B → (B:ℝ)≤(1/4-ε)*n →
    ∀ α β : F[X]→ℂ, (∀ x, ‖α x‖≤1) → (∀ x, ‖β x‖≤1) →
      let R := (2:ℝ)^(-(B:ℝ)/2)+(2:ℝ)^(-c*n)
      (A+B=n → ∀ h : F[X], h≠0 → h.natDegree<A+B → ‖Part39t.complexBilinearMu h A B α β‖≤R) ∧
      (A+B+1=n → ∀ N : MonicDegK F n, ‖Part39t.complexBilinearMu N.1 A B α β‖≤R) := by
  obtain ⟨c,hc,H⟩ := mobius_quarter_band hε
  refine ⟨c,hc,?_⟩
  filter_upwards [H] with n Hn A B hB hband α β hα hβ R
  constructor
  · intro he h hh hd
    rw [binary_bilinear_eq]
    exact Hn A B hB hband h (Or.inl ⟨hh,hd,he⟩) α β hα hβ
  · intro he N
    rw [binary_bilinear_eq]
    exact Hn A B hB hband N.1 (Or.inr ⟨N.2.1,N.2.2,he⟩) α β hα hβ

/-- The average over ordered irreducible factors, normalized by the two
prime counts. Each fixed proportional interval inside the quarter band has
an exponential rate uniform over both target-height regimes. -/
theorem prime_pair_mobius_quarter_band {ε θ : ℝ} (hε : 0<ε) (hθ : 0<θ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B →
    θ*(n:ℝ)≤B → (B:ℝ)≤(1/4-ε)*n → ∀ h : F[X], binaryHeight n A B h →
      |primePairMean muK h A B|≤C*Real.exp (-c*(n:ℝ)) :=
  proportional_prime_pairs_of_quarter hθ (mobius_quarter_band hε)

/-- The two terms visible with five base-two logarithms on the short side.
Only the second term is exponential in total degree. -/
theorem prime_pair_mobius_quarter_logarithmic {ε : ℝ} (hε : 0<ε) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B →
    5*Real.log ((A:ℝ)+B)≤Real.log 2*B → (B:ℝ)≤(1/4-ε)*n → ∀ h : F[X], binaryHeight n A B h →
      |primePairMean muK h A B|≤C*((2:ℝ)^(-(3/20)*(B:ℝ))+(2:ℝ)^(-c*((A:ℝ)+B))) :=
  logarithmic_prime_pairs_of_quarter (mobius_quarter_band hε)

/-- The shifted semiprime and moving binary Goldbach semiprime sums in the
original prime-count normalization, with the same uniform rate. -/
theorem shifted_and_moving_prime_pairs {ε θ : ℝ} (hε : 0<ε) (hθ : 0<θ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B →
    θ*(n:ℝ)≤B → (B:ℝ)≤(1/4-ε)*n →
      let R := C*Real.exp (-c*(n:ℝ))
      (A+B=n → |Part39r.shiftedPrimePair A B|≤R) ∧
      (A+B+1=n → ∀ N : MonicDegK F n, |Part39v.movingPrimePair N.1 A B|≤R) := by
  obtain ⟨c,C,hc,hC,H⟩ := prime_pair_mobius_quarter_band hε hθ
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [H] with n Hn A B hA hB hlo hhi R
  constructor
  · intro he
    rw [shifted_prime_pair_eq]
    exact Hn A B hA hB hlo hhi 1 (Or.inl ⟨one_ne_zero,by rw [natDegree_one];omega,he⟩)
  · intro he N
    rw [moving_prime_pair_eq]
    exact Hn A B hA hB hlo hhi N.1 (Or.inr ⟨N.2.1,N.2.2,he⟩)

/-- The proportions of ordered prime pairs with positive and negative shifted
Möbius value differ by an exponentially small amount in a proportional band. -/
theorem mobius_prime_sign_difference {ε θ : ℝ} (hε : 0<ε) (hθ : 0<θ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B →
    θ*(n:ℝ)≤B → (B:ℝ)≤(1/4-ε)*n → ∀ h : F[X], binaryHeight n A B h →
      |((primeSignCount h A B 1:ℝ)-(primeSignCount h A B (-1):ℝ))/((Iq F A:ℝ)*Iq F B)|≤
        C*Real.exp (-c*(n:ℝ)) := by
  obtain ⟨c,C,hc,hC,H⟩ := prime_pair_mobius_quarter_band hε hθ
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [H] with n Hn A B hA hB hθn hband h hh
  rw [← primePairMean_sign_density]
  exact Hn A B hA hB hθn hband h hh

theorem prime_pair_mobius_all_degrees {ε : ℝ} (hε : 0<ε) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B →
    (B:ℝ)≤(1/4-ε)*n → ∀ h : F[X], binaryHeight n A B h →
      |primePairMean muK h A B|≤4*(A:ℝ)*B*((2:ℝ)^(-(B:ℝ)/2)+(2:ℝ)^(-c*((A:ℝ)+B))) :=
  all_prime_degrees_of_quarter (mobius_quarter_band hε)

end SuperPolyChar2.Part42x
