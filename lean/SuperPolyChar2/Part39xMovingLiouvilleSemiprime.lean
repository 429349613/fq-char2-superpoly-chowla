import SuperPolyChar2.Part39vMovingSemiprime
import SuperPolyChar2.Part39wMovingLiouvilleClasses

/-! # Uniform moving-target Liouville cancellation on products of two primes -/

namespace SuperPolyChar2.Part39x

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open SuperPolyChar2.Part37d SuperPolyChar2.Part37h SuperPolyChar2.Part39v
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance part39xMovingLiouvilleSemiprimeInst1 (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n

noncomputable def movingLiouvillePrimePair (N : K[X]) (A B : ℕ) : ℝ :=
  (∑ p ∈ monicIrredFinsetK K A, ∑ q ∈ monicIrredFinsetK K B,
    (lambdaK (N+p*q) : ℝ)) / ((Iq K A : ℝ)*Iq K B)

/-- Only prime slopes coprime to the target are needed in the off-diagonal input. -/
theorem movingLiouvillePrimePair_from_pairs (keep : ℕ → ℕ → Prop)
    (hpairs : ∃ c : ℝ, 0 < c ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → keep A B →
      ∀ N : MonicDegK K (A+B+1), ∀ p ∈ monicIrredFinsetK K B, ∀ q ∈ monicIrredFinsetK K B,
      ¬ p ∣ N.1 → ¬ q ∣ N.1 → p ≠ q →
      |(∑ a : MonicDegK K A, (lambdaK (a.1*p+N.1):ℝ)*(lambdaK (a.1*q+N.1):ℝ))/(qK K:ℝ)^A|
        ≤ Real.exp (-c*Real.sqrt A)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → keep A B →
      ∀ N : MonicDegK K (A+B+1), |movingLiouvillePrimePair N.1 A B| ≤
        Real.sqrt (2*(A : ℝ)*(2*(B : ℝ)/(qK K : ℝ)^B + Real.exp (-c*Real.sqrt A))) +
        2*((A+B+1 : ℕ) : ℝ)/(qK K : ℝ)^B := by
  obtain ⟨c,hc,hp⟩ := hpairs
  refine ⟨c,hc,?_⟩
  filter_upwards [hp,eventually_ge_atTop 1] with A hpair hA
  intro B hB hlin N
  have hle : ∀ f : K[X], |(lambdaK f : ℝ)| ≤ 1 := by
    intro f
    unfold lambdaK
    split_ifs <;> simp [abs_pow]
  unfold movingLiouvillePrimePair
  have hcs := cs_semiprime_moving_le hA hB N.1 N.2.1.ne_zero
    (fun F Q => (lambdaK (N.1+F*Q):ℝ)) (fun F Q => hle _) (Real.exp_pos (-c*Real.sqrt A)).le
    (fun p hp q hq hpn hqn hpq => by
      simpa only [add_comm N.1] using hpair B hB hlin N p hp q hq hpn hqn hpq)
  simpa only [N.2.2] using hcs

/-- Uniform finite upper bound for the Liouville prime pair over any fixed
characteristic-two finite field. -/
theorem movingLiouvillePrimePair_offdiag :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B →
      B ≤ A/(40000*(effectiveRows K 2+1)) → ∀ N : MonicDegK K (A+B+1),
      |movingLiouvillePrimePair N.1 A B| ≤
        Real.sqrt (2*(A : ℝ)*(2*(B : ℝ)/(qK K : ℝ)^B + Real.exp (-c*Real.sqrt A))) +
        2*((A+B+1 : ℕ) : ℝ)/(qK K : ℝ)^B :=
  movingLiouvillePrimePair_from_pairs _ Part39w.moving_lambda_prime_pair_offdiag

/-- The low end includes logarithmic degrees. -/
theorem movingLiouvillePrimePair_log_to_linear :
    ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → B ≤ A/(40000*(effectiveRows K 2+1)) →
      A^3 ≤ (qK K)^B → ∀ N : MonicDegK K (A+B+1),
      |movingLiouvillePrimePair N.1 A B| ≤ Real.sqrt (6/(A:ℝ))+6/(A:ℝ)^2 :=
  log_to_linear_of_offdiag (fun A B N => movingLiouvillePrimePair N.1 A B)
    (fun A B => B ≤ A/(40000*(effectiveRows K 2+1)))
    (fun _ _ h => h.trans (Nat.div_le_self _ _)) movingLiouvillePrimePair_offdiag

/-- Above square-root width the uniform error decays exponentially in
the square root of the long dimension. -/
theorem movingLiouvillePrimePair_sqrt_to_linear :
    ∃ v : ℝ, 0<v ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, Real.sqrt A ≤ B →
      B ≤ A/(40000*(effectiveRows K 2+1)) → ∀ N : MonicDegK K (A+B+1),
      |movingLiouvillePrimePair N.1 A B| ≤ Real.exp (-v*Real.sqrt A) :=
  sqrt_to_linear_of_offdiag (fun A B N => movingLiouvillePrimePair N.1 A B)
    (fun A B => B ≤ A/(40000*(effectiveRows K 2+1)))
    (fun _ _ h => h.trans (Nat.div_le_self _ _)) movingLiouvillePrimePair_offdiag

end SuperPolyChar2.Part39x
