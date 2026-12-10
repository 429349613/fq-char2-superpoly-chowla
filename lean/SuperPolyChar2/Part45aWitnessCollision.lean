import SuperPolyChar2.Part32aAxisFrobeniusAndXC
import SuperPolyChar2.Part36aConductorSquaredBarrier

/-! # Reduced denominators in the single-prime witness matrix -/

namespace SuperPolyChar2.Part45a

open Polynomial
open Char2Chowla.Part27a1
open SuperPolyChar2.Part32a

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- A squarefree denominator coprime to the axis and the shift remains coprime
to the odd Frobenius coordinate of their product. -/
theorem coprime_axis_numerator {π h q : K[X]} (hs : Squarefree q)
    (hπ : IsCoprime q π) (hh : IsCoprime q h) :
    IsCoprime q (axisD π (q * h)) := by
  simpa only [axisD, mul_left_comm π q h] using
    Part36a.isCoprime_sqfreeCore_split1_Fq hs (hπ.mul_right hh)

/-- Clearing the two reduced fractions gives zero precisely on the diagonal.
Neither a bound on the degrees nor irreducibility of the axis is needed. -/
theorem witness_collision_iff {π h q₁ q₂ : K[X]}
    (hm₁ : q₁.Monic) (hm₂ : q₂.Monic)
    (hs₁ : Squarefree q₁) (hs₂ : Squarefree q₂)
    (hπ₁ : IsCoprime q₁ π) (hπ₂ : IsCoprime q₂ π)
    (hh₁ : IsCoprime q₁ h) (hh₂ : IsCoprime q₂ h) :
    q₂ * axisD π (q₁ * h) + q₁ * axisD π (q₂ * h) = 0 ↔ q₁ = q₂ := by
  rw [add_eq_zero_iff_eq_polyK]
  constructor
  · intro he
    have h₁₂ : q₁ ∣ q₂ := (coprime_axis_numerator hs₁ hπ₁ hh₁).dvd_of_dvd_mul_right
      ⟨_, he⟩
    have h₂₁ : q₂ ∣ q₁ := (coprime_axis_numerator hs₂ hπ₂ hh₂).dvd_of_dvd_mul_right
      ⟨_, he.symm⟩
    exact eq_of_monic_of_associated hm₁ hm₂ (associated_of_dvd_dvd h₁₂ h₂₁)
  · rintro rfl
    rfl

/-- In the off-diagonal case the degree cutoff allows at most one monic
irreducible divisor of the specified degree, including after multiplication
by a nonzero square-part root. -/
theorem witness_prime_unique {π h q₁ q₂ s P Q : K[X]} {t : ℕ}
    (hm₁ : q₁.Monic) (hm₂ : q₂.Monic)
    (hs₁ : Squarefree q₁) (hs₂ : Squarefree q₂)
    (hπ₁ : IsCoprime q₁ π) (hπ₂ : IsCoprime q₂ π)
    (hh₁ : IsCoprime q₁ h) (hh₂ : IsCoprime q₂ h)
    (hne : q₁ ≠ q₂) (hs : s ≠ 0)
    (hmP : P.Monic) (hmQ : Q.Monic) (hP : Irreducible P)
    (dP : P.natDegree = t) (dQ : Q.natDegree = t) :
    let Δ := s * (q₂ * axisD π (q₁ * h) + q₁ * axisD π (q₂ * h))
    Δ.natDegree < 2 * t → P ∣ Δ → Q ∣ Δ → P = Q := by
  intro Δ hdeg hp hq
  by_contra hPQ
  have hΔ : Δ ≠ 0 := mul_ne_zero hs
    (fun hz => hne ((witness_collision_iff hm₁ hm₂ hs₁ hs₂ hπ₁ hπ₂ hh₁ hh₂).mp hz))
  have hcop : IsCoprime P Q := hP.coprime_iff_not_dvd.mpr (fun hd =>
    hPQ (eq_of_monic_of_dvd_of_natDegree_le hmP hmQ hd (dQ.trans dP.symm).le).symm)
  have hle := natDegree_le_of_dvd (hcop.mul_dvd hp hq) hΔ
  rw [natDegree_mul hmP.ne_zero hmQ.ne_zero, dP, dQ] at hle
  omega

end SuperPolyChar2.Part45a
