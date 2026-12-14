import SuperPolyChar2.Part63HayesSplitFiber

/-! The split-tower count may omit finitely many additional centres, not
only the roots of M. A fixed nonnegative deficit is harmless in the
one-sided moment criterion. This does not assume or prove the point count. -/

namespace SuperPolyChar2.Part63

open Polynomial Finset Char2Chowla.Part27a1
open Part53RaySeries Part53RayPolynomial Part53RayEuler
open scoped Classical

def HayesSplitFiberFixedDeficit (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ {M : K[X]}, M.Monic → ∀ {k : ℕ} (χ : Ray M k →* ℂ),
    (∃ g, χ g ≠ 1) → ∃ s : ℕ, 0 < s ∧ ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → 0 < n → Nonempty (SplitFiberData
        (-((rayWeight M k χ).trace (s*n)).re) ((qK K : ℝ)^(s*n))
        (C*(Real.sqrt (qK K))^(s*n)) D)

theorem HayesSplitFiberInput.toFixedDeficit {K : Type*} [Field K] [Fintype K]
    (H : HayesSplitFiberInput K) : HayesSplitFiberFixedDeficit K := by
  intro M hm k χ hχ
  obtain ⟨s,hs,C,hC,N,hdata⟩ := H hm χ hχ
  exact ⟨s,hs,C,(M.natDegree:ℝ),hC,Nat.cast_nonneg _,N,hdata⟩

theorem HayesSplitFiberFixedDeficit.toOneSidedMoments {K : Type*} [Field K] [Fintype K]
    (H : HayesSplitFiberFixedDeficit K) : HayesOneSidedMoments K := by
  constructor
  intro M hm k χ hχ
  obtain ⟨s,hs,C,D,hC,hD,N,hdata⟩ := H hm χ hχ
  refine ⟨s,hs,C+D,add_nonneg hC hD,N,?_⟩
  intro n hN hn
  obtain ⟨data⟩ := hdata n hN hn
  have hq : (1:ℝ) ≤ (qK K:ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hpow : 1 ≤ (Real.sqrt (qK K))^(s*n) :=
    one_le_pow₀ (Real.one_le_sqrt.mpr hq)
  calc
    _ ≤ C*(Real.sqrt (qK K))^(s*n) + D := data.trace_le (by positivity)
    _ ≤ (C+D)*(Real.sqrt (qK K))^(s*n) := by
      rw [add_mul]
      exact add_le_add (le_refl _) (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hD)

theorem HayesSplitFiberFixedDeficit.toSqrtRoots {K : Type*} [Field K] [Fintype K]
    (H : HayesSplitFiberFixedDeficit K) : HayesSqrtRoots K :=
  H.toOneSidedMoments.toSqrtRoots

end SuperPolyChar2.Part63