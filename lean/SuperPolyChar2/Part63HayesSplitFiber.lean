import SuperPolyChar2.Part63HayesFromMoments

/-!
# The precise split-fiber criterion for the Hayes square-root bound

The core missing construction is a per-class split-tower count. This
criterion does not ask for surjectivity of either norm, absolute values
of moments, or nonprincipality after base change.
-/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1
open Part53RaySeries Part53RayPolynomial Part53RayEuler
open scoped Classical

structure SplitFiberData (tgt N E D : ℝ) where
  t : ℕ
  tpos : 0 < t
  weight : Fin t → ℝ
  count : Fin t → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  weight_total : (∑ i, weight i) ≤ t
  count_le : ∀ i, count i ≤ (N+E)/t
  count_total : N-D ≤ ∑ i, count i
  trace_eq : tgt = (∑ i, weight i * count i) - (∑ i, count i)

theorem SplitFiberData.trace_le {tgt N E D : ℝ} (S : SplitFiberData tgt N E D)
    (hp : 0 ≤ N+E) : tgt ≤ E+D := by
  rw [S.trace_eq]
  have ht : (0:ℝ) < S.t := by exact_mod_cast S.tpos
  calc
    _ ≤ (S.t:ℝ) * ((N+E)/S.t) - (N-D) :=
      fiber_weighted_upper S.weight S.count ((N+E)/S.t) S.t (N-D)
        S.weight_nonneg S.count_le (div_nonneg hp ht.le) S.weight_total S.count_total
    _ = E+D := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ ht.ne']
      ring

/-- Actual count input still to be proved. In applications count is the
cardinality of a relative norm fiber among affine-line points away from
the zeros of M, and the count bound comes from split tower point counting. -/
def HayesSplitFiberInput (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ {M : K[X]}, M.Monic → ∀ {k : ℕ} (χ : Ray M k →* ℂ),
    (∃ g, χ g ≠ 1) → ∃ s : ℕ, 0 < s ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → 0 < n → Nonempty (SplitFiberData
        (-((rayWeight M k χ).trace (s*n)).re) ((qK K : ℝ)^(s*n))
        (C*(Real.sqrt (qK K))^(s*n)) M.natDegree)

theorem HayesSplitFiberInput.toOneSidedMoments {K : Type*} [Field K] [Fintype K]
    (H : HayesSplitFiberInput K) : HayesOneSidedMoments K := by
  constructor
  intro M hm k χ hχ
  obtain ⟨s,hs,C,hC,N,hdata⟩ := H hm χ hχ
  refine ⟨s,hs,C+(M.natDegree:ℝ),by positivity,N, ?_⟩
  intro n hN hn
  obtain ⟨data⟩ := hdata n hN hn
  have hq : (1:ℝ) ≤ (qK K : ℝ) := by exact_mod_cast Fintype.card_pos (α:=K)
  have hpow : 1 ≤ (Real.sqrt (qK K))^(s*n) :=
    one_le_pow₀ (Real.one_le_sqrt.mpr hq)
  calc
    _ ≤ C*(Real.sqrt (qK K))^(s*n) + M.natDegree :=
      data.trace_le (by positivity)
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (le_refl _) (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow
          (Nat.cast_nonneg M.natDegree))

theorem HayesSplitFiberInput.toSqrtRoots {K : Type*} [Field K] [Fintype K]
    (H : HayesSplitFiberInput K) : HayesSqrtRoots K :=
  H.toOneSidedMoments.toSqrtRoots

end SuperPolyChar2.Part63
