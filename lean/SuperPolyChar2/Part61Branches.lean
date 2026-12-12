import SuperPolyChar2.Part59Progressions
import SuperPolyChar2.Part61Capacity
import SuperPolyChar2.Part61Hook

/-!
# Switching to an exterior-power progression

The original marked pair is used in each term. The entire second index is
summed first in the short range. The opposite range uses a single exterior
power, and the remaining two indices both exceed the same cutoff.
-/

namespace SuperPolyChar2.Part61

open Polynomial Finset Filter Part46f Part47e Part59 Part60 Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- One reduced von Mangoldt progression with the two extra unit conditions. -/
def ShortProgressions (h : K[X]) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
    ∀ j : ℕ, 1 ≤ j → j ≤ 17*n/25 → ∀ C ∈ monics K j,
      Squarefree C → IsCoprime h C →
        |unitProgression h C n - (qK K : ℝ)^n / (residueUnitCount C : ℝ)| ≤
          A * (qK K : ℝ)^(n-j) * (63 : ℝ)^(n-j) *
            (qK K : ℝ)^(-((n-j : ℕ) : ℝ)/2)

/-- Every original d is used in this range, including d = n. -/
def graphLong (h : K[X]) (n : ℕ) : ℝ :=
  ∑ j ∈ Ioc (17*n/25) n, ∑ d ∈ Icc 1 n, (j:ℝ)*d*markedBlock h n j d

theorem graph_switch [CharP K 2] {h : K[X]} {n : ℕ} (hh : h.natDegree < n) :
    unitCorrelation h n = shortContribution h n (17*n/25) + graphLong h n := by
  rw [unitCorrelation_eq hh (show 17*n/25 ≤ n by omega), longContribution, graphLong]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [← degreeBlock_sum hh j, marked_degree_sum hh (mem_Ioc.mp hj).2]

theorem graph_short {h : K[X]} (hq : 4096 ≤ qK K) (hp : ShortProgressions h) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      |shortContribution h n (17*n/25) / (qK K:ℝ)^n - progressionMain h (17*n/25)| ≤
        A * ((n:ℝ)^2 * ((qK K:ℝ)^(-(1:ℝ)/80000))^n) := by
  have hqr : (4096:ℝ) ≤ qK K := by exact_mod_cast hq
  obtain ⟨A,hA,H⟩ := hp
  refine ⟨2*A, by positivity, ?_⟩
  filter_upwards [H, eventually_ge_atTop 1] with n hn hn1
  refine shortContribution_error_of_pointwise hn1 (by omega) hA (by positivity) ?_
  intro j hj hu C hC hs hc
  have h := hn j hj hu C hC hs hc
  rw [mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (graph_ap_saving hqr (n:=n) (i := n-j) (by omega)) (by positivity))

theorem graph_cross {h : K[X]} (hm : h.Monic) (hs : Squarefree h)
    (hd : h.natDegree = 2) (hq : 4096 ≤ qK K) (hp : HookProgressions h) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      ∀ j d : ℕ, 17*n/25 < j → j ≤ n → 1 ≤ d → d ≤ 17*n/25 →
        |markedBlock h n j d| ≤ A * (qK K:ℝ)^n * ((qK K:ℝ)^(-(1:ℝ)/80000))^n := by
  obtain ⟨A,hA,H⟩ := hook_cross hm hs hd hp
  have hqr : (4096:ℝ) ≤ qK K := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ qK K := by linarith
  refine ⟨2*A, by positivity, ?_⟩
  filter_upwards [H] with n hn
  intro j d hj hu hd1 hdJ
  have hsmall : (qK K : ℝ)^(-(n:ℝ)/4) ≤ ((qK K:ℝ)^(-(1:ℝ)/80000))^n := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    apply Real.rpow_le_rpow_of_exponent_le hq1
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine (hn j d hj hu hd1 hdJ).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (graph_ap_saving hqr (n:=n) (i := n-d) (by omega)) hsmall)
    (show 0 ≤ A * (qK K : ℝ)^n by positivity)).trans_eq ?_
  ring

end
end SuperPolyChar2.Part61
