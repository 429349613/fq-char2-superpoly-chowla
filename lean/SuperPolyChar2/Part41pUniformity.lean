import SuperPolyChar2.Part41k3MovingExponential

/-! # Gowers uniformity, BDH error and a single Liouville Walsh coefficient -/
namespace SuperPolyChar2.Part41p

open Polynomial Filter
open Char2Chowla.Part25b1 Char2Chowla.Part25d1 Char2Chowla.Part27a1
open Char2Chowla.Part30a SuperPolyChar2.Part34 SuperPolyChar2.Part35
open SuperPolyChar2.Part41j SuperPolyChar2.Part41k
open scoped Classical Topology
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private theorem walsh_exp_base (k : ℕ) (hk : 1 ≤ k) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, WalshEstimate K k n (1 * Real.exp (-a*n)) := by
  exact moving_walsh_exp_form k hk

/-- Exponential Walsh decay for Liouville over each fixed characteristic-two field. -/
theorem single_liouville_walsh_exponential :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ χ : K[X] →+ ZMod 2,
      |liouvilleWalshCorrK K n χ| ≤ C*Real.exp (-c*n) := by
  obtain ⟨a,ha,hW⟩ := walsh_exp_base (K:=K) 1 (by decide)
  exact ⟨_,_,lt_min (by positivity) (by positivity),by norm_num,
    liouville_walsh_of_mu (by norm_num : (0:ℝ)≤1) ha hW⟩

/-- All fixed Gowers orders, uniformly in distinct moving shifts. -/
theorem moving_gowers_exponential {s L : ℕ} (hs : 2 ≤ s) (hL : 1 ≤ L) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ h : Fin L → K[X],
      Function.Injective h → (∀ i, (h i).natDegree<n) →
      (gowersNormPow s (prodMuOnVnK K h n))^((1:ℝ)/(2:ℝ)^s) ≤ C*Real.exp (-c*n) := by
  obtain ⟨a,ha,hw⟩ := walsh_exp_base (K:=K) (L*2^(s-2)) (Nat.mul_pos hL (by positivity))
  have hq : 1 < (qK K : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1<2) (show 2 ≤ qK K from Fintype.one_lt_card))
  refine ⟨min (Real.log (qK K)) (2*a)/(2:ℝ)^s,(((L*L*2^(s-2):ℕ):ℝ)+(1:ℝ)^2)^((1:ℝ)/(2:ℝ)^s), div_pos (lt_min (Real.log_pos hq) (by positivity))
    (by positivity), ?_, ?_⟩
  · exact Real.rpow_pos_of_pos (by positivity : 0 < ((L*L*2^(s-2):ℕ):ℝ)+(1:ℝ)^2) _
  · filter_upwards [hw,eventually_ge_atTop (1:ℕ)] with n hn hn1
    intro h hi hd
    exact gowers_of_mu hs hn1 (by norm_num) hn hi hd

/-- Absolute error for the single-Möbius variance, uniform in the modulus degree. -/
theorem single_bdh_exponential :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, 1 ≤ D → D < n →
      |bdhVarianceK K (fun _ : Fin 1 => (0:K[X])) n D -
       (1-1/(qK K:ℝ))*(qK K:ℝ)^((D:ℤ)-n)| ≤ Real.exp (-c*n) := by
  obtain ⟨a,ha,hw⟩ := walsh_exp_base (K:=K) 2 (by decide)
  refine ⟨a,ha,?_⟩
  filter_upwards [hw,eventually_ge_atTop (2:ℕ)] with n hn hn2
  intro D hD hd
  simpa only [one_mul] using bdh_single_of_mu hn2 hD hd (by norm_num : (0:ℝ)≤1) hn

end SuperPolyChar2.Part41p
