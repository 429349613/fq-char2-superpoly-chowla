import SuperPolyChar2.Part41k2ExponentialSchedules

/-! # Exponential moving-shift Chowla and Walsh estimates in characteristic two -/

namespace SuperPolyChar2.Part41k

open Polynomial Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2D Char2Chowla.Part30a
open SuperPolyChar2.Part41g3 SuperPolyChar2.Part41i SuperPolyChar2.Part41j
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Every integral schedule in the certified region gives its strict interior
rate for ordinary, unrestricted polynomial Walsh characters. -/
theorem walsh_from_schedule {k : ℕ} (hk : 1 ≤ k) (r T H d m J : ℕ → ℕ)
    {u δ : ℝ} (hu : 0<u) (hδ : δ<u)
    (hs : ∀ᶠ n : ℕ in atTop, Schedule K k n (r n) (T n) (H n) (d n) (m n) (J n) u) :
    ∀ᶠ n : ℕ in atTop, WalshEstimate K k n ((qK K:ℝ)^(-δ*n)) := by
  have hq : 1 < (qK K:ℝ) := by exact_mod_cast two_le_qK (K:=K)
  have HP := absorb_q_polynomial hq hδ (show 0<(4:ℝ)^k*((2+(2:ℝ)^(3*bins k))+15*k+2) by positivity) (2*k+1)
  filter_upwards [hs,HP,eventually_ge_atTop 1] with n G hp hn h hinj hh γ
  exact (finite_schedule_bound G hn hk hu h hinj hh γ).trans hp

/-- At every positive order a single exponent works over all characteristic-two
finite fields, uniformly in all tuples of distinct shifts below degree n and
all additive Walsh characters. The threshold may depend on the field and order. -/
theorem moving_walsh_exponential (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, WalshEstimate K k n ((qK K:ℝ)^(-(interior k/2)*n)) :=
  walsh_from_schedule hk (radius k) (marker k) (unitWidth k) (fun n => (n+radius k n)/2)
    (fun n => n-(n+radius k n)/2) (unitWidth k) (interior_pos k) (by linarith only [interior_pos k])
    (general_schedule k)

theorem moving_chowla_exponential (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ h : Fin k → K[X], Function.Injective h →
      (∀ i, (h i).natDegree < n) →
      |fullSpaceCorrK K h n| ≤ (qK K:ℝ)^(-(interior k/2)*n) := by
  filter_upwards [moving_walsh_exponential (K:=K) k hk] with n hW h hi hd
  simpa only [walsh_zero_eq_corr] using hW h hi hd 0

theorem fixed_chowla_exponential {k : ℕ} (hk : 1 ≤ k) (h : Fin k → K[X])
    (hinj : Function.Injective h) :
    ∀ᶠ n : ℕ in atTop, |fullSpaceCorrK K h n| ≤ (qK K:ℝ)^(-(interior k/2)*n) := by
  filter_upwards [moving_chowla_exponential (K:=K) k hk,
    eventually_ge_atTop ((∑ i, (h i).natDegree)+1)] with n hbound hn
  apply hbound h hinj
  intro i
  have hi := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => (h j).natDegree)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Natural exponential form for the Gowers, Fourier and variance transfers. -/
theorem moving_walsh_exp_form (k : ℕ) (hk : 1 ≤ k) :
    ∃ a : ℝ, 0<a ∧ ∀ᶠ n : ℕ in atTop, WalshEstimate K k n (1*Real.exp (-a*n)) := by
  have hq : 1 < (qK K:ℝ) := by exact_mod_cast two_le_qK (K:=K)
  refine ⟨Real.log (qK K)*(interior k/2),mul_pos (Real.log_pos hq) (half_pos (interior_pos k)),?_⟩
  filter_upwards [moving_walsh_exponential (K:=K) k hk] with n H
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hq)] at H
  simpa only [one_mul,←mul_assoc,mul_neg,neg_mul] using H

end SuperPolyChar2.Part41k
