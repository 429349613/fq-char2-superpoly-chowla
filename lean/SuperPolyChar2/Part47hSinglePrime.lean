import SuperPolyChar2.Part47h1ScheduledSieve
import SuperPolyChar2.Part47gErrorAbsorption
import SuperPolyChar2.Part46i2WeightedApprox

/-! # Fixed-shift Möbius and Liouville means over monic irreducibles

The only external analytic input is the individual progression estimate
`SingleProgressionTypeI`. The sieve sums and prime-shift estimates are
derived in this module and its imports.
-/

namespace SuperPolyChar2.Part47h

open Polynomial Finset Filter Asymptotics Char2Chowla.Part27a1
open Part45ah Part46f Part46h Part46i Part47e Part47f Part47g
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The normalized signed sum averages over every monic irreducible of
degree n, with the shift fixed before taking the limit in n. -/
noncomputable def primeMean (f : K[X] → ℤ) (h : K[X]) (n : ℕ) : ℝ :=
  ((∑ P ∈ monicIrredFinsetK K n, f (P+h) : ℤ) : ℝ) / Iq K n

set_option maxHeartbeats 1800000 in
/-- The raw progression input and the unconditional Type II estimates imply
the entire error budget for the actual signed sieve sum. -/
theorem sieve_from_progressions (input : SingleProgressionTypeI K) {h : K[X]} (hh : h≠0) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
      |(sieveSum f h n (roughCut n) (sieveTop C n) : ℝ)| ≤ errorBudget K n := by
  classical
  obtain ⟨C,hC,H⟩ := scheduled_rough_typeI input hh
  have mu_sep := scheduled_separation (K:=K) field_mobius_gap abs_muK_le_one hh hC.le
  have lam_sep := scheduled_separation (K:=K) field_liouville_gap
    (fun a => Part34.abs_lamK_le_one a) hh hC.le
  refine ⟨C,hC,?_⟩
  filter_upwards [H,mu_sep,lam_sep,cutoff_geometry hC.le,small_cut_bounds] with n hmain hm hl hgeo hcut
  intro f hf
  let s := smallPrimeCut n
  let z := roughCut n
  let y := sieveTop C n
  let k := depth n
  have sep : |(sieveSum f h n z y:ℝ)| ≤ |(baseRough f h n s:ℝ)| +
      |(markedBaseRough f h n s z y:ℝ)| + 45*((qK K:ℝ)^n/(s:ℝ)^2) +
      2*((Iq K n:ℝ)/((n:ℝ)+1)^2) := by
      rcases hf with rfl|rfl
      · exact hm
      · exact hl
  have habs : ∀ a, |f a|≤1 := by
    rcases hf with rfl|rfl
    · exact abs_muK_le_one
    · exact fun a => Part34.abs_lamK_le_one a
  obtain ⟨hz,_,_,_,h4,h2,_⟩ := hgeo
  have hy : y≤n := by dsimp [y];omega
  have hs : 0<s := by have := hcut.1;dsimp [s];omega
  have approx := total_rough_typeI_approx (z₀:=s) (k:=k) f habs h hz hy
  have main := hmain f hf
  change roughTypeIMass K f h n s k z y ≤ _ at main
  change |(baseRough f h n s:ℝ)| + |(markedBaseRough f h n s z y:ℝ)| ≤
    roughTypeIMass K f h n s k z y +
      (1+((Icc z y).card:ℝ)/(z:ℝ))*(qK K:ℝ)^n*((primeMass K s)^k/k.factorial) at approx
  have hw := marked_width_le (z:=z) (y:=y) hz hy h4
  have hpow : 0≤(qK K:ℝ)^n := by positivity
  have hp : 0 ≤ (primeMass K s)^k/(k.factorial:ℝ) := by
    unfold primeMass
    positivity
  have hcost : (1+((Icc z y).card:ℝ)/(z:ℝ))*(qK K:ℝ)^n*
      ((primeMass K s)^k/k.factorial) ≤ (5*Real.exp 2)*((qK K:ℝ)^n*(s:ℝ)^2/2^k) := by
    calc
      _ ≤ (5*(qK K:ℝ)^n)*((primeMass K s)^k/k.factorial) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hpow) hp
      _ ≤ (5*(qK K:ℝ)^n)*(Real.exp 2*(s:ℝ)^2/2^k) :=
        mul_le_mul_of_nonneg_left (small_prime_error_exp K hs k) (by positivity)
      _ = _ := by ring
  change |(sieveSum f h n z y:ℝ)| ≤ 6*(qK K:ℝ)^((n:ℝ)-2*n*rate n) +
    45*((qK K:ℝ)^n/(s:ℝ)^2) + (5*Real.exp 2)*((qK K:ℝ)^n*(s:ℝ)^2/2^k) +
    2*((Iq K n:ℝ)/((n:ℝ)+1)^2)
  linarith only [sep,approx,main,hcost]

/-- A common constant for the two functions on a fixed nonzero shift. -/
theorem prime_mean_rate (input : SingleProgressionTypeI K) {h : K[X]} (hh : h≠0) :
    ∃ M : ℝ, 0<M ∧ ∀ᶠ n : ℕ in atTop, ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
      |primeMean f h n| ≤ M * rate n := by
  obtain ⟨C,hC,H⟩ := sieve_from_progressions input hh
  let M := 6+360+10*Real.exp 2+2+18*(C+5)+1536
  have one (f : K[X]→ℤ) (hf : f=muK ∨ f=lambdaK) (ha : ∀ a, |f a|≤1) :
      ∀ᶠ n : ℕ in atTop, |primeMean f h n| ≤ M*rate n := by
    have hs := prime_from_error_sum f ha h hC.le (H.mono fun _ hN => hN f hf)
    filter_upwards [hs] with n hn
    simpa only [primeMean,abs_div,abs_of_nonneg (Nat.cast_nonneg (Iq K n) : 0≤(Iq K n:ℝ)),M] using hn
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  filter_upwards [one muK (Or.inl rfl) abs_muK_le_one,
    one lambdaK (Or.inr rfl) (fun a => Part34.abs_lamK_le_one a)] with n hm hl
  intro f hf
  rcases hf with rfl|rfl <;> assumption

private theorem rate_and_limit (input : SingleProgressionTypeI K) {h : K[X]} (hh : h≠0)
    (f : K[X]→ℤ) (hf : f=muK ∨ f=lambdaK) :
    (primeMean f h =O[atTop] rate) ∧ Tendsto (primeMean f h) atTop (𝓝 0) := by
  obtain ⟨M,hM,H⟩ := prime_mean_rate input hh
  have O : primeMean f h =O[atTop] rate := IsBigO.of_bound M (H.mono (fun n hn => by
    simp only [Real.norm_eq_abs]
    exact (hn f hf).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hM.le)))
  exact ⟨O,O.trans_tendsto rate_zero⟩

/-- Möbius cancellation on a single fixed shift of monic irreducibles. -/
theorem mobius_fixed_prime_shift (input : SingleProgressionTypeI K) {h : K[X]} (hh : h≠0) :
    (primeMean muK h =O[atTop] rate) ∧ Tendsto (primeMean muK h) atTop (𝓝 0) :=
  rate_and_limit input hh _ (Or.inl rfl)

/-- Liouville cancellation on a single fixed shift of monic irreducibles. -/
theorem liouville_fixed_prime_shift (input : SingleProgressionTypeI K) {h : K[X]} (hh : h≠0) :
    (primeMean lambdaK h =O[atTop] rate) ∧ Tendsto (primeMean lambdaK h) atTop (𝓝 0) :=
  rate_and_limit input hh _ (Or.inr rfl)

end SuperPolyChar2.Part47h
