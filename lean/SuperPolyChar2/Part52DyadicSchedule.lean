import SuperPolyChar2.Part52Diagonal
import SuperPolyChar2.Part52DyadicSigned

/-! # Sublinear support schedules for any diverging sublinear rough cutoff -/
namespace SuperPolyChar2.Part52DyadicSchedule
open Filter
open scoped Topology

theorem exists_sublinear_schedule (z : ℕ→ℕ)
    (zg : Tendsto z atTop atTop)
    (sub : Tendsto (fun n : ℕ => (z n:ℝ)/(n:ℝ)) atTop (𝓝 0)) :
    ∃ R k : ℕ→ℕ, Monotone k ∧ Tendsto k atTop atTop ∧
      Tendsto (fun n : ℕ => (R n:ℝ)/(n:ℝ)) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0<R n) ∧ (∀ᶠ n in atTop, 6*R n≤n) ∧
      (∀ᶠ n in atTop, 4*(k n+2)*z n≤R n) ∧ (∀ᶠ n in atTop, z n≤n) := by
  let A (k : ℕ) := 6*(k+1)*4*(k+2)
  have H (k : ℕ) : ∀ᶠ n in atTop, A k*z n≤n := by
    have Ap : (0:ℝ)<A k := by dsimp [A]; positivity
    filter_upwards [eventually_ge_atTop (1:ℕ),
      (tendsto_order.mp sub).2 (1/(A k:ℝ)) (by positivity)] with n nn hn
    have Np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have v := (div_lt_div_iff₀ Np Ap).mp hn
    rw [one_mul, mul_comm] at v
    exact_mod_cast v.le
  obtain ⟨k,km,kg,kr⟩ := Part52Diagonal.exists_monotone_slow_cutoff
    (fun k n => A k*z n≤n) H
  let R (n : ℕ) := 4*(k n+2)*z n
  have step : ∀ᶠ n in atTop, 6*(k n+1)*R n≤n := by
    filter_upwards [kr] with n hn
    simpa only [R,A,mul_assoc] using hn
  have room : ∀ᶠ n in atTop, 6*R n≤n := by
    filter_upwards [step] with n hn
    exact (Nat.mul_le_mul_right (R n)
      (show 6≤6*(k n+1) by omega)).trans hn
  refine ⟨R,k,km,kg,?_,?_,room,Eventually.of_forall fun _ => le_rfl,?_⟩
  · have T : Tendsto (fun n : ℕ => ((k n:ℝ)+1)) atTop atTop := by
      apply tendsto_atTop.mpr
      intro r
      have H : Tendsto (fun n : ℕ => (k n:ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R:=ℝ)).comp kg
      filter_upwards [H.eventually_ge_atTop r] with n hn
      linarith only [hn]
    have U := tendsto_inv_atTop_zero.comp T
    apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ U
    filter_upwards [step,eventually_ge_atTop (1:ℕ)] with n hn nn
    have Np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    change (R n:ℝ)/(n:ℝ)≤((k n:ℝ)+1)⁻¹
    rw [←one_div]
    apply (div_le_div_iff₀ Np (by positivity)).mpr
    rw [one_mul]
    have Hn : 6*((k n:ℝ)+1)*(R n:ℝ)≤(n:ℝ) := by exact_mod_cast hn
    have non : 0≤((k n:ℝ)+1)*(R n:ℝ) := by positivity
    nlinarith only [Hn,non]
  · filter_upwards [zg.eventually_ge_atTop 1] with n hn
    exact Nat.mul_pos (by positivity : 0<4*(k n+2)) (by omega)
  · filter_upwards [room] with n hn
    have t : z n≤R n := by
      apply Nat.le_mul_of_pos_left
      positivity
    omega

open Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part52PrimeAverage Part52PrimeSieveError Part52DyadicDenominator Part52DyadicLimit
open Part52DyadicPrimeGap Part52DyadicSigned
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The actual admissible rough population has a positive denominator
for every diverging sublinear degree cutoff, with no signed input. -/
theorem rough_prime_denominator {h : K[X]} (h0 : h≠0)
    (z : ℕ→ℕ) (zg : Tendsto z atTop atTop)
    (sub : Tendsto (fun n : ℕ => (z n:ℝ)/(n:ℝ)) atTop (𝓝 0)) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop, c*(Iq K n:ℝ)/(z n:ℝ) ≤ roughPrimeCount h n (z n) := by
  obtain ⟨R,k,_,kg,_,rp,room,support,zle⟩ := exists_sublinear_schedule z zg sub
  have small : ∀ᶠ n in atTop, gapRate (k n)≤1/2 :=
    ((tendsto_order.mp (gapRate_tendsto.comp kg)).2 (1/2) (by norm_num)).mono
      (fun _ hn => hn.le)
  exact actual_denominator_eventually h0 R z k rp room support
    (zg.eventually_ge_atTop (max 2 (h.natDegree+1))) zle small

end SuperPolyChar2.Part52DyadicSchedule
#print axioms SuperPolyChar2.Part52DyadicSchedule.exists_sublinear_schedule

#print axioms SuperPolyChar2.Part52DyadicSchedule.rough_prime_denominator

