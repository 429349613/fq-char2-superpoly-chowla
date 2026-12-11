import SuperPolyChar2.Part52JointMarkedTypeI
import SuperPolyChar2.Part52PrimeBudget

/-! # Converting the Type I bounds to the rough-prime scale -/
namespace SuperPolyChar2.Part52TypeIPrimeScale
open Polynomial Finset Filter Real Char2Chowla.Part27a1
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Translate the monic-scale rapid bound to the prime-over-cutoff
scale, even when the rough cutoff is increasing. -/
theorem prime_scale (E : ℕ→ℝ) (z : ℕ→ℕ)
    (nn : ∀ᶠ n in atTop, 0≤E n) (zn : ∀ᶠ n in atTop, z n≤n)
    (L : Tendsto (fun n => E n/(qK K:ℝ)^n*(n:ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun n => E n*(z n:ℝ)/(Iq K n:ℝ)) atTop (𝓝 0) := by
  have H : Tendsto (fun n => 2*(E n/(qK K:ℝ)^n*(n:ℝ)^2)) atTop (𝓝 0) :=
    by simpa only [mul_zero] using L.const_mul 2
  apply squeeze_zero' (nn.mono (fun n En => div_nonneg (mul_nonneg En (by positivity)) (by positivity))) _ H
  filter_upwards [nn,zn,eventually_ge_atTop (1:ℕ)] with n E0 zn hn
  have qn : 0<(qK K:ℝ)^n := pow_pos (qK_cast_pos (K:=K)) _
  have lc : (qK K:ℝ)^n≤2*((n:ℝ)*(Iq K n:ℝ)) := by exact_mod_cast Iq_lower_bound (K:=K) hn
  have ip : 0<(Iq K n:ℝ) := by
    by_contra! bad
    have T := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) n) bad
    linarith only [qn,lc,T]
  have cZ : (z n:ℝ)≤n := by exact_mod_cast zn
  have B := mul_le_mul_of_nonneg_left lc (show 0≤E n*(z n:ℝ) by positivity)
  have C := mul_le_mul_of_nonneg_left cZ (show 0≤2*E n*(n:ℝ)*(Iq K n:ℝ) by positivity)
  apply (div_le_iff₀ ip).mpr
  rw [show 2*(E n/(qK K:ℝ)^n*(n:ℝ)^2)*(Iq K n:ℝ) =
    (2*E n*(n:ℝ)^2*(Iq K n:ℝ))/(qK K:ℝ)^n by ring]
  apply (le_div_iff₀ qn).mpr
  nlinarith only [B,C]

/-- The polynomial bound produced by the marked Type I degree mass
is more than sufficient for the rough population. -/
theorem marked_power_to_rough (E : ℕ→ℝ) (z : ℕ→ℕ)
    (nn : ∀ᶠ n in atTop, 0≤E n) (zn : ∀ᶠ n in atTop, z n≤n)
    (bound : ∀ᶠ n in atTop, E n≤(qK K:ℝ)^n/(n:ℝ)^5) :
    Tendsto (fun n => E n*(z n:ℝ)/(Iq K n:ℝ)) atTop (𝓝 0) := by
  apply prime_scale E z nn zn
  have H : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)^3) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_pow (by decide : 3≠0)] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).pow 3
  apply squeeze_zero' (nn.mono fun n h => by positivity) _ H
  filter_upwards [bound,eventually_ge_atTop (1:ℕ)] with n B n1
  have qp : 0<(qK K:ℝ)^n := pow_pos (qK_cast_pos (K:=K)) _
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right B qp.le) (by positivity)).trans_eq
  field_simp [qp.ne',np.ne']

end SuperPolyChar2.Part52TypeIPrimeScale
#print axioms SuperPolyChar2.Part52TypeIPrimeScale.marked_power_to_rough
