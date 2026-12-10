import SuperPolyChar2.Part37iSemiprimeLiouville
import SuperPolyChar2.Part38aCriticalBoundary
import SuperPolyChar2.Part39xMovingLiouvilleSemiprime

/-! # Super-polynomial shifts at logarithmic-to-linear semiprime bandwidths -/

namespace SuperPolyChar2.Part39y

open Filter Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2D
open SuperPolyChar2.Part32d SuperPolyChar2.Part33a SuperPolyChar2.Part37f SuperPolyChar2.Part37h
open SuperPolyChar2.Part37i SuperPolyChar2.Part38 SuperPolyChar2.Part39d
open SuperPolyChar2.Part39v SuperPolyChar2.Part39x
open scoped Classical Topology

/-- The finite prime-density factor contributes `log (64*A*B)` to a sufficient
lower cutoff. The estimate also covers the extra exceptions of a moving target. -/
theorem semiprime_superpoly_at_log_cut {q : ℕ} (hq : 2 ≤ q) {z c : ℝ}
    (hz : 0 < z) (hc : 0 < c) :
    ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → B ≤ A →
      2*c*Real.log A*Real.log (Real.log A)+Real.log (64*(A:ℝ)*(B:ℝ)) ≤ (B:ℝ)*Real.log q →
      Real.sqrt (2*(A:ℝ)*(2*(B:ℝ)/(q:ℝ)^B+Real.exp (-z*Real.sqrt A))) +
      2*((A+B+1:ℕ):ℝ)/(q:ℝ)^B ≤ Real.exp (-c*Real.log A*Real.log (Real.log A)) := by
  obtain ⟨N,hN⟩ := loglog_decay_of_sqrt_decay (u:=fun n => Real.exp (-(z/2)*Real.sqrt n))
    (c:=z/2) (by positivity) (N:=0) (fun n _ => (abs_of_pos (Real.exp_pos _)).le)
    (2*c) (by positivity)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 64,absorb_polynomial (P:=2) hz] with A hn h64 htail B hB hBA hcut
  let U := Real.log (A:ℝ)*Real.log (Real.log (A:ℝ))
  let D := Real.exp (-c*U)
  have hA : 1 ≤ (A:ℝ) := by exact_mod_cast (show 1≤A by omega)
  have hB' : 1 ≤ (B:ℝ) := by exact_mod_cast hB
  have hA' : 64 ≤ (A:ℝ) := by exact_mod_cast h64
  have hBA' : (B:ℝ) ≤ A := by exact_mod_cast hBA
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0<q)
  have hQ : 0 < (q:ℝ)^B := pow_pos hq' _
  have hlog : 1 ≤ Real.log (A:ℝ) := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hU : 0 ≤ U := mul_nonneg (by linarith) (Real.log_nonneg hlog)
  have hD : 0 < D := Real.exp_pos _
  have hD1 : D ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hc.le hU])
  have hsq : Real.exp (-2*c*U) = D^2 := by
    dsimp only [D]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hlogQ : Real.log (64*(A:ℝ)*(B:ℝ)) ≤ (B:ℝ)*Real.log q + (-2*c*U) := by
    dsimp only [U]; linarith only [hcut]
  have hp := Real.exp_le_exp.mpr hlogQ
  rw [Real.exp_log (by positivity),Real.exp_add,Real.exp_nat_mul,Real.exp_log hq',hsq] at hp
  have het := hN A hn
  rw [abs_of_pos (Real.exp_pos _)] at het
  have heq : Real.exp (-(2*c)*Real.log A*Real.log (Real.log A)) = D^2 := by
    rw [← hsq]; congr 1; dsimp only [U]; ring
  rw [heq] at het
  have he := htail.trans het
  have hshort : (4*(A:ℝ)*(B:ℝ))/(q:ℝ)^B ≤ D^2/16 := by
    rw [div_le_iff₀ hQ]
    linarith only [hp]
  have hmul : 64*(A:ℝ) ≤ (A:ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hA' (Nat.cast_nonneg (α:=ℝ) A)]
  have hlong : 64*(A:ℝ)*Real.exp (-z*Real.sqrt A) ≤ D^2 :=
    (mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le).trans he
  have hs : Real.sqrt (2*(A:ℝ)*(2*(B:ℝ)/(q:ℝ)^B+Real.exp (-z*Real.sqrt A))) ≤ D/2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hh : 2*(A:ℝ)*(2*(B:ℝ)/(q:ℝ)^B+Real.exp (-z*Real.sqrt A)) =
        (4*(A:ℝ)*(B:ℝ))/(q:ℝ)^B + 2*(A:ℝ)*Real.exp (-z*Real.sqrt A) := by ring
    rw [hh]
    linarith only [hshort,hlong,sq_nonneg D]
  have hexc : 2*((A+B+1:ℕ):ℝ)/(q:ℝ)^B ≤ D/2 := by
    rw [div_le_iff₀ hQ]
    push_cast
    have hp' : 64*(A:ℝ)*(B:ℝ) ≤ (q:ℝ)^B*D := hp.trans
      (mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hD.le (sub_nonneg.mpr hD1)] : D^2≤D) hQ.le)
    nlinarith only [hp',mul_le_mul_of_nonneg_left hB' (by linarith only [hA] : 0≤(A:ℝ)),hBA',hA]
  have hout := add_le_add hs hexc
  calc _ ≤ D/2+D/2 := hout
    _ = _ := by dsimp only [D,U]; rw [show -c*Real.log A*Real.log (Real.log A) = -c*(Real.log A*Real.log (Real.log A)) by ring]; ring

/-- Any fixed positive margin in the logarithmic coefficient absorbs the
prime-density prefactor throughout `1 ≤ B ≤ A`. -/
theorem log_cut_of_margin {q : ℕ} {b c : ℝ} (hbc : c < b) :
    ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → B ≤ A →
      2*b*Real.log A*Real.log (Real.log A) ≤ (B:ℝ)*Real.log q →
      2*c*Real.log A*Real.log (Real.log A)+Real.log (64*(A:ℝ)*(B:ℝ)) ≤ (B:ℝ)*Real.log q := by
  have hlim := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))).eventually_ge_atTop (2/(b-c))
  filter_upwards [hlim,eventually_ge_atTop 64] with A hU h64 B hB hBA hb
  change 2/(b-c) ≤ Real.log (Real.log (A:ℝ)) at hU
  have hA : 0 < (A:ℝ) := by exact_mod_cast (by omega : 0<A)
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  have hlog : 0 ≤ Real.log (A:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤A))
  have h64' := Real.log_le_log (by norm_num : (0:ℝ)<64) (by exact_mod_cast h64 : (64:ℝ)≤A)
  have hB'' := Real.log_le_log hB' (by exact_mod_cast hBA : (B:ℝ)≤A)
  rw [Real.log_mul (by positivity) hB'.ne',Real.log_mul (by norm_num) hA.ne']
  nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (sub_pos.mpr hbc)).mp hU) hlog,
    h64',hB'',hb,hlog]

theorem semiprime_superpoly_of_margin {q : ℕ} (hq : 2 ≤ q) {z b c : ℝ}
    (hz : 0 < z) (hc : 0 < c) (hbc : c < b) :
    ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → B ≤ A →
      2*b*Real.log A*Real.log (Real.log A) ≤ (B:ℝ)*Real.log q →
      Real.sqrt (2*(A:ℝ)*(2*(B:ℝ)/(q:ℝ)^B+Real.exp (-z*Real.sqrt A))) +
      2*((A+B+1:ℕ):ℝ)/(q:ℝ)^B ≤ Real.exp (-c*Real.log A*Real.log (Real.log A)) := by
  filter_upwards [semiprime_superpoly_at_log_cut hq hz hc,log_cut_of_margin (q:=q) hbc] with A hA hcut
  exact fun B hB hBA hb => hA B hB hBA (hcut B hB hBA hb)

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Moving distinct nonzero shifts in a Möbius product at two primes. -/
theorem shifted_semiprime_mobius_superpoly_Fq (k : ℕ) (hk : 1 ≤ k)
    {b c : ℝ} (hc : 0 < c) (hbc : c < b) :
    ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B →
      2*b*Real.log A*Real.log (Real.log A) ≤ (B:ℝ)*Real.log (qK K) →
      B ≤ A/(10000*(effectiveRows K (2*k)+1)) →
      ∀ h : Fin k → K[X], Function.Injective h → (∀ i, h i ≠ 0) → (∀ i, (h i).natDegree < B) →
      |(∑ p ∈ monicIrredFinsetK K A, ∑ q ∈ monicIrredFinsetK K B, ∏ i, (muK (p*q+h i):ℝ)) /
        ((Iq K A:ℝ)*(Iq K B:ℝ))| ≤ Real.exp (-c*Real.log A*Real.log (Real.log A)) := by
  obtain ⟨v,hv,H⟩ := shifted_semiprime_linear_Fq (K:=K) k hk
  filter_upwards [H,semiprime_superpoly_of_margin (two_le_qK (K:=K)) hv hc hbc] with A hA hr
  intro B hB hlog hband h hi h0 hdeg
  have hq := qK_cast_pos (K:=K)
  have htail : 0 ≤ 2*((A+B+1:ℕ):ℝ)/(qK K:ℝ)^B := by positivity
  exact (hA B hB hband h hi h0 hdeg).trans
    ((le_add_of_nonneg_right htail).trans (hr B hB (hband.trans (Nat.div_le_self ..)) hlog))

/-- Moving distinct nonzero shifts in a Liouville product at two primes. -/
theorem shifted_semiprime_liouville_superpoly_Fq (k : ℕ) (hk : 1 ≤ k)
    {b c : ℝ} (hc : 0 < c) (hbc : c < b) :
    ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B →
      2*b*Real.log A*Real.log (Real.log A) ≤ (B:ℝ)*Real.log (qK K) →
      B ≤ A/(40000*(effectiveRows K (2*k)+1)) →
      ∀ h : Fin k → K[X], Function.Injective h → (∀ i, h i ≠ 0) → (∀ i, (h i).natDegree < B) →
      |(∑ p ∈ monicIrredFinsetK K A, ∑ q ∈ monicIrredFinsetK K B, ∏ i, (lambdaK (p*q+h i):ℝ)) /
        ((Iq K A:ℝ)*(Iq K B:ℝ))| ≤ Real.exp (-c*Real.log A*Real.log (Real.log A)) := by
  obtain ⟨v,hv,H⟩ := shifted_semiprime_liouville_sqrt_Fq (K:=K) k hk
  filter_upwards [H,semiprime_superpoly_of_margin (two_le_qK (K:=K)) hv hc hbc] with A hA hr
  intro B hB hlog hband h hi h0 hdeg
  have hq := qK_cast_pos (K:=K)
  have htail : 0 ≤ 2*((A+B+1:ℕ):ℝ)/(qK K:ℝ)^B := by positivity
  exact (hA B hB hband h hi h0 hdeg).trans
    ((le_add_of_nonneg_right htail).trans (hr B hB (hband.trans (Nat.div_le_self ..)) hlog))

/-- Möbius correlation at a monic additive target of degree `A+B+1`. -/
theorem moving_semiprime_mobius_superpoly_Fq {b c : ℝ} (hc : 0 < c) (hbc : c < b) :
    ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B →
      2*b*Real.log A*Real.log (Real.log A) ≤ (B:ℝ)*Real.log (qK K) →
      B ≤ A/(10000*(effectiveRows K 2+1)) → ∀ N : MonicDegK K (A+B+1),
      |movingPrimePair N.1 A B| ≤ Real.exp (-c*Real.log A*Real.log (Real.log A)) := by
  obtain ⟨v,hv,H⟩ := movingPrimePair_offdiag (K:=K)
  filter_upwards [H,semiprime_superpoly_of_margin (two_le_qK (K:=K)) hv hc hbc] with A hA hr
  intro B hB hlog hband N
  exact (hA B hB hband N).trans (hr B hB (hband.trans (Nat.div_le_self ..)) hlog)

/-- Liouville correlation at a monic additive target of degree `A+B+1`. -/
theorem moving_semiprime_liouville_superpoly_Fq {b c : ℝ} (hc : 0 < c) (hbc : c < b) :
    ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B →
      2*b*Real.log A*Real.log (Real.log A) ≤ (B:ℝ)*Real.log (qK K) →
      B ≤ A/(40000*(effectiveRows K 2+1)) → ∀ N : MonicDegK K (A+B+1),
      |movingLiouvillePrimePair N.1 A B| ≤ Real.exp (-c*Real.log A*Real.log (Real.log A)) := by
  obtain ⟨v,hv,H⟩ := movingLiouvillePrimePair_offdiag (K:=K)
  filter_upwards [H,semiprime_superpoly_of_margin (two_le_qK (K:=K)) hv hc hbc] with A hA hr
  intro B hB hlog hband N
  exact (hA B hB hband N).trans (hr B hB (hband.trans (Nat.div_le_self ..)) hlog)

end SuperPolyChar2.Part39y
