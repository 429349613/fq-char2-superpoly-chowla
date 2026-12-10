import SuperPolyChar2.Part49b2PrimeTransfer
import SuperPolyChar2.Part49c4FastTypeIMass
import SuperPolyChar2.Part49dAveragedTypeI

/-! # The elementary fixed-shift estimate at the logarithmic cutoff -/

namespace SuperPolyChar2.Part49e

open Polynomial Finset Filter Asymptotics Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part46j2 Part47a Part47e Part47h Part49c
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem fast_rate_zero : Tendsto fastRate atTop (𝓝 0) := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hl := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ht)
  have small := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp ht
  have top : Tendsto (fun n : ℕ => (Real.log n)^2 / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using small
  have product := top.mul (tendsto_inv_atTop_zero.comp hl)
  change Tendsto (fun n : ℕ => (Real.log n)^2 / Real.log (Real.log n) / n) atTop (𝓝 0)
  simpa only [mul_zero,Function.comp_def,fastRate,div_eq_mul_inv,mul_right_comm] using product

/-- A finite upper bound on the two truncated Type I sums transfers to the
actual prime mean, uniformly for the two arithmetic functions. -/
theorem rate_from_scheduled_mass {h : K[X]} (hh : h≠0)
    (mass : ∀ᶠ n : ℕ in atTop, ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
      roughTypeIMass K f h n (cutoff (qK K) n) (depth n) (Part47f.roughCut n)
        (topMark (qK K) h.natDegree n) ≤ (qK K:ℝ)^n/(n:ℝ)^4) :
    ∃ M : ℝ, 0<M ∧ ∀ᶠ n : ℕ in atTop, ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
      |primeMean f h n| ≤ M*fastRate n := by
  obtain ⟨C,hC,T⟩ := Part49b.mobius_liouville_transfer hh
  obtain ⟨_,_,geo⟩ := fast_geometry (q:=qK K) Fintype.one_lt_card h.natDegree
  refine ⟨C+2,by linarith,?_⟩
  filter_upwards [T,mass,geo,eventually_ge_atTop (1:ℕ)] with n P B G hn
  intro f hf
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  have count : (qK K:ℝ)^n ≤ 2*((n:ℝ)*Iq K n) := by exact_mod_cast Iq_lower_bound (K:=K) hn
  have ip : 0 < (Iq K n:ℝ) := by
    by_contra! bad
    have qp : 0 < (qK K:ℝ) := by exact_mod_cast Fintype.card_pos (α:=K)
    nlinarith only [pow_pos qp n,count,mul_nonpos_of_nonneg_of_nonpos np.le bad]
  have pow := pow_le_pow_right₀ one (by decide : 2≤4)
  have small : ((qK K:ℝ)^n/(n:ℝ)^4)/(Iq K n:ℝ) ≤ 2*(n:ℝ)⁻¹ := by
    rw [div_le_iff₀ ip,div_le_iff₀ (pow_pos np 4)]
    have pay := mul_le_mul_of_nonneg_left pow (show 0≤2*(n:ℝ)⁻¹*(Iq K n:ℝ) by positivity)
    apply count.trans (le_trans (le_of_eq _) pay)
    field_simp
  have v := (div_le_div_of_nonneg_right (B f hf) ip.le).trans small
  have rinv := G.2.2.2.2.2.2.2.2
  linarith only [P f hf,v,rinv]

/-- Per-degree estimates for signed marked moduli imply the scheduled mass
bound. The unmarked estimate holds for both functions over the whole field. -/
theorem mass_from_scheduled_rows {h : K[X]}
    (rows : ∀ᶠ n : ℕ in atTop, ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
      ∀ D∈Icc (Part47f.roughCut n) (topMark (qK K) h.natDegree n),
      ∀ l∈range (depth n*cutoff (qK K) n+1),
      |∑ P∈monicIrredFinsetK K D, ∑ d∈smallModuli K (cutoff (qK K) n) (depth n) l,
        smallSign d*(progressionSum n (P*d) h f:ℝ)| ≤ (qK K:ℝ)^n/(n:ℝ)^7) :
    ∀ᶠ n : ℕ in atTop, ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
      roughTypeIMass K f h n (cutoff (qK K) n) (depth n) (Part47f.roughCut n)
        (topMark (qK K) h.natDegree n) ≤ (qK K:ℝ)^n/(n:ℝ)^4 := by
  filter_upwards [rough_typeI_from_degree_pairs mobius_elementary_ap h,
    rough_typeI_from_degree_pairs liouville_elementary_ap h,rows] with n mu lam R
  have hi : topMark (qK K) h.natDegree n ≤ n := by unfold topMark; omega
  rintro f (rfl | rfl)
  · exact mu (Part47f.roughCut n) (topMark (qK K) h.natDegree n) hi (R _ (Or.inl rfl))
  · exact lam (Part47f.roughCut n) (topMark (qK K) h.natDegree n) hi (R _ (Or.inr rfl))

omit [CharP K 2] in
private theorem rate_and_limit {h : K[X]} (f : K[X]→ℤ) (hf : f=muK ∨ f=lambdaK)
    (H : ∃ M : ℝ, 0<M ∧ ∀ᶠ n : ℕ in atTop, ∀ g : K[X]→ℤ, (g=muK ∨ g=lambdaK) →
      |primeMean g h n|≤M*fastRate n) :
    (primeMean f h =O[atTop] fastRate) ∧ Tendsto (primeMean f h) atTop (𝓝 0) := by
  obtain ⟨M,hM,H⟩ := H
  have O : primeMean f h =O[atTop] fastRate := IsBigO.of_bound M (H.mono fun n hn => by
    simp only [Real.norm_eq_abs]
    exact (hn f hf).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hM.le))
  exact ⟨O,O.trans_tendsto fast_rate_zero⟩

/-- A common eventual bound for Möbius and Liouville on irreducibles shifted
by a fixed nonzero polynomial over a fixed finite field of characteristic two. -/
theorem elementary_prime_mean_rate {h : K[X]} (hh : h≠0) :
    ∃ M : ℝ, 0<M ∧ ∀ᶠ n : ℕ in atTop, ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
      |primeMean f h n|≤M*fastRate n :=
  rate_from_scheduled_mass hh (mass_from_scheduled_rows (Part49d.scheduled_marked_rows hh))

theorem mobius_fixed_prime_shift {h : K[X]} (hh : h≠0) :
    (primeMean muK h =O[atTop] fastRate) ∧ Tendsto (primeMean muK h) atTop (𝓝 0) :=
  rate_and_limit _ (Or.inl rfl) (elementary_prime_mean_rate hh)

theorem liouville_fixed_prime_shift {h : K[X]} (hh : h≠0) :
    (primeMean lambdaK h =O[atTop] fastRate) ∧ Tendsto (primeMean lambdaK h) atTop (𝓝 0) :=
  rate_and_limit _ (Or.inr rfl) (elementary_prime_mean_rate hh)

end SuperPolyChar2.Part49e
