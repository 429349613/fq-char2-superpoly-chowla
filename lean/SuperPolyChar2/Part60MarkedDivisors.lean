import SuperPolyChar2.Part59RelativeSign
import SuperPolyChar2.Part60Long
import SuperPolyChar2.Part60Short

/-!
# Prime pairs from marked-divisor estimates in characteristic two

The two individual progression hypotheses and the deep double-sign
hypothesis are explicit. The quantitative theorem includes the actual
degree-ordered Euler product, the endpoint of the sharp truncation and
the proper prime-power error.
-/

namespace SuperPolyChar2.Part60

open Polynomial Filter Finset Part59 Part46h1 Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

theorem marked_tail {h : K[X]} (hm : h.Monic) (hd : h.natDegree = 2)
    (hq : 8192 ≤ qK K) :
    ∀ᶠ n : ℕ in atTop, |progressionMain h (7*n/10) - shortSeries h| ≤
      ((qK K:ℝ)^(-(1:ℝ)/4000))^n := by
  have hq' : 4096 ≤ qK K := by omega
  have hp : (4096:ℝ) ≤ qK K := by exact_mod_cast hq'
  have hr : (qK K:ℝ)^(-(1:ℝ)/4) ≤ 1/2 :=
    (shortRatio_le hp).trans (by norm_num)
  have hc : ∀ᶠ n : ℕ in atTop, n ≤ 2 * (7*n/10) ∧ (7*n/10) ≤ n := by
    filter_upwards [eventually_ge_atTop (5:ℕ)] with n hn
    omega
  filter_upwards [tail_saving_cutoff hp (fun n => 7*n/10) hc] with n hn
  change |shortMain h (7*n/10) - shortSeries h| ≤ _
  rw [shortMain_formula, shortSeries]
  exact (series_truncation (by positivity) hr (shortKernel_cum_q_bound hm.ne_zero hd.le hq') _).trans hn

variable [CharP K 2]

theorem normalized_count {h : K[X]} (hm : h.Monic) (hs : Squarefree h) (hd : h.natDegree = 2)
    (hq : 8192 ≤ qK K) (hp : LambdaProgressions h) (ha : MobiusProgressions K)
    (hg : DeepProfiles h) :
    ∀ᶠ n : ℕ in atTop,
      |(n:ℝ)^2 * (primePairs h n).card / (qK K:ℝ)^n - shortSeries h| ≤
        4 * ((qK K:ℝ)^(-(1:ℝ)/4000))^n := by
  let q := (qK K:ℝ)
  have hq1 : 1 < q := by unfold q; exact_mod_cast (show 1 < qK K by omega)
  obtain ⟨A,_,hA⟩ := short_error hq hp
  obtain ⟨B,_,hB⟩ := marked_long_error hm hs hd hq ha hg
  filter_upwards [eventually_ge_atTop 2000, hA, absorb_polynomial hq1 A 2,
    absorb_polynomial hq1 B 6, absorb_polynomial hq1 2 2, marked_tail hm hd hq]
    with n hn hshort hs₁ hs₂ hs₃ ht
  let u := (q^(-(1:ℝ)/4000))^n
  have e₁ : |(n:ℝ)^2 * (primePairs h n).card / q^n - unitCorrelation h n / q^n| ≤ u :=
    (prime_normalized_bound hm.ne_zero (by omega) (by omega)).trans hs₃
  have e₂ : |shortContribution h n (7*n/10) / q^n - progressionMain h (7*n/10)| ≤ u :=
    hshort.trans hs₁
  have e₃ : |markedLong h n / q^n| ≤ u := (hB n hn).trans hs₂
  change |progressionMain h (7*n/10) - shortSeries h| ≤ u at ht
  change |(n:ℝ)^2 * (primePairs h n).card / q^n - shortSeries h| ≤ 4 * u
  rw [marked_switch (by omega), add_div] at e₁
  rw [abs_le] at e₁ e₂ e₃ ht ⊢
  constructor <;> linarith

/-- The implicit threshold in n is allowed to depend on the fixed field. -/
theorem marked_count_of_inputs {h : K[X]} (hm : h.Monic) (hs : Squarefree h)
    (hd : h.natDegree = 2) (hq : 8192 ≤ qK K)
    (hp : LambdaProgressions h) (ha : MobiusProgressions K) (hg : DeepProfiles h) :
    ∃ S : ℝ, 1/2 ≤ S ∧ Tendsto (singularPrefix h) atTop (𝓝 S) ∧
      ∀ᶠ n : ℕ in atTop,
        |(n:ℝ)^2 * (primePairs h n).card - (qK K:ℝ)^n * S| ≤
          4 * (qK K:ℝ)^(((1:ℝ) - 1/4000) * n) := by
  have hq' : 4096 ≤ qK K := by omega
  refine ⟨shortSeries h, shortSeries_lower hm.ne_zero hd.le hq',
    singularPrefix_tendsto hm.ne_zero hd.le hq', ?_⟩
  filter_upwards [normalized_count hm hs hd hq hp ha hg] with n hn
  have hq0 : (0:ℝ) < qK K := by exact_mod_cast (show 0 < qK K by omega)
  have e (x : ℝ) : x - (qK K:ℝ)^n * shortSeries h =
      (qK K:ℝ)^n * (x / (qK K:ℝ)^n - shortSeries h) := by
    rw [mul_sub, mul_div_cancel₀ _ (pow_pos hq0 n).ne']
  rw [e, abs_mul, abs_of_pos (pow_pos hq0 n)]
  apply (mul_le_mul_of_nonneg_left hn (pow_pos hq0 n).le).trans_eq
  rw [mul_left_comm, ← Real.rpow_mul_natCast hq0.le,
    ← Real.rpow_natCast _ n, ← Real.rpow_add hq0]
  congr 2
  ring

/-- A nonzero leading constant gives an actual irreducible pair in every
sufficiently large degree. -/
theorem marked_existence {h : K[X]} (hm : h.Monic) (hs : Squarefree h)
    (hd : h.natDegree = 2) (hq : 8192 ≤ qK K)
    (hp : LambdaProgressions h) (ha : MobiusProgressions K) (hg : DeepProfiles h) :
    ∀ᶠ n : ℕ in atTop, ∃ P : K[X], P.Monic ∧ P.natDegree = n ∧
      Irreducible P ∧ Irreducible (P + h) := by
  have hq1 : (1:ℝ) < qK K := by exact_mod_cast (show 1 < qK K by omega)
  have hr := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by norm_num : -(1:ℝ)/4000 < 0)
  have H := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).const_mul (4:ℝ)
  rw [mul_zero] at H
  filter_upwards [normalized_count hm hs hd hq hp ha hg,
    H.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn ht
  have he : (primePairs h n).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty, card_empty, Nat.cast_zero, mul_zero, zero_div,
      zero_sub, abs_neg] at hn
    exact (not_lt.mpr ((shortSeries_lower hm.ne_zero hd.le (by omega)).trans (le_abs_self _)))
      (hn.trans_lt ht)
  obtain ⟨P,hP⟩ := he
  obtain ⟨hm',hi,hi'⟩ := mem_filter.mp hP
  obtain ⟨mp, nd⟩ := mem_monic_layer.mp hm'
  exact ⟨P, mp, nd, hi, hi'⟩

omit [Fintype K] [CharP K 2] in
theorem quadratic_data : (X^2+X:K[X]).Monic ∧ Squarefree (X^2+X:K[X]) ∧
    (X^2+X:K[X]).natDegree = 2 := by
  rw [show (X^2+X:K[X]) = X*(X+1) by ring]
  have hm : (X+1:K[X]).Monic := by simpa using (monic_X_add_C (1:K))
  have hd : (X+1:K[X]).natDegree = 1 := by
    simpa only [map_one] using natDegree_X_add_C (1:K)
  have hc : IsCoprime (X:K[X]) (X+1) := ⟨-1, 1, by ring⟩
  have hi : Irreducible (X+1:K[X]) := by
    simpa using (irreducible_X_sub_C (-1:K))
  exact ⟨monic_X.mul hm, squarefree_mul_of_isCoprime hc irreducible_X.squarefree hi.squarefree,
    by rw [natDegree_mul X_ne_zero hm.ne_zero, natDegree_X, hd]⟩

/-- Specialization of the three-input theorem to the prescribed quadratic. -/
theorem fixed_quadratic_of_inputs (hq : 8192 ≤ qK K)
    (hp : LambdaProgressions (X^2+X:K[X])) (ha : MobiusProgressions K)
    (hg : DeepProfiles (X^2+X:K[X])) :
    ∀ᶠ n : ℕ in atTop, ∃ P : K[X], P.Monic ∧ P.natDegree = n ∧
      Irreducible P ∧ Irreducible (P + (X^2+X)) := by
  obtain ⟨hm,hs,hd⟩ := quadratic_data (K:=K)
  exact marked_existence hm hs hd hq hp ha hg

end
end SuperPolyChar2.Part60
