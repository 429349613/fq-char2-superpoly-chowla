import SuperPolyChar2.Part61Deep
import SuperPolyChar2.Part61Endpoint
import SuperPolyChar2.Part60MarkedDivisors

/-!
# Graph-volume reduction for the prescribed quadratic shift

The two single-class progressions and a profile on the actual frozen
coefficient slices are explicit inputs. The count uses the degree-ordered
Euler product and the original ordered pairs of irreducibles.
-/

namespace SuperPolyChar2.Part61

open Polynomial Filter Finset Part59 Part46h1 Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem graph_normalized {h : K[X]} (hm : h.Monic) (hs : Squarefree h)
    (hd : h.natDegree = 2) (hq : 4096 ≤ qK K) (hp : ShortProgressions h)
    (ha : HookProgressions h) (hg : RationalProfiles h) :
    ∀ᶠ n : ℕ in atTop,
      |(n:ℝ)^2 * (primePairs h n).card / (qK K:ℝ)^n - shortSeries h| ≤
        4 * ((qK K:ℝ)^(-(1:ℝ)/100000))^n := by
  let q := (qK K:ℝ)
  have hq1 : 1 < q := by unfold q; exact_mod_cast (show 1 < qK K by omega)
  obtain ⟨A,_,hA⟩ := graph_short hq hp
  obtain ⟨B,_,hB⟩ := graph_long hm hs hd hq ha hg
  filter_upwards [eventually_ge_atTop 3, hA, hB, graph_absorb hq1 A 2,
    graph_absorb hq1 B 6, graph_power_error hm hd hq, graph_tail hm hd hq]
    with n hn hshort hlong hs₁ hs₂ e₁ ht
  let u := (q^(-(1:ℝ)/100000))^n
  have e₂ : |shortContribution h n (17*n/25) / q^n - progressionMain h (17*n/25)| ≤ u :=
    hshort.trans hs₁
  have e₃ : |graphLong h n / q^n| ≤ u := hlong.trans hs₂
  change |(n:ℝ)^2 * (primePairs h n).card / q^n - unitCorrelation h n / q^n| ≤ u at e₁
  change |progressionMain h (17*n/25) - shortSeries h| ≤ u at ht
  change |(n:ℝ)^2 * (primePairs h n).card / q^n - shortSeries h| ≤ 4 * u
  rw [graph_switch (by omega), add_div] at e₁
  rw [abs_le] at e₁ e₂ e₃ ht ⊢
  constructor <;> linarith

/-- The quantitative estimate holds in all sufficiently large degrees. -/
theorem graph_count_of_inputs {h : K[X]} (hm : h.Monic) (hs : Squarefree h)
    (hd : h.natDegree = 2) (hq : 4096 ≤ qK K)
    (hp : ShortProgressions h) (ha : HookProgressions h) (hg : RationalProfiles h) :
    ∃ S : ℝ, 1/2 ≤ S ∧ Tendsto (singularPrefix h) atTop (𝓝 S) ∧
      ∀ᶠ n : ℕ in atTop,
        |(n:ℝ)^2 * (primePairs h n).card - (qK K:ℝ)^n * S| ≤
          4 * (qK K:ℝ)^(((1:ℝ) - 1/100000) * n) := by
  refine ⟨shortSeries h, shortSeries_lower hm.ne_zero hd.le hq,
    singularPrefix_tendsto hm.ne_zero hd.le hq, ?_⟩
  filter_upwards [graph_normalized hm hs hd hq hp ha hg] with n hn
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
theorem graph_existence {h : K[X]} (hm : h.Monic) (hs : Squarefree h)
    (hd : h.natDegree = 2) (hq : 4096 ≤ qK K)
    (hp : ShortProgressions h) (ha : HookProgressions h) (hg : RationalProfiles h) :
    ∀ᶠ n : ℕ in atTop, ∃ P : K[X], P.Monic ∧ P.natDegree = n ∧
      Irreducible P ∧ Irreducible (P + h) := by
  have hq1 : (1:ℝ) < qK K := by exact_mod_cast (show 1 < qK K by omega)
  have hr := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by norm_num : -(1:ℝ)/100000 < 0)
  have H := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).const_mul (4:ℝ)
  rw [mul_zero] at H
  filter_upwards [graph_normalized hm hs hd hq hp ha hg,
    H.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn ht
  have he : (primePairs h n).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty, card_empty, Nat.cast_zero, mul_zero, zero_div,
      zero_sub, abs_neg] at hn
    exact (not_lt.mpr ((shortSeries_lower hm.ne_zero hd.le hq).trans (le_abs_self _)))
      (hn.trans_lt ht)
  obtain ⟨P,hP⟩ := he
  obtain ⟨hm',hi,hi'⟩ := mem_filter.mp hP
  obtain ⟨mp, nd⟩ := mem_monic_layer.mp hm'
  exact ⟨P, mp, nd, hi, hi'⟩

/-- Specialization of the three-input theorem to the prescribed quadratic. -/
theorem fixed_quadratic_of_inputs (hq : 4096 ≤ qK K)
    (hp : ShortProgressions (X^2+X:K[X])) (ha : HookProgressions (X^2+X:K[X]))
    (hg : RationalProfiles (X^2+X:K[X])) :
    ∀ᶠ n : ℕ in atTop, ∃ P : K[X], P.Monic ∧ P.natDegree = n ∧
      Irreducible P ∧ Irreducible (P + (X^2+X)) := by
  obtain ⟨hm,hs,hd⟩ := Part60.quadratic_data (K:=K)
  exact graph_existence hm hs hd hq hp ha hg

end
end SuperPolyChar2.Part61
