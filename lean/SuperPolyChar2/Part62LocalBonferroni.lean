import SuperPolyChar2.Part62Base

/-!
# A finite sieve with bounded moments

Equalities for all joint moments up to order k control the error by
the elementary symmetric sum of order k. The induction allows the
measure to be weighted by a previously selected bad event.
-/

namespace SuperPolyChar2.Part62

open Finset Part46i
open scoped Classical Topology
noncomputable section

variable {ι α : Type*}

private theorem local_elementary_succ {s : Finset ι} {x : ι} (hx : x ∉ s)
    (w : ι → ℝ) (k : ℕ) :
    (∑ U ∈ (insert x s).powersetCard (k+1), ∏ i ∈ U, w i) =
      (∑ U ∈ s.powersetCard (k+1), ∏ i ∈ U, w i) +
      w x * (∑ U ∈ s.powersetCard k, ∏ i ∈ U, w i) := by
  have absent {j : ℕ} {U : Finset ι} (h : U ∈ s.powersetCard j) :
      x ∉ U := fun h' => hx ((mem_powersetCard.mp h).1 h')
  have dis : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert x)) := by
    apply disjoint_left.mpr
    intro V h hv
    obtain ⟨U, _, eq⟩ := mem_image.mp hv
    exact absent h (eq ▸ mem_insert_self x U)
  rw [powersetCard_succ_insert hx, sum_union dis, sum_image, mul_sum]
  · congr 1
    exact sum_congr rfl fun U h => prod_insert (absent h)
  · intro U hU V hV eq
    have he := congrArg (fun t : Finset ι => t.erase x) eq
    simpa only [erase_insert (absent hU), erase_insert (absent hV)] using he

private theorem local_unit_product (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) :
    0 ≤ (∏ i ∈ s, (1 - w i)) ∧ (∏ i ∈ s, (1 - w i)) ≤ 1 := by
  have h (i : ι) (hi : i ∈ s) : 0 ≤ 1 - w i := sub_nonneg.mpr (hw i hi).2
  exact ⟨prod_nonneg h, (prod_le_prod₀ h (g := fun _ => (1:ℝ))
    (fun i hi => sub_le_self _ (hw i hi).1)).trans_eq (prod_const_one ..)⟩

/-- A weighted count of simultaneous exclusions from exact moments. -/
theorem local_exclusion_bound (s : Finset ι) (Ω : Finset α)
    (I : ι → α → ℝ) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1)
    (hI : ∀ i ∈ s, ∀ a ∈ Ω, 0 ≤ I i a ∧ I i a ≤ 1)
    (μ : α → ℝ) (hμ : ∀ a ∈ Ω, 0 ≤ μ a) (k : ℕ)
    (mom : ∀ U ⊆ s, U.card ≤ k →
      (∑ a ∈ Ω, μ a * ∏ i ∈ U, I i a) = (∑ a ∈ Ω, μ a) * ∏ i ∈ U, w i) :
    |(∑ a ∈ Ω, μ a * ∏ i ∈ s, (1 - I i a)) - (∑ a ∈ Ω, μ a) * ∏ i ∈ s, (1 - w i)| ≤
      (∑ a ∈ Ω, μ a) * ∑ U ∈ s.powersetCard k, ∏ i ∈ U, w i := by
  induction s using Finset.induction_on generalizing μ k with
  | empty =>
    simp only [prod_empty, mul_one, sub_self, abs_zero]
    apply mul_nonneg (sum_nonneg hμ)
    apply sum_nonneg
    intro U h
    exact prod_nonneg fun i hi => (hw i ((mem_powersetCard.mp h).1 hi)).1
  | @insert x s hx ih =>
    have sx := subset_insert x s
    have xx := mem_insert_self x s
    have w' (i : ι) (hi : i ∈ s) := hw i (sx hi)
    have I' (i : ι) (hi : i ∈ s) := hI i (sx hi)
    cases k with
    | zero =>
      rw [powersetCard_zero, sum_singleton, prod_empty, mul_one]
      have bounds (a : α) (ha : a ∈ Ω) :=
        local_unit_product (insert x s) (fun i => I i a) (fun i hi => hI i hi a ha)
      have h0 : 0 ≤ ∑ a ∈ Ω, μ a * ∏ i ∈ insert x s, (1 - I i a) :=
        sum_nonneg fun a ha => mul_nonneg (hμ a ha) (bounds a ha).1
      have h1 : (∑ a ∈ Ω, μ a * ∏ i ∈ insert x s, (1 - I i a)) ≤ ∑ a ∈ Ω, μ a :=
        sum_le_sum fun a ha => mul_le_of_le_one_right (hμ a ha) (bounds a ha).2
      have hc := local_unit_product _ w hw
      have s0 := sum_nonneg hμ
      rw [abs_sub_le_iff]
      exact ⟨(sub_le_self _ (mul_nonneg s0 hc.1)).trans h1,
        (sub_le_self _ h0).trans (mul_le_of_le_one_right s0 hc.2)⟩
    | succ k =>
      let ν (a : α) := μ a * I x a
      have hn (a : α) (ha : a ∈ Ω) : 0 ≤ ν a :=
        mul_nonneg (hμ a ha) (hI x xx a ha).1
      have ht : (∑ a ∈ Ω, ν a) = (∑ a ∈ Ω, μ a) * w x := by
        simpa only [ν, prod_singleton] using
          mom {x} (singleton_subset_iff.mpr xx) (by simp)
      have hn_mom : ∀ U ⊆ s, U.card ≤ k →
          (∑ a ∈ Ω, ν a * ∏ i ∈ U, I i a) = (∑ a ∈ Ω, ν a) * ∏ i ∈ U, w i := by
        intro U hu hk
        have hxu : x ∉ U := fun hx' => hx (hu hx')
        have hh := mom (insert x U) (insert_subset_insert x hu) (by rw [card_insert_of_notMem hxu]; omega)
        rw [ht]
        simpa only [prod_insert hxu, ν, mul_assoc] using hh
      have left := ih w' I' μ hμ (k+1) (fun U hu => mom U (Subset.trans hu sx))
      have right := ih w' I' ν hn k hn_mom
      have hsplit :
          (∑ a ∈ Ω, μ a * ∏ i ∈ insert x s, (1 - I i a)) =
          (∑ a ∈ Ω, μ a * ∏ i ∈ s, (1 - I i a)) -
          ∑ a ∈ Ω, ν a * ∏ i ∈ s, (1 - I i a) := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro a _
        rw [prod_insert hx]
        dsimp [ν]
        ring
      rw [ht] at right
      rw [hsplit, prod_insert hx, local_elementary_succ hx, mul_add, ← mul_assoc _ (w x)]
      apply le_trans _ (add_le_add left right)
      have e (a b c d x : ℝ) :
          |a - b - c * ((1 - x) * d)| ≤ |a - c*d| + |b - c*x*d| := by
        rw [show a - b - c * ((1 - x) * d) = (a - c*d) - (b - c*x*d) by ring]
        exact abs_sub _ _
      exact e _ _ _ _ _

/-- The unweighted form used for monic coefficient boxes. -/
theorem local_sieve_upper (s : Finset ι) (Ω : Finset α)
    (I : ι → α → ℝ) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (hw₀ : ∀ i, 0 ≤ w i)
    (hI : ∀ i ∈ s, ∀ a ∈ Ω, 0 ≤ I i a ∧ I i a ≤ 1) (k : ℕ)
    (mom : ∀ U ⊆ s, U.card ≤ k →
      (∑ a ∈ Ω, ∏ i ∈ U, I i a) = (Ω.card:ℝ) * ∏ i ∈ U, w i) :
    (∑ a ∈ Ω, ∏ i ∈ s, (1 - I i a)) ≤
      (Ω.card:ℝ) * ((∏ i ∈ s, (1 - w i)) + (∑ i ∈ s, w i)^k / k.factorial) := by
  have ht := local_exclusion_bound s Ω I w hw hI (fun _ => 1) (by simp) k (by
    intro U h h'
    simpa using mom U h h')
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at ht
  have hs : (∑ U ∈ s.powersetCard k, ∏ i ∈ U, w i) ≤ (∑ i ∈ s,w i)^k / k.factorial :=
    (le_div_iff₀ (by positivity)).mpr (by
      rw [mul_comm]
      exact subset_moment s w hw₀ k)
  rw [mul_add, add_comm, ← sub_le_iff_le_add]
  exact (le_abs_self _).trans (ht.trans (mul_le_mul_of_nonneg_left hs (by positivity)))

end
end SuperPolyChar2.Part62
