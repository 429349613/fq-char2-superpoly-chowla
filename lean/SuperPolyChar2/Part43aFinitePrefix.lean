import SuperPolyChar2.Part43bSquarefreeDensity

/-! # Invariance of natural density under a finite change in the predicate -/

namespace SuperPolyChar2.Part43a
open Finset Filter SuperPolyChar2.Part43b
open scoped Topology Classical

private theorem count_tail_le {P Q : ℕ → Prop} {k : ℕ} (h : ∀ n ≥ k, P n → Q n) (N : ℕ) :
    countThrough P N ≤ countThrough Q N + k := by
  classical
  have hi : (Icc 1 N).filter P ⊆ (Icc 1 N).filter Q ∪ range k := by
    intro n hn
    obtain ⟨hN,hP⟩ := mem_filter.mp hn
    by_cases hk : k ≤ n
    · exact mem_union_left _ (mem_filter.mpr ⟨hN,h n hk hP⟩)
    · exact mem_union_right _ (mem_range.mpr (Nat.lt_of_not_ge hk))
  exact (card_le_card hi).trans (by simpa [countThrough] using
    (card_union_le ((Icc 1 N).filter Q) (range k)))

theorem density_congr_tail {P Q : ℕ → Prop} {d : ℝ}
    (h : ∃ k, ∀ n ≥ k, P n ↔ Q n)
    (ht : Tendsto (fun N : ℕ => (countThrough P N : ℝ)/N) atTop (𝓝 d)) :
    Tendsto (fun N : ℕ => (countThrough Q N : ℝ)/N) atTop (𝓝 d) := by
  obtain ⟨k,hk⟩ := h
  have hz : Tendsto (fun N : ℕ => (k:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₁ := ht.sub hz
  have h₂ := ht.add hz
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
  · filter_upwards with N
    have hb : (countThrough P N : ℝ) ≤ (countThrough Q N:ℝ) + k := by
      exact_mod_cast count_tail_le (fun n hn => (hk n hn).mp) N
    change _ / _ - _ / _ ≤ _
    rw [←sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
  · filter_upwards with N
    have hb : (countThrough Q N : ℝ) ≤ (countThrough P N:ℝ) + k := by
      exact_mod_cast count_tail_le (fun n hn => (hk n hn).mpr) N
    change _ ≤ _ / _ + _ / _
    rw [←add_div]
    exact div_le_div_of_nonneg_right hb (Nat.cast_nonneg N)

end SuperPolyChar2.Part43a
