import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Slow diagonal roughness selection

An eventual assertion at each fixed cutoff yields an eventually valid
nondecreasing cutoff tending to infinity. This theorem does not assert a
rate of growth for the cutoff, nor supply the fixed-cutoff analytic input.
-/

namespace SuperPolyChar2.Part52Diagonal

open Filter

theorem exists_monotone_slow_cutoff (good : ℕ → ℕ → Prop)
    (h : ∀ z, ∀ᶠ n in atTop, good z n) :
    ∃ z : ℕ → ℕ, Monotone z ∧ Tendsto z atTop atTop ∧
      ∀ᶠ n in atTop, good (z n) n := by
  classical
  choose threshold hthreshold using fun k => eventually_atTop.mp (h k)
  let s (n : ℕ) : Finset ℕ :=
    insert 0 ((Finset.range (n + 1)).filter fun k => threshold k ≤ n)
  have sn (n : ℕ) : (s n).Nonempty := by
    exact ⟨0, Finset.mem_insert_self 0 _⟩
  let z (n : ℕ) := (s n).max' (sn n)
  have hz (n : ℕ) : z n ∈ s n := Finset.max'_mem _ _
  refine ⟨z, ?_, ?_, ?_⟩
  · intro n m hnm
    apply Finset.le_max' _ _ _
    simp only [s, Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hz ⊢
    rcases hz n with h0 | ⟨hr, ht⟩
    · exact Or.inl h0
    · exact Or.inr ⟨lt_of_lt_of_le hr (Nat.succ_le_succ hnm), ht.trans hnm⟩
  · apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (max k (threshold k))] with n hn
    apply Finset.le_max' _ _ _
    simp only [s, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    exact Or.inr ⟨Nat.lt_succ_of_le ((le_max_left _ _).trans hn),
      (le_max_right _ _).trans hn⟩
  · filter_upwards [eventually_ge_atTop (threshold 0)] with n hn
    apply hthreshold (z n) n
    have hm := hz n
    simp only [s, Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hm
    rcases hm with h0 | ⟨_, ht⟩
    · simpa only [h0] using hn
    · exact ht

end SuperPolyChar2.Part52Diagonal

#print axioms SuperPolyChar2.Part52Diagonal.exists_monotone_slow_cutoff

