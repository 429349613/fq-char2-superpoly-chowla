import SuperPolyChar2.Part58WallPowers
import SuperPolyChar2.Part63LimitAssembly

/-! A narrow interface for the signed-moment proof. The compact and collar
estimates are explicit premises, not declared axioms or assumed conclusions. -/

namespace SuperPolyChar2.Part63
open Filter Finset Polynomial
open SuperPolyChar2.Part58
open scoped Topology

/-- An asymptotic for the actual von Mangoldt correlation transfers to the
ordered count of true twin irreducibles, not to a prime-power count. -/
theorem twin_count_limit_of_mangoldt {c : ℝ}
    (hlimit : Tendsto (fun n : ℕ => bracket n Lambda Lambda / (2:ℝ)^n)
      atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (twins n).card / (2:ℝ)^n)
      atTop (𝓝 c) := by
  have hlim := hlimit.sub power_error_tendsto
  rw [sub_zero] at hlim
  apply hlim.congr
  intro n
  ring

/-- A positive constant proves existence in every sufficiently large degree. -/
theorem eventually_twins_of_mangoldt {c : ℝ} (hc : 0 < c)
    (hlimit : Tendsto (fun n : ℕ => bracket n Lambda Lambda / (2:ℝ)^n)
      atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop, ∃ P : R, P.Monic ∧ P.natDegree = n ∧
      Irreducible P ∧ Irreducible (P+h) := by
  classical
  have hpos := (twin_count_limit_of_mangoldt hlimit).eventually (lt_mem_nhds hc)
  filter_upwards [hpos] with n hn
  have hne : (twins n).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.mp h0, card_empty, Nat.cast_zero, mul_zero, zero_div] at hn
    exact (lt_irrefl (0 : ℝ)) hn
  obtain ⟨p,hp⟩ := hne
  obtain ⟨hf,hq⟩ := mem_filter.mp hp
  obtain ⟨hm,hi,hd⟩ := Char2Chowla.Part27b2A.mem_monicIrredFinsetK_iff.mp hf
  exact ⟨p,hm,hd,hi,hq⟩

end SuperPolyChar2.Part63
