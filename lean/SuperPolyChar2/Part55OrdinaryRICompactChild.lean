import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Sequential compactness upgrades child estimates to uniform estimates -/
namespace SuperPolyChar2.Part55OrdinaryRICompactChild

open Filter Set
open scoped Topology Classical

/-- To use induction on child residual states it is enough to establish
convergence along every convergent trajectory in a compact ratio range.
This lemma upgrades that sequential assertion to uniform convergence
over all actual choices in the current row. -/
theorem uniform_children {β X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (V : ℕ → Set β) (state : ℕ → β → X) (err : ℕ → β → ℝ) {K : Set X} (cmp : IsCompact K)
    (inside : ∀ n, ∀ b ∈ V n, state n b∈K)
    (path : ∀ (n : ℕ→ℕ) (b : ℕ→β) (t : X),
      Tendsto n atTop atTop → (∀ k, b k∈V (n k)) → t∈K →
      Tendsto (fun k=>state (n k) (b k)) atTop (𝓝 t) →
      Tendsto (fun k=>err (n k) (b k)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ b∈V n, err n b≤ε := by
  intro ε hp
  by_contra! bad
  have bad := frequently_atTop.mp bad
  choose n nlarge ns nmem nerr using bad
  have H : Tendsto n atTop atTop := tendsto_atTop.mpr
    (fun a => (eventually_ge_atTop a).mono (fun k hk=>(hk.trans (nlarge k))))
  obtain ⟨t,hK,φ,mono,st⟩ := cmp.tendsto_subseq (fun k=>inside (n k) (ns k) (nmem k))
  have e := path (n ∘ φ) (ns ∘ φ) t (H.comp mono.tendsto_atTop)
    (fun k=>nmem (φ k)) hK st
  have lt := e.eventually_lt_const hp
  obtain ⟨m,hm⟩ := eventually_atTop.mp lt
  exact (not_lt_of_ge (nerr (φ m)).le) (hm m le_rfl)

end SuperPolyChar2.Part55OrdinaryRICompactChild

#print axioms SuperPolyChar2.Part55OrdinaryRICompactChild.uniform_children
