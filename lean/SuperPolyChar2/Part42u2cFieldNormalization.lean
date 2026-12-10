import SuperPolyChar2.Part42u2FieldSchedule
import SuperPolyChar2.Part40fChangeVariable

/-! # Uniform estimates for the full upper layer of shifts -/
namespace SuperPolyChar2.Part42u
open Polynomial Filter Char2Chowla.Part27a1 Part40d Part40f Part42q
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K]

/-- On the upper layer a linear change of indeterminate makes the target
monic while preserving the normalized bilinear form and the weight bounds. -/
theorem field_normalize_upper (f : K[X] → ℤ)
    (hinv : ∀ s d p, f (scaleDegree s d p)=f p)
    (H : NormBranch f lowOrUpper 40000 (fun n B => 20*B≤n)) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B → 20*B≤n →
      ∀ h : K[X], ((A+B=n ∧ h≠0 ∧ h.natDegree<A+B) ∨ (A+B+1=n ∧ h.natDegree=n)) →
      ∀ α β : K[X]→ℂ, (∀ a, ‖α a‖≤1) → (∀ b, ‖β b‖≤1) →
      ‖weightedShift f h A B α β‖≤(qK K:ℝ)^(-(B:ℝ)/2)+(qK K:ℝ)^(-c*n) := by
  obtain ⟨c,hc,H⟩ := H
  refine ⟨c,hc,?_⟩
  filter_upwards [H] with n hn A B hB hs h hh α β hα hβ
  have hfrac : 2000*n≤40000*(n-4*B) := by omega
  rcases hh with ⟨he,h₀,dh⟩|⟨he,dh⟩
  · exact hn A B hB he.le (by omega) hfrac hs h (Or.inl ⟨h₀,dh,he⟩) α β hα hβ
  · obtain ⟨s,hmon,hd⟩ := top_shift_monic (dh.trans he.symm)
    rw [←weightedShift_scale f hinv s h A B α β]
    exact hn A B hB (by omega) he.ge hfrac hs (scaleDegree s (A+B) h)
      (Or.inr ⟨hmon,hd.trans he,he⟩) _ _ (fun a => hα _) (fun b => hβ _)

end SuperPolyChar2.Part42u
