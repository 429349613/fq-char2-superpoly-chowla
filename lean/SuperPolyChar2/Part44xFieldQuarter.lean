import SuperPolyChar2.Part44q7WideFieldBranch
import SuperPolyChar2.Part44v6FieldCleanup
import SuperPolyChar2.Part44v7FieldSignedPairs
import SuperPolyChar2.Part42u5FieldMobius
import SuperPolyChar2.Part42aa2FieldLiouvilleEndpoint

/-! # Characteristic-two Type II estimates below one quarter -/
namespace SuperPolyChar2.Part44x
open Polynomial Filter Char2Chowla.Part27a1
open Part40d Part40f Part42q Part42u Part44v
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Uniform total-degree form for nonzero lower shifts and all upper shifts. -/
def FieldQuarter (f : K[X]→ℤ) (ε : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1 ≤ B → (B:ℝ) ≤ (1/4-ε)*n →
    ∀ h : K[X], ((A+B=n ∧ h≠0 ∧ h.natDegree < A+B) ∨ (A+B+1=n ∧ h.natDegree=n)) →
    ∀ α β : K[X]→ℂ, (∀ a, ‖α a‖ ≤ 1) → (∀ b, ‖β b‖ ≤ 1) →
      ‖weightedShift f h A B α β‖ ≤ (qK K:ℝ)^(-(B:ℝ)/2)+(qK K:ℝ)^(-c*n)

theorem field_quarter_from_branches (f : K[X]→ℤ) (hf : ∀ z, |f z|≤1)
    (hinv : ∀ s d p, f (scaleDegree s d p)=f p) {ε : ℝ} (hε : 0 < ε)
    (narrow : ∀ S : ℕ, 40000≤S → NormBranch f lowOrUpper S (fun n B => 20*B≤n))
    (wide : ∀ S : ℕ, 40000≤S → RetainedWide f S) : FieldQuarter f ε := by
  obtain ⟨c,hc,H⟩ := glue_bandwidth hε narrow (fun S hS =>
    normBranch_of_squared (Part44q.wide_branch_of_signed f hf S hS
      (signedWide_of_retained hf S hS (wide S hS))))
  refine ⟨c,hc,?_⟩
  filter_upwards [H] with n hn A B hB hband h hh α β hα hβ
  rcases hh with ⟨he,h₀,dh⟩|⟨he,dh⟩
  · exact hn A B hB he.le (by omega) hband h (Or.inl ⟨h₀,dh,he⟩) α β hα hβ
  · obtain ⟨s,hmon,hd⟩ := top_shift_monic (dh.trans he.symm)
    rw [←weightedShift_scale f hinv s h A B α β]
    exact hn A B hB (by omega) he.ge hband (scaleDegree s (A+B) h)
      (Or.inr ⟨hmon,hd.trans he,he⟩) _ _ (fun a => hα _) (fun b => hβ _)

/-- The actual Möbius form with arbitrary bounded complex weights. -/
theorem field_mobius_quarter {ε : ℝ} (hε : 0 < ε) : FieldQuarter (muK (K:=K)) ε :=
  field_quarter_from_branches muK abs_muK_le_one mu_scaleDegree hε
    Part42u.field_mobius Part44v.retained_wide_mobius

/-- The actual Liouville form with the same sharp short-side diagonal. -/
theorem field_liouville_quarter {ε : ℝ} (hε : 0 < ε) : FieldQuarter (lambdaK (K:=K)) ε :=
  field_quarter_from_branches lambdaK (fun z => Part34.abs_lamK_le_one z) lambda_scaleDegree hε
    Part42aa.narrow_liouville Part44v.retained_wide_liouville

end SuperPolyChar2.Part44x
