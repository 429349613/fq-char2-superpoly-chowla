import SuperPolyChar2.Part53BoxParseval
import SuperPolyChar2.Part53RayResidual
import SuperPolyChar2.Part53ModeBudget

/-! # Product-energy bound on an actual binary coset projection -/
namespace SuperPolyChar2.Part53OffBoxEnergy
open Finset Part53HayesBinary Part53BoxParseval
open scoped Classical
noncomputable section

theorem actual_coset_variance_bound {n : ℕ} (H : AddSubgroup (Digits n))
    (f g : Digits n→ℝ) (p e : Digits n→ℝ) {scale err : ℝ}
    (s0 : 0 ≤ scale) (r0 : 0 ≤ err)
    (nonnegative : ∀ a, a ∉ retained H → 0 ≤ p a ∧ 0 ≤ e a)
    (approx : ∀ a, a ∉ retained H →
      |transform f a| ≤ scale*p a+scale*e a+err ∧
      |transform g a| ≤ scale*p a+scale*e a+err) :
    let S := (univ : Finset (Digits n)) \ retained H
    (∑ h,(correlation f g h-average H (correlation f g) h)^2) /
      (Fintype.card (Digits n):ℝ)  ≤ 
      27*(scale^4*((∑ a∈S,(p a)^4)+(∑ a∈S,(e a)^4))+(S.card:ℝ)*err^4) := by
  intro S
  rw [average_offbox_variance]
  have nz (a : Digits n) (ha : a∈S) : a ∉ retained H := (mem_sdiff.mp ha).2
  simpa only [sum_const,nsmul_eq_mul] using
    Part53ProductEnergy.sum_bound S p e (fun _=>err) (transform f) (transform g) s0
      (fun a ha=>⟨(nonnegative a (nz a ha)).1,(nonnegative a (nz a ha)).2,r0⟩)
      (fun a ha=>approx a (nz a ha))

end
end SuperPolyChar2.Part53OffBoxEnergy
#print axioms SuperPolyChar2.Part53OffBoxEnergy.actual_coset_variance_bound

