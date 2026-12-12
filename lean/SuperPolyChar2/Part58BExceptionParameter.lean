import SuperPolyChar2.Part58CRT

/-! # Actual affine parametrization and cross-Wronskian identity -/
namespace SuperPolyChar2.Part58BExceptions
open Polynomial
open Char2Chowla.Part27a1
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
/-- A compatible affine solution has exactly one common parameter. -/
theorem common_parameter {a₀ b c₀ d h : K[X]} (d0 : d ≠ 0)
    (cop : IsCoprime b d) (base : a₀*b+h=c₀*d) (a c : K[X]) :
    a*b+h=c*d ↔ ∃! u : K[X], a=a₀+d*u ∧ c=c₀+b*u := by
  constructor
  · intro eq
    have bal : b*(a-a₀)=d*(c-c₀) := by linear_combination eq - base
    have dv : d ∣ a-a₀ := cop.symm.dvd_of_dvd_mul_left ⟨c-c₀,bal⟩
    obtain ⟨u,hu⟩ := dv
    have cu : c-c₀=b*u := mul_left_cancel₀ d0 (by rw [←bal,hu]; ring)
    refine ⟨u, ⟨?_,?_⟩, ?_⟩
    · linear_combination hu
    · linear_combination cu
    · intro v hv
      exact mul_left_cancel₀ d0 (add_left_cancel (hv.1.symm.trans (by linear_combination hu)))
  · rintro ⟨u,⟨ha,hc⟩,_⟩
    rw [ha,hc]
    linear_combination base

end SuperPolyChar2.Part58BExceptions
#print axioms SuperPolyChar2.Part58BExceptions.common_parameter
