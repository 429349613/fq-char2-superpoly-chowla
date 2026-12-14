import Mathlib.RingTheory.Trace.Basic

/-! Nontrivial trace characters after extending the constant field.
One cannot use the coefficient 1 as a universal detecting test: in even
extension degree its trace to the prime field is zero. -/
namespace SuperPolyChar2.Part63

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  [FiniteDimensional k K] [Algebra.IsSeparable k K]

theorem exists_trace_mul_eq_one {c : K} (hc : c ≠ 0) :
    ∃ x : K, Algebra.trace k K (c*x) = 1 := by
  obtain ⟨y,hy⟩ := Algebra.trace_surjective k K (1 : k)
  refine ⟨c⁻¹*y,?_⟩
  rwa [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

theorem trace_pairing_coeff_injective :
    Function.Injective (fun c : K => fun x : K => Algebra.trace k K (c*x)) := by
  intro a b h
  by_contra hn
  obtain ⟨x,hx⟩ := exists_trace_mul_eq_one (k := k) (sub_ne_zero.mpr hn)
  have h' : Algebra.trace k K (a*x) = Algebra.trace k K (b*x) := congrFun h x
  rw [sub_mul, map_sub, h', sub_self] at hx
  exact zero_ne_one hx

end SuperPolyChar2.Part63
