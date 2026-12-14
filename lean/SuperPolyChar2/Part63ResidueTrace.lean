import SuperPolyChar2.Part63TraceDual
import Mathlib.Algebra.Polynomial.Div

/-! A nonzero polynomial residue is detected by the top coefficient paired
with the field trace. No test that assumes trace(1)=1 is used. -/
namespace SuperPolyChar2.Part63
open Polynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  [FiniteDimensional k K] [Algebra.IsSeparable k K]

theorem residue_trace_detects {E a : K[X]} (hE : E.Monic) (ha : a ≠ 0)
    (hdeg : a.natDegree < E.natDegree) :
    ∃ x : K[X], x.natDegree < E.natDegree ∧
      Algebra.trace k K (((a*x) %ₘ E).coeff (E.natDegree-1)) = 1 := by
  obtain ⟨c,hc⟩ := exists_trace_mul_eq_one (k := k) (leadingCoeff_ne_zero.mpr ha)
  have hcn : c ≠ 0 := by
    intro hz
    simp [hz] at hc
  let s := E.natDegree - 1 - a.natDegree
  let x := monomial s c
  have hxd : x.natDegree = s := natDegree_monomial_eq s hcn
  have hpos : s + a.natDegree = E.natDegree - 1 := by
    dsimp [s]
    omega
  have hx0 : x ≠ 0 := by
    intro hzero
    exact hcn (by simpa [x] using congrArg (fun p : K[X] => p.coeff s) hzero)
  have hax : a*x ≠ 0 := mul_ne_zero ha hx0
  have haxd : (a*x).natDegree < E.natDegree := by
    rw [natDegree_mul ha hx0, hxd, add_comm, hpos]
    omega
  refine ⟨x, hxd ▸ (show s < E.natDegree by omega), ?_⟩
  rw [(modByMonic_eq_self_iff hE).mpr (by
    rw [degree_eq_natDegree hax, degree_eq_natDegree hE.ne_zero]
    exact_mod_cast haxd)]
  change Algebra.trace k K ((a*monomial s c).coeff (E.natDegree-1)) = 1
  rw [← hpos, add_comm s, coeff_mul_monomial, coeff_natDegree]
  exact hc

end SuperPolyChar2.Part63
