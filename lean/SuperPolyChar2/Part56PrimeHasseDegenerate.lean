import SuperPolyChar2.Part56PrimeHasse
import SuperPolyChar2.Part56KloostermanDegenerate

/-! # Exact local Laurent factors at degenerate prime coefficients -/
namespace SuperPolyChar2.Part56PrimeHasse
open Polynomial Part53FiniteGaussBinary Part56KloostermanCRT Part56KloostermanDegenerate
open scoped Classical
noncomputable section
variable {P : (ZMod 2)[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
  [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)ˣ]

theorem prime_complete_right_zero (pm : P.Monic) (pos : 0<P.natDegree)
    (a : AdjoinRoot P) (ha : a≠0) :
    complete (phase (m:=P)) a 0 = -1 := by
  obtain ⟨c,cn,E⟩ := Part56PrimePhaseAdapter.prime_complete_as_kloosterman pm pos
  rw [E,mul_zero,kloosterman_right_zero _ (mul_ne_zero cn ha),Int.cast_neg,Int.cast_one]

theorem prime_complete_left_zero (pm : P.Monic) (pos : 0<P.natDegree)
    (b : AdjoinRoot P) (hb : b≠0) :
    complete (phase (m:=P)) 0 b = -1 := by
  obtain ⟨c,cn,E⟩ := Part56PrimePhaseAdapter.prime_complete_as_kloosterman pm pos
  rw [E,mul_zero,kloosterman_left_zero _ (mul_ne_zero cn hb),Int.cast_neg,Int.cast_one]

theorem prime_complete_both_zero (pm : P.Monic) (pos : 0<P.natDegree) :
    complete (phase (m:=P)) 0 0 = (Fintype.card (AdjoinRoot P):ℝ)-1 := by
  obtain ⟨c,cn,E⟩ := Part56PrimePhaseAdapter.prime_complete_as_kloosterman pm pos
  rw [E,mul_zero,kloosterman_both_zero,Int.cast_sub,Int.cast_natCast,Int.cast_one]

theorem prime_complete_bound_or_one_zero (pm : P.Monic) (pos : 0<P.natDegree)
    {a b : AdjoinRoot P} (h : a≠0 ∨ b≠0) :
    |complete (phase (m:=P)) a b|≤2*Real.sqrt (Fintype.card (AdjoinRoot P):ℝ) := by
  obtain ⟨c,cn,E⟩ := Part56PrimePhaseAdapter.prime_complete_as_kloosterman pm pos
  rw [E]
  exact sharp_or_one_zero (h.imp (mul_ne_zero cn) (mul_ne_zero cn))

end
end SuperPolyChar2.Part56PrimeHasse
#print axioms SuperPolyChar2.Part56PrimeHasse.prime_complete_both_zero
#print axioms SuperPolyChar2.Part56PrimeHasse.prime_complete_bound_or_one_zero
