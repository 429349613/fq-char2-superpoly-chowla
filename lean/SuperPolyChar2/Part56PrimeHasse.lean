import SuperPolyChar2.Part56NativeHasseSharp
import SuperPolyChar2.Part56PrimePhaseAdapter

/-! # Native sharp bound for the actual binary prime-modulus Laurent phase -/
namespace SuperPolyChar2.Part56PrimeHasse
open Polynomial Part53FiniteGaussBinary Part56KloostermanCRT
open scoped Classical
noncomputable section

theorem prime_complete_bound {P : (ZMod 2)[X]} (pm : P.Monic) (pos : 0<P.natDegree)
    [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] [CharP (AdjoinRoot P) 2]
    [Fintype (AdjoinRoot P)ˣ] {a b : AdjoinRoot P} (ha : a≠0) (hb : b≠0) :
    |complete (phase (m:=P)) a b|≤2*Real.sqrt (Fintype.card (AdjoinRoot P):ℝ) := by
  exact Part56PrimePhaseAdapter.prime_complete_bound_of_field_bound pm pos
    (fun _ _ h j => Part56NativeHasse.sharp h j) ha hb

end
end SuperPolyChar2.Part56PrimeHasse
#print axioms SuperPolyChar2.Part56PrimeHasse.prime_complete_bound
