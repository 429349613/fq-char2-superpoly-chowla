import SuperPolyChar2.Part54CStripRectangle

/-! # The actual Laurent phase in canonical polynomial coordinates -/
namespace SuperPolyChar2.Part54CStripRectanglePhase
open Polynomial
open Part54CBinaryFourier Part53FiniteGaussBinary
open Char2Chowla.Part25d1
open scoped Classical

private theorem word_coefficient {c r : F[X]} (hc : c.Monic) (hm : 0<c.natDegree)
    (hr : r ∈ degreeLT F c.natDegree) :
    (((X:F[X])*r)/ₘ c).coeff 0 = r.coeff (c.natDegree-1) := by
  by_cases r0 : r=0
  · simp [r0]
  have R := mem_degreeLT.mp hr
  rw [degree_eq_natDegree r0] at R
  have R' : r.natDegree < c.natDegree := WithBot.coe_lt_coe.mp R
  let Q := ((X:F[X])*r)/ₘ c
  let S := ((X:F[X])*r)%ₘ c
  have hQ : Q.natDegree=0 := by
    change (((X:F[X])*r)/ₘ c).natDegree=0
    rw [natDegree_divByMonic _ hc,natDegree_mul X_ne_zero r0,natDegree_X]
    omega
  have E := congrArg (fun f : F[X] => f.coeff c.natDegree)
    (modByMonic_add_div ((X:F[X])*r) c)
  change (S+c*Q).coeff c.natDegree = ((X:F[X])*r).coeff c.natDegree at E
  have S0 : S.coeff c.natDegree=0 := by
    apply coeff_eq_zero_of_degree_lt
    simpa [S,degree_eq_natDegree hc.ne_zero] using degree_modByMonic_lt ((X:F[X])*r) hc
  rw [coeff_add,S0,zero_add,show Q=C (Q.coeff 0) from eq_C_of_natDegree_eq_zero hQ,
      coeff_mul_C,coeff_natDegree,hc.leadingCoeff,one_mul] at E
  rw [show c.natDegree = (c.natDegree-1)+1 by omega,mul_comm (X:F[X]),←pow_one (X:F[X]),
      coeff_mul_X_pow] at E
  exact E

/-- Identify the binary Laurent pairing actually used by the CRT sum. -/
theorem phase_top {c : F[X]} (hc : c.Monic) (hm : 0<c.natDegree) (w : F[X]) :
    phaseR (AdjoinRoot.mk c w) =
      (walshSign ((w%ₘ c).coeff (c.natDegree-1)) : ℝ) := by
  have mw : AdjoinRoot.mk c (w%ₘ c) = AdjoinRoot.mk c w := by
    have E := congrArg (AdjoinRoot.mk c) (modByMonic_add_div w c)
    simpa only [map_add,map_mul,AdjoinRoot.mk_self,zero_mul,add_zero] using E
  rw [←mw,phaseR,phase_mk hc,Part42c.primeSign,Part42b.frequencyWord,one_mul,pow_one,
    word_coefficient hc hm (Part32a.modByMonic_mem_degreeLTK hc w)]

end SuperPolyChar2.Part54CStripRectanglePhase
#print axioms SuperPolyChar2.Part54CStripRectanglePhase.phase_top
