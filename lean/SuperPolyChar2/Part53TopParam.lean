import SuperPolyChar2.Part53HayesUnits

/-! # Exact parametrization of the monic layer with prescribed top digits -/
namespace SuperPolyChar2.Part53TopParam
open Polynomial Part53HayesUnits

noncomputable section
variable {K : Type*} [Field K]

/-- The translated free coefficient space gives all monics of degree n
with a prescribed reversal in the truncated ring. -/
theorem top_equiv {n k : ℕ} (kn : k≤n) (U : K[X])
    (Uk : U.natDegree≤k) (Uone : U.coeff 0=1) (P : K[X]) :
    P.Monic ∧ P.natDegree=n ∧
      AdjoinRoot.mk (powerMod (K:=K) k) P.reverse =
        AdjoinRoot.mk (powerMod (K:=K) k) U ↔
      ∃ H : K[X], (∀ j, n-k≤j → H.coeff j=0) ∧ P=U.reflect n+H := by
  have frontdeg : (U.reflect n).natDegree≤n :=
    natDegree_reflect_le.trans (max_le le_rfl (Uk.trans kn))
  have frontc : (U.reflect n).coeff n=1 := by
    rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self,Uone]
  constructor
  · rintro ⟨_,pn,eq⟩
    refine ⟨P-U.reflect n,?_,by ring⟩
    intro j hj
    rw [coeff_sub]
    by_cases jn : j≤n
    · let i := n-j
      have ik : i<k+1 := by dsimp [i]; omega
      have d : powerMod (K:=K) k∣P.reverse-U := by
        apply AdjoinRoot.mk_eq_zero.mp
        rw [map_sub,eq,sub_self]
      have c := X_pow_dvd_iff.mp d i ik
      rw [coeff_sub,coeff_reverse,pn,revAt_le (by dsimp [i]; omega : i≤n),
        show n-i=j by dsimp [i]; omega] at c
      rwa [coeff_reflect,revAt_le jn]
    · have lt : n<j := not_le.mp jn
      rw [coeff_eq_zero_of_natDegree_lt (pn.symm ▸ lt),
        coeff_eq_zero_of_natDegree_lt (frontdeg.trans_lt lt),sub_zero]
  · rintro ⟨H,hl,rfl⟩
    let Q := U.reflect n+H
    have Hn : H.natDegree≤n := natDegree_le_iff_coeff_eq_zero.mpr
      (fun i hi => hl _ (by omega))
    have Qn : Q.natDegree≤n := (natDegree_add_le _ _).trans (max_le frontdeg Hn)
    have Qc : Q.coeff n=1 := by
      change (U.reflect n+H).coeff n=1
      rw [coeff_add,frontc,hl _ (Nat.sub_le _ _),add_zero]
    have Qm : Q.Monic := monic_of_natDegree_le_of_coeff_eq_one n Qn Qc
    have Qnd : Q.natDegree=n := Qn.antisymm (le_natDegree_of_ne_zero (by rw [Qc]; exact one_ne_zero))
    refine ⟨Qm,Qnd,?_⟩
    have hd : X^(k+1)∣H.reflect n := by
      apply X_pow_dvd_iff.mpr
      intro j hj
      rw [coeff_reflect,revAt_le (by omega : j≤n)]
      exact hl _ (by omega)
    have hz : AdjoinRoot.mk (powerMod (K:=K) k) (H.reflect n)=0 :=
      AdjoinRoot.mk_eq_zero.mpr hd
    change AdjoinRoot.mk (powerMod (K:=K) k) Q.reverse=_
    rw [reverse,Qnd]
    change AdjoinRoot.mk (powerMod (K:=K) k) ((U.reflect n+H).reflect n)=_
    rw [reflect_add,reflect_reflect,map_add,hz,add_zero]

end
end SuperPolyChar2.Part53TopParam
#print axioms SuperPolyChar2.Part53TopParam.top_equiv

