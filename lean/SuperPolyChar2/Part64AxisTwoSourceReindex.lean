
import SuperPolyChar2.Part64AxisTwoFixedMReindex

/-! Actual finite source reindexing for Orientation 2. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK
set_option maxHeartbeats 700000

omit [Fintype K] [CharP K 2] in
private theorem axisTwo_div_exact {D F : K[X]} (dm : D.Monic) (df : D∣F) :
    D*(F/ₘ D)=F := by
  have hh := modByMonic_add_div F D
  rwa [(modByMonic_eq_zero_iff_dvd dm).mpr df,zero_add] at hh

omit [Fintype K] [CharP K 2] in
private theorem axisTwo_div_monic {D F : K[X]} (dm : D.Monic) (fm : F.Monic) (df : D∣F) :
    (F/ₘ D).Monic :=
  dm.of_mul_monic_left ((axisTwo_div_exact dm df).symm ▸ fm)

omit [CharP K 2] in
def axisTwoBRows (M D H : K[X]) (b : ℕ) : Finset (MonicDegK K b) :=
  univ.filter fun B => D∣M*B.val+H ∧ (M*B.val).nextCoeff=H.nextCoeff+1

/-- The asymmetric map has no multiplicity or deleted degree edge. -/
theorem axisTwo_A_B_reindex {H : K[X]} {N e d : ℕ}
    (Mh : H.Monic) (Hn : H.natDegree=N+1)
    (D : MonicDegK K d) (M : MonicDegK K e) (hde : d+e ≤ N)
    {V : Type*} [AddCommMonoid V] (f : K[X]→K[X]→V) :
      (∑ B∈axisTwoBRows M.val D.val H (N+1-e),f ((M.val*B.val+H)/ₘ D.val) B.val) =
        ∑ A∈axisTwoARows M.val D.val H (N-d),f A.val ((D.val*A.val+H)/ₘ M.val) := by
  let bf (B : MonicDegK K (N+1-e)) := (M.val*B.val+H)/ₘ D.val
  let af (A : MonicDegK K (N-d)) := (D.val*A.val+H)/ₘ M.val
  have bm (B : MonicDegK K (N+1-e)) : (M.val*B.val).Monic := M.property.1.mul B.property.1
  have bd (B : MonicDegK K (N+1-e)) : (M.val*B.val).natDegree=N+1 := by
    rw [M.property.1.natDegree_mul B.property.1,M.property.2,B.property.2]
    omega
  have am (A : MonicDegK K (N-d)) : (D.val*A.val).Monic := D.property.1.mul A.property.1
  have ad (A : MonicDegK K (N-d)) : (D.val*A.val).natDegree=N := by
    rw [D.property.1.natDegree_mul A.property.1,D.property.2,A.property.2]
    omega
  have A0 (B : MonicDegK K (N+1-e)) (hg : B∈axisTwoBRows M.val D.val H (N+1-e)) :
      (bf B).Monic ∧ (bf B).natDegree=N-d ∧ D.val*bf B=M.val*B.val+H := by
    obtain ⟨dv,tr⟩ := (mem_filter.mp hg).2
    obtain ⟨m,dg⟩ := (axisTwo_add_profile (bm B) Mh (bd B) Hn).mp tr
    exact ⟨axisTwo_div_monic D.property.1 m dv,
      (natDegree_divByMonic _ D.property.1).trans (by rw [dg,D.property.2]),
      axisTwo_div_exact D.property.1 dv⟩
  have B0 (A : MonicDegK K (N-d)) (hg : A∈axisTwoARows M.val D.val H (N-d)) :
      (af A).Monic ∧ (af A).natDegree=N+1-e ∧ M.val*af A=D.val*A.val+H := by
    have lower : (D.val*A.val).degree < H.degree := by
      rw [degree_eq_natDegree (am A).ne_zero,degree_eq_natDegree Mh.ne_zero,ad A,Hn]
      exact_mod_cast (show N < N+1 by omega)
    have m := Mh.add_of_right lower
    have g : (D.val*A.val+H).natDegree=N+1 :=
      (natDegree_add_eq_right_of_degree_lt lower).trans Hn
    have dv := (mem_filter.mp hg).2
    exact ⟨axisTwo_div_monic M.property.1 m dv,
      (natDegree_divByMonic _ M.property.1).trans (by rw [g,M.property.2]),
      axisTwo_div_exact M.property.1 dv⟩
  let Aof (B : MonicDegK K (N+1-e)) (hg : B∈axisTwoBRows M.val D.val H (N+1-e)) :
      MonicDegK K (N-d) := ⟨bf B,(A0 B hg).1,(A0 B hg).2.1⟩
  let Bof (A : MonicDegK K (N-d)) (hg : A∈axisTwoARows M.val D.val H (N-d)) :
      MonicDegK K (N+1-e) := ⟨af A,(B0 A hg).1,(B0 A hg).2.1⟩
  have mA (B : MonicDegK K (N+1-e)) (hB : B∈axisTwoBRows M.val D.val H (N+1-e)) :
      Aof B hB∈axisTwoARows M.val D.val H (N-d) := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change M.val∣D.val*bf B+H
    rw [(A0 B hB).2.2,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    exact dvd_mul_right ..
  have mB (A : MonicDegK K (N-d)) (hA : A∈axisTwoARows M.val D.val H (N-d)) :
      Bof A hA∈axisTwoBRows M.val D.val H (N+1-e) := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · change D.val∣M.val*af A+H
      rw [(B0 A hA).2.2,add_assoc,CharTwo.add_self_eq_zero,add_zero]
      exact dvd_mul_right ..
    · have eq := (axisTwo_add_profile (bm (Bof A hA)) Mh (bd (Bof A hA)) Hn).mpr
      apply eq
      change (M.val*af A+H).Monic ∧ (M.val*af A+H).natDegree=N
      rw [(B0 A hA).2.2,add_assoc,CharTwo.add_self_eq_zero,add_zero]
      exact ⟨am A,ad A⟩
  have fe (B : MonicDegK K (N+1-e)) (hB : B∈axisTwoBRows M.val D.val H (N+1-e)) :
      af (Aof B hB)=B.val := by
    unfold af
    change (D.val*(bf B)+H)/ₘ M.val=B.val
    rw [(A0 B hB).2.2,add_assoc,CharTwo.add_self_eq_zero,add_zero,
      mul_divByMonic_cancel_left _ M.property.1]
  have ge (A : MonicDegK K (N-d)) (hA : A∈axisTwoARows M.val D.val H (N-d)) :
      bf (Bof A hA)=A.val := by
    unfold bf
    change (M.val*(af A)+H)/ₘ D.val=A.val
    rw [(B0 A hA).2.2,add_assoc,CharTwo.add_self_eq_zero,add_zero,
      mul_divByMonic_cancel_left _ D.property.1]
  refine sum_bij' Aof Bof mA mB (fun B hB => Subtype.ext (fe B hB))
    (fun A hA => Subtype.ext (ge A hA)) ?_
  intro B hB
  change f (bf B) B.val=f (bf B) (af (Aof B hB))
  rw [fe B hB]

end
end SuperPolyChar2.Part64
#print axioms SuperPolyChar2.Part64.axisTwo_A_B_reindex
