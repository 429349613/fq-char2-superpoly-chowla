import SuperPolyChar2.Part64BrunReindex
import SuperPolyChar2.Part64AxisTwoAlgebra

/-!
# Exact transport of Brun brackets to the two long axes

In Orientation 2 the set of B is cut by the trace gate before any
reindexing. This gate is what makes MB+H a degree-(n−1) monic.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part36b1b Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section
attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {n d e y z R k : ℕ} {H : K[X]} {I : Finset K[X]}

/-- Reverse the real CRT incidence layer through the exact trace class,
rather than treating the long row as an unrestricted monic layer. -/
private theorem gb_brun_axisTwo_reindex (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (he : e ≤ n) (D : MonicDegK K d) (M : MonicDegK K e)
    (w : K[X] → K[X] → ℂ) :
    (∑ F ∈ compactCRTLayer (n-1) D.val M.val H,w (F.val /ₘ D.val) ((F.val+H)/ₘ M.val)) =
      ∑ B : MonicDegK K (n-e),
        if D.val ∣ M.val*B.val+H ∧ (M.val*B.val).nextCoeff=H.nextCoeff+1 then
          w ((M.val*B.val+H)/ₘ D.val) B.val else 0 := by
  rw [←sum_filter]
  symm
  have hN : n-1+1=n := by omega
  have hprod (B : MonicDegK K (n-e)) : (M.val*B.val).natDegree = n := by
    rw [M.property.1.natDegree_mul B.property.1,M.property.2,B.property.2]
    omega
  let fb (B : MonicDegK K (n-e)) (hB : B ∈ ((univ : Finset (MonicDegK K (n-e))).filter
      (fun B => D.val ∣ M.val*B.val+H ∧ (M.val*B.val).nextCoeff=H.nextCoeff+1))) :
      MonicDegK K (n-1) := ⟨M.val*B.val+H,
    (axisTwo_add_profile (M.property.1.mul B.property.1) hm
      ((hprod B).trans hN.symm) (hH.trans hN.symm)).mp (mem_filter.mp hB).2.2⟩
  apply sum_bij fb
  · intro B hB
    apply mem_compactCRTLayer.mpr
    refine ⟨(mem_filter.mp hB).2.1,?_⟩
    change M.val ∣ (M.val*B.val+H)+H
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
    exact dvd_mul_right ..
  · intro B hB C hC heq
    exact Subtype.ext (mul_left_cancel₀ M.property.1.ne_zero
      (add_right_cancel (congrArg Subtype.val heq)))
  · intro F hF
    obtain ⟨hfd,hfm⟩ := mem_compactCRTLayer.mp hF
    obtain ⟨hgm,hgd⟩ := brun_short_complement hn hm hH F
    obtain ⟨hb,hbq,hbdeg⟩ := compactBrun_quotient hgm M.property.1 hfm
    let B : MonicDegK K (n-e) := ⟨_,hb,by rw [M.property.2,hgd] at hbdeg; omega⟩
    have heq : M.val*B.val+H = F.val := by
      dsimp only [B]
      rw [hbq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have ht := (axisTwo_add_profile (M.property.1.mul B.property.1) hm
      ((hprod B).trans hN.symm) (hH.trans hN.symm)).mpr
        (show (M.val*B.val+H).Monic ∧ (M.val*B.val+H).natDegree=n-1 from heq ▸ F.property)
    exact ⟨B,mem_filter.mpr ⟨mem_univ _,heq ▸ hfd,ht⟩,Subtype.ext heq⟩
  · intro B hB
    change w _ B.val = w _ (((M.val*B.val+H)+H)/ₘ M.val)
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_divByMonic_cancel_left _ M.property.1]

set_option maxHeartbeats 900000 in
/-- Exact B-anchored bracket identity, retaining the original gate through
the trace and finite CRT reparametrization. -/
theorem goldbach_brun_axisTwo (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (he : e ≤ n) (α β γ κ : K[X] → ℝ) :
    ((goldbachGatedBracket n H (compactBrunRow d γ (fun A => compactBrunMu A*κ A))
      (compactBrunRow e β α)) : ℂ) =
      axisTwoSourceSum n H d e (fun B => (α B:ℂ)) (fun M => (β M:ℂ))
        (fun D A => (γ D:ℂ)*(κ A:ℂ)) := by
  rw [goldbachGatedBracket,compactBrun_bracket_CRT,axisTwoSourceSum]
  simp only [Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun M _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun D _ => ?_
  let f (A B : K[X]) : ℂ :=
    (if IsCoprime H A then
      ((γ D.val*(compactBrunMu A*κ A)*(β M.val*α B):ℝ):ℂ) else 0)
  by_cases hc : IsCoprime D.val M.val ∧ IsCoprime (D.val*M.val) H
  · have key (F : MonicDegK K (n-1)) :
        ((if IsCoprime H (F.val /ₘ D.val) then
          γ D.val*(compactBrunMu (F.val /ₘ D.val)*κ (F.val /ₘ D.val))*
            (β M.val*α ((F.val+H)/ₘ M.val)) else 0:ℝ):ℂ) =
          f (F.val /ₘ D.val) ((F.val+H)/ₘ M.val) := by
      by_cases h : IsCoprime H (F.val /ₘ D.val) <;> simp [f,h]
    rw [ite_eq_left hc,Complex.ofReal_sum]
    simp only [key]
    rw [gb_brun_axisTwo_reindex hn hm hH he D M f,mul_sum]
    refine sum_congr rfl fun B _ => ?_
    by_cases hd : D.val ∣ M.val*B.val+H
    · by_cases ht : (M.val*B.val).nextCoeff = H.nextCoeff+1
      · have hprod := M.property.1.mul B.property.1
        have hbd : (M.val*B.val).natDegree=n-1+1 := by
          rw [M.property.1.natDegree_mul B.property.1,M.property.2,B.property.2]; omega
        have hf := (axisTwo_add_profile hprod hm hbd (by omega : H.natDegree=n-1+1)).mp ht
        obtain ⟨_,hqa,_⟩ := compactBrun_quotient hf.1 D.property.1 hd
        have hab : M.val*B.val = D.val*((M.val*B.val+H)/ₘ D.val)+H := by
          rw [hqa,add_assoc,CharTwo.add_self_eq_zero,add_zero]
        have hg : IsCoprime H ((M.val*B.val+H)/ₘ D.val) ↔ IsCoprime B.val H :=
          isCoprime_comm.trans (axisTwo_gate_iff hab hc.2)
        by_cases hh : IsCoprime B.val H
        · simp only [f,hd,ht,hc.1.symm,hc.2,and_true,ite_true,hh,hg,
            Complex.ofReal_mul,compactBrunMu,Complex.ofReal_intCast]
          ring
        · simp [f,hd,ht,hh,hg]
      · simp [ht]
    · simp [hd]
  · rw [ite_eq_right hc,Complex.ofReal_zero,mul_sum]
    symm
    apply sum_eq_zero
    intro B _
    rw [ite_eq_right (fun h => hc ⟨h.1.symm,h.2.1⟩),mul_zero]

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.gb_brun_axisTwo_reindex
#print axioms SuperPolyChar2.Part64.goldbach_brun_axisTwo
