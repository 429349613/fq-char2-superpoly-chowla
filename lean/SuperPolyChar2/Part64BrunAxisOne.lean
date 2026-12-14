
import SuperPolyChar2.Part64BrunReindex
import SuperPolyChar2.Part64AxisOneSource

/-! Exact A-anchored source for the second and third Brun routes. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part36b1b Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] {n d e : ℕ} {H : K[X]}

private theorem gb_brun_axisOne_reindex (hd : d ≤ n-1)
    (f : K[X] → K[X] → ℂ) (D : MonicDegK K d) :
    (∑ F : MonicDegK K (n-1), if D.val ∣ F.val then f (F.val /ₘ D.val) F.val else 0) =
      ∑ A : MonicDegK K (n-1-d), f A.val (D.val*A.val) := by
  rw [←sum_filter]
  symm
  apply sum_bij (fun A _ => (⟨D.val*A.val,D.property.1.mul A.property.1,
    by rw [D.property.1.natDegree_mul A.property.1,D.property.2,A.property.2]; omega⟩ :
      MonicDegK K (n-1)))
  · intro A _
    exact mem_filter.mpr ⟨mem_univ _,dvd_mul_right ..⟩
  · intro A _ B _ hAB
    exact Subtype.ext (mul_left_cancel₀ D.property.1.ne_zero (congrArg Subtype.val hAB))
  · intro F hF
    obtain ⟨hm,hq,hdeg⟩ := compactBrun_quotient F.property.1 D.property.1 (mem_filter.mp hF).2
    rw [D.property.2,F.property.2] at hdeg
    exact ⟨⟨_,hm,by omega⟩,mem_univ _,Subtype.ext hq⟩
  · intro A _
    dsimp only
    rw [mul_divByMonic_cancel_left _ D.property.1]

set_option maxHeartbeats 800000 in
/-- Exact A-anchored bracket identity, no reflection of the input shift. -/
theorem goldbach_brun_axisOne (hd : d ≤ n-1) (α β γ κ : K[X] → ℝ) :
    ((goldbachGatedBracket n H (compactBrunRow d β α)
      (compactBrunRow e γ (fun B => compactBrunMu B*κ B))) : ℂ) =
      axisOneSourceSum n H d e (fun A => (α A:ℂ)) (fun D => (β D:ℂ))
        (fun M B => (γ M:ℂ)*(κ B:ℂ)) := by
  let w := compactBrunRow e γ (fun B => compactBrunMu B*κ B)
  let g (D A F : K[X]) : ℂ :=
    ((if IsCoprime H F then β D*α A*w (F+H) else 0 : ℝ) : ℂ)
  have key (F : MonicDegK K (n-1)) :
      ((if IsCoprime H F.val then compactBrunRow d β α F.val*w (F.val+H) else 0 : ℝ) : ℂ) =
      ∑ D : MonicDegK K d, if D.val∣F.val then g D.val (F.val /ₘ D.val) F.val else 0 := by
    rw [compactBrunRow_univ d]
    by_cases hc : IsCoprime H F.val
    · rw [ite_eq_left hc,sum_mul,Complex.ofReal_sum]
      refine sum_congr rfl fun D _ => ?_
      by_cases hh : D.val∣F.val <;> simp [hc,hh,g]
    · simp [hc,g]
  rw [goldbachGatedBracket,movingGatedBracket,Complex.ofReal_sum,axisOneSourceSum]
  change (∑ F : MonicDegK K (n-1), ((if IsCoprime H F.val then
    compactBrunRow d β α F.val * w (F.val+H) else 0 : ℝ) : ℂ)) = _
  simp_rw [key]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [gb_brun_axisOne_reindex hd (g D.val) D]
  refine sum_congr rfl fun A _ => ?_
  have hh (M : K[X]) (hM : M ∈ compactBrunDivs e (D.val*A.val+H)) :
      IsCoprime H (D.val*A.val) ↔ (IsCoprime D.val M ∧ IsCoprime (D.val*M) H) ∧
        IsCoprime H A.val := by
    simpa only [mul_divByMonic_cancel_left _ D.property.1] using
      compactBrun_crt_gate (D.property.1.mul A.property.1) D.property.1 (dvd_mul_right ..)
        (mem_compactBrunDivs.mp hM).2.2
  rw [sum_filter]
  by_cases hA : IsCoprime H (D.val*A.val)
  · simp only [g,hA,ite_true,w,compactBrunRow,mul_sum,Complex.ofReal_sum]
    refine sum_congr rfl fun M hM => ?_
    have hs := (hh M hM).mp hA
    rw [ite_eq_left hs.1,ite_eq_left hs.2]
    simp only [Complex.ofReal_mul,compactBrunMu,Complex.ofReal_intCast]
    ring
  · simp only [g,hA,ite_false,Complex.ofReal_zero]
    symm
    apply sum_eq_zero
    intro M hM
    by_cases hp : IsCoprime D.val M ∧ IsCoprime (D.val*M) H
    · rw [ite_eq_left hp,ite_eq_right (fun hb => hA ((hh M hM).mpr ⟨hp,hb⟩))]
    · exact ite_eq_right hp

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.gb_brun_axisOne_reindex
#print axioms SuperPolyChar2.Part64.goldbach_brun_axisOne
