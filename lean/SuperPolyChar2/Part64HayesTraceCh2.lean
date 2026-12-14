import SuperPolyChar2.Part64HayesTraceAP
import SuperPolyChar2.Part64TraceReflection

/-! Feed the true short-interval progression estimate into the unequal
Ch2 sum, still on the actual shorter box with the actual coprime gate. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1
open Part46f Part46h1 Part46l5 Part47e Part53AdditiveVaughanArithmetic
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
private theorem reflected_coprime {H F : K[X]} :
    IsCoprime H (F+H) ↔ IsCoprime H F := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a+b,b,by linear_combination h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a-b,b,by linear_combination h⟩

/-- D divides the degree-(n-1) short polynomial: equivalent to the
actual reflected residue class H on the fixed next-coefficient layer. -/
theorem trace_ch2_reflected_AP {n : ℕ} (hn : 0<n) {H D : K[X]} (hH : H.Monic)
    (dH : H.natDegree=n) (hD : D.Monic) (hc : IsCoprime D H) :
    |(∑ F∈monics K (n-1), if IsCoprime H F ∧ D∣F then (mangoldt (F+H):ℝ) else 0) -
      (qK K:ℝ)^(n-1)/(residueUnitCount D:ℝ)| ≤
      (D.natDegree:ℝ)*(Real.sqrt (qK K))^n + H.natDegree := by
  let f (G : K[X]) : ℝ := if IsCoprime H G ∧ D∣G-H then (mangoldt G:ℝ) else 0
  have eq :
      (∑ F∈monics K (n-1), if IsCoprime H F ∧ D∣F then (mangoldt (F+H):ℝ) else 0) =
      ∑ F∈monics K (n-1), f (F+H) := by
    apply sum_congr rfl
    intro F _
    unfold f
    rw [reflected_coprime, add_sub_cancel_right]
  rw [eq, trace_reflect_add_sum hn hH dH f]
  exact trace_mangoldt_AP_gated hH.ne_zero hD hc.symm hn (coeffTrace H-1)

omit [CharP K 2] in
/-- Complementary Ch2 rows with nonreduced finite residue contribute
zero pointwise, not an additional progression error. -/
theorem trace_ch2_reflected_nonunit {n : ℕ} {H D : K[X]} (hc : ¬ IsCoprime D H) :
    (∑ F∈monics K (n-1), if IsCoprime H F ∧ D∣F then (mangoldt (F+H):ℝ) else 0) = 0 := by
  apply sum_eq_zero
  intro F _
  rw [ite_eq_right]
  exact fun h => hc (h.1.of_isCoprime_of_dvd_right h.2).symm

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.trace_ch2_reflected_AP
#print axioms SuperPolyChar2.Part64.trace_ch2_reflected_nonunit
