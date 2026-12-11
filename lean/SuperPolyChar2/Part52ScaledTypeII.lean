import SuperPolyChar2.Part52TypeIICharacter
import SuperPolyChar2.Part52WeightedTypeIExpansion

/-! # Type II with an arbitrary finite output sieve, including square moduli -/
namespace SuperPolyChar2.Part52ScaledTypeII
open Polynomial Finset Part39s Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part52WeightedTypeIExpansion Part52TypeIICharacter
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

private theorem avg_mul {ι : Type*} [Fintype ι] (a : ℂ) (f : ι→ℂ) :
    complexAvg (fun x => a*f x)=a*complexAvg f := by
  simp only [complexAvg,←mul_sum,mul_div_assoc]

private theorem avg_finsum {ι J : Type*} [Fintype ι] (S : Finset J) (f : J→ι→ℂ) :
    complexAvg (fun x => ∑ j∈S,f j x)=∑ j∈S,complexAvg (f j) := by
  unfold complexAvg
  rw [sum_comm,sum_div]

noncomputable def sieveBilinear (f : K[X]→ℤ) (h : K[X])
    (A B : ℕ) (α β : K[X]→ℂ) (S : Finset K[X]) (v : K[X]→ℝ) : ℂ :=
  complexAvg (fun a : MonicDegK K A => α a.1*complexAvg (fun b : MonicDegK K B =>
    β b.1*((f (b.1*a.1+h):ℝ):ℂ)*(divisorWeight S v (b.1*a.1+h):ℂ)))

/-- The same fixed-shift Type II norm bound is valid term by term,
without a squarefreeness hypothesis on the output divisors. -/
theorem sieveBilinear_le (f : K[X]→ℤ) (h : K[X]) (A B : ℕ)
    (α β : K[X]→ℂ) (S : Finset K[X]) (v : K[X]→ℝ)
    (ha : ∀ P, ‖α P‖≤1) (hb : ∀ P, ‖β P‖≤1)
    (support : ∀ c∈S,c.Monic ∧ IsCoprime (-h) c ∧ |v c|≤1) {t : ℝ}
    (bound : ∀ α' β' : K[X]→ℂ, (∀ P, ‖α' P‖≤1) → (∀ P, ‖β' P‖≤1) →
      ‖Part40d.weightedShift f h A B α' β'‖≤t) :
    ‖sieveBilinear f h A B α β S v‖≤(S.card:ℝ)*t := by
  let G (c : K[X]) := restrictedShift (m:=c) f h A B α β
  have ex (F : K[X]) : (divisorWeight S v F:ℂ) =
      ∑ c∈S,(v c:ℂ)*(if c∣F then 1 else 0) := by
    unfold divisorWeight
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro c _
    by_cases z : c∣F <;> simp [z]
  have eq : sieveBilinear f h A B α β S v = ∑ c∈S,(v c:ℂ)*G c := by
    unfold sieveBilinear G restrictedShift
    simp_rw [←avg_mul,←avg_finsum]
    apply congrArg complexAvg
    funext a
    apply congrArg complexAvg
    funext b
    rw [ex,mul_sum,mul_sum]
    apply sum_congr rfl
    intro c _
    ring
  rw [eq]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _c∈S,t := by
      apply sum_le_sum
      intro c hc
      obtain ⟨cm,hh,hw⟩ := support c hc
      let := Part46l4.residueFintype cm
      let := Fintype.ofFinite (MulChar (AdjoinRoot c) ℂ)
      have H : ‖G c‖≤t := restrictedShift_le f hh A B α β ha hb bound
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans H
    _ = _ := by simp [nsmul_eq_mul]

end SuperPolyChar2.Part52ScaledTypeII
#print axioms SuperPolyChar2.Part52ScaledTypeII.sieveBilinear_le
