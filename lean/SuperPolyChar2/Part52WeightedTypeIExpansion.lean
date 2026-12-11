import SuperPolyChar2.Part52JointUnmarkedTypeI

/-! # Exact expansion of the two weights in the Type I rows -/
namespace SuperPolyChar2.Part52WeightedTypeIExpansion
open Polynomial Finset Char2Chowla.Part27a1 Part46f Part47a
open Part52JointUnmarkedTypeI
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

noncomputable def divisorWeight (S : Finset K[X]) (w : K[X]→ℝ) (F : K[X]) : ℝ :=
  ∑ d∈S,if d∣F then w d else 0

theorem unmarked_expansion (n : ℕ) (h : K[X]) (S T : Finset K[X])
    (u v : K[X]→ℝ) (f : K[X]→ℤ) :
    (∑ F∈monics K n,divisorWeight S u (F-h)*divisorWeight T v F*(f F:ℝ)) =
      ∑ d∈S,∑ c∈T,(u d*v c)*(jointRow f n d c h:ℝ) := by
  have hpoint (F : K[X]) :
      divisorWeight S u (F-h)*divisorWeight T v F*(f F:ℝ) =
        ∑ d∈S,∑ c∈T,(u d*v c)*(if d∣F-h ∧ c∣F then (f F:ℝ) else 0) := by
    unfold divisorWeight
    simp only [sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro c _
    by_cases x : d∣F-h <;> by_cases y : c∣F <;> simp [x,y]
  simp_rw [hpoint]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  unfold jointRow
  rw [Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro F _
  split_ifs <;> simp

private theorem progression_monics (n : ℕ) (m h : K[X]) (f : K[X]→ℤ) :
    progressionSum n m h f =
      ∑ F∈monics K n,if m∣F-h then f F else 0 := by
  unfold monics progressionSum
  rw [sum_image Subtype.val_injective.injOn,←sum_filter]
  exact (sum_subtype _ (p:=fun F : MonicDegK K n => m∣F.1-h) (by intro F; simp)
    (fun F => f F.1)).symm

/-- The two weight polynomials expand simultaneously inside the
marked sum; the marked prime and d give the modulus P*d. -/
theorem marked_expansion (n : ℕ) (P h : K[X]) (S T : Finset K[X])
    (u v : K[X]→ℝ) (f : K[X]→ℤ) (cop : ∀ d∈S, IsCoprime P d) :
    (∑ F∈monics K n, if P∣F-h then
      divisorWeight S u (F-h)*divisorWeight T v F*(f F:ℝ) else 0) =
      ∑ d∈S,∑ c∈T,(u d*v c)*
        (progressionSum n (P*d) h (fun F => if c∣F then f F else 0):ℝ) := by
  have hpoint (F : K[X]) :
      (if P∣F-h then divisorWeight S u (F-h)*divisorWeight T v F*(f F:ℝ) else 0) =
        ∑ d∈S,∑ c∈T,(u d*v c)*(if (P*d)∣F-h ∧ c∣F then (f F:ℝ) else 0) := by
    by_cases hp : P∣F-h
    · rw [ite_eq_left hp]
      unfold divisorWeight
      simp only [sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      have hpd : (P*d)∣F-h ↔ d∣F-h :=
        ⟨fun H => (dvd_mul_left d P).trans H,fun H => (cop d hd).mul_dvd hp H⟩
      apply sum_congr rfl
      intro c _
      by_cases x : d∣F-h <;> by_cases y : c∣F <;> simp [x,y,hpd]
    · rw [ite_eq_right hp]
      symm
      apply sum_eq_zero
      intro d _
      apply sum_eq_zero
      intro c _
      have no : ¬ (P*d)∣F-h := fun H => hp ((dvd_mul_right P d).trans H)
      simp [no]
  simp_rw [hpoint]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [progression_monics,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro F _
  by_cases x : (P*d)∣F-h <;> by_cases y : c∣F <;> simp [x,y]

end SuperPolyChar2.Part52WeightedTypeIExpansion
#print axioms SuperPolyChar2.Part52WeightedTypeIExpansion.marked_expansion
