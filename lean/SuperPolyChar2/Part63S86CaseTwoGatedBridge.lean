import SuperPolyChar2.Part63S86CaseTwoAsymptotic

/-! The signed heavy-smooth term in Part63's actual normalization.
This triangle bridge only changes absolute to signed, and restores
both factors n; no additional analytic input. -/
namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

def heavyActualCollar (δ : ℝ) (n : ℕ) (F : K[X]) : ℝ :=
  if (2:ℝ)/5*n < ((smoothPart (δ*n) F).natDegree:ℝ) then
    movingSmoothCollar n (s86SmoothDegreeWeight (1/δ) n) F else 0

def fixedGammaUnnormalized (n : ℕ) (F : K[X]) : ℝ := (n:ℝ)*fixedGamma n F

theorem signed_gated_caseTwo_le {n : ℕ} (hn : 0<n) {h : K[X]}
    (ha : MovingPrimePower.Admissible n h) (δ : ℝ) :
    |movingGatedBracket n h (heavyActualCollar δ n) (fixedGammaUnnormalized n)| /
      s86MovingScale n h ≤ caseTwoContribution δ n h / movingSingular h := by
  have n0 : 0<(n:ℝ) := by exact_mod_cast hn
  have S0 : 0<movingSingular h := (by norm_num : (0:ℝ)<1/9).trans_le (movingSingular_ge_ninth ha.2.2)
  let T (F : MonicDegK K n) :=
    if IsCoprime h F.val ∧ (2:ℝ)/5*n < ((smoothPart (δ*n) F.val).natDegree:ℝ) then
      |movingSmoothCollar n (s86SmoothDegreeWeight (1/δ) n) F.val/(n:ℝ)| *
        |fixedGamma n (F.val+h)| else 0
  have sumT (F : MonicDegK K n) :
      |if IsCoprime h F.val then
          heavyActualCollar δ n F.val * fixedGammaUnnormalized n (F.val+h) else 0|
      = (n:ℝ)^2*T F := by
    unfold heavyActualCollar fixedGammaUnnormalized T
    by_cases hg : IsCoprime h F.val <;> by_cases hHeavy : (2:ℝ)/5*n < ((smoothPart (δ*n) F.val).natDegree:ℝ)
    all_goals simp [hg,hHeavy,abs_mul,abs_div,abs_of_pos n0]
    field_simp
  rw [movingGatedBracket,s86MovingScale]
  apply (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (mul_nonneg (by positivity) S0.le)).trans_eq
  simp_rw [sumT,←mul_sum]
  unfold caseTwoContribution T
  ring

theorem s86_caseTwo_signed_uniform :
    ∃ C : ℝ, 0<C ∧ ∀ (δ : ℝ), 0<δ → δ≤1 →
     ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
      |movingGatedBracket n h (heavyActualCollar δ n) (fixedGammaUnnormalized n)| /
        s86MovingScale n h ≤ C*Real.exp (-(3:ℝ)/(100*δ)) := by
  obtain ⟨C,hC,H⟩ := s86_caseTwo_uniform (K:=K)
  refine ⟨C,hC,?_⟩
  intro δ δ0 δ1
  filter_upwards [H δ δ0 δ1,eventually_ge_atTop (1:ℕ)] with n hN hn
  exact fun h hh => (signed_gated_caseTwo_le hn hh δ).trans (hN h hh)

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.s86_caseTwo_signed_uniform
