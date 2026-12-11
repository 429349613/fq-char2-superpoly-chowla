import SuperPolyChar2.Part52ConcreteJointGap

/-! # Prime marks preserve the joint truncation scale -/
namespace SuperPolyChar2.Part52JointMarkBudget
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- In the linear range of prime marks, summing a uniform cofactor
bound costs an absolute constant, not the number of possible degrees. -/
theorem marked_budget (n b y : ℕ) (bpos : 0<b) (hb : n≤4*b) (hy : y≤n)
    (C : ℝ) (C0 : 0≤C) (row : ℕ → K[X] → ℝ)
    (hr : ∀ D∈Icc b y, ∀ P∈monicIrredFinsetK K D,
      |row D P|≤(qK K:ℝ)^(n-D)*C) :
    |∑ D∈Icc b y,∑ P∈monicIrredFinsetK K D,row D P| ≤ 4*((qK K:ℝ)^n*C) := by
  let Q : ℝ := qK K
  have Qp : 0<Q := qK_cast_pos
  have bp : (0:ℝ)<b := by exact_mod_cast bpos
  have bn : (n:ℝ)≤4*(b:ℝ) := by exact_mod_cast hb
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ D∈Icc b y,∑ P∈monicIrredFinsetK K D,Q^(n-D)*C :=
      sum_le_sum fun D hD => (abs_sum_le_sum_abs _ _).trans (sum_le_sum (hr D hD))
    _ ≤ ∑ _D∈Icc b y,(Q^n*C)/(b:ℝ) := by
      apply sum_le_sum
      intro D hD
      have DB := (mem_Icc.mp hD).1
      have DN := (mem_Icc.mp hD).2.trans hy
      have DP : 0<D := bpos.trans_le DB
      have DB' : (b:ℝ)≤D := by exact_mod_cast DB
      have I : (D:ℝ)*(Iq K D:ℝ)≤Q^D := by
        dsimp [Q]; exact_mod_cast Iq_upper_bound (K:=K) DP
      have h : (b:ℝ)*(Iq K D:ℝ)≤Q^D :=
        (mul_le_mul_of_nonneg_right DB' (by positivity)).trans I
      simp only [sum_const,nsmul_eq_mul]
      change (Iq K D:ℝ)*(Q^(n-D)*C)≤_
      apply (le_div_iff₀ bp).mpr
      calc
        _ = ((b:ℝ)*(Iq K D:ℝ))*(Q^(n-D)*C) := by ring
        _ ≤ Q^D*(Q^(n-D)*C) := mul_le_mul_of_nonneg_right h (by positivity)
        _ = Q^n*C := by rw [←mul_assoc,←pow_add,Nat.add_sub_of_le DN]
    _ = ((Icc b y).card:ℝ)*((Q^n*C)/(b:ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ 4*(Q^n*C) := by
      have card : (Icc b y).card≤n := by rw [Nat.card_Icc]; omega
      have card' : ((Icc b y).card:ℝ)≤n := by exact_mod_cast card
      apply (le_of_mul_le_mul_right _ bp)
      rw [mul_assoc,div_mul_cancel₀ _ bp.ne']
      nlinarith only [mul_le_mul_of_nonneg_right (card'.trans bn)
        (show 0≤Q^n*C by positivity)]

end SuperPolyChar2.Part52JointMarkBudget
#print axioms SuperPolyChar2.Part52JointMarkBudget.marked_budget
