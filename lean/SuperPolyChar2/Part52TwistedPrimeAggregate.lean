import SuperPolyChar2.Part52TwistedPrimeBudget
import SuperPolyChar2.Part52TwistedPrimeRegroup

/-! # Summing the fixed-twist error over squarefree sieve moduli -/
namespace SuperPolyChar2.Part52TwistedPrimeAggregate
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part47c Part47e Part47k Part48b Part52PrimeAverage Part52PrimeRegroup
open Part52TwistedPrimeRegroup Part52TwistedPrimeBudget
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

noncomputable def errorMass (g : K[X]) (ψ : PolynomialCharacter g) (k n : ℕ) : ℝ :=
  ∑ m∈(univ : Finset (SquarefreeModuli K k)).filter (fun m => IsCoprime g m.1.1),
    (residueUnitCount m.1.1:ℝ)⁻¹ *
    ∑ χ : {χ : MulChar (AdjoinRoot m.1.1) ℂ // χ ≠ 1},
      ‖∑ P∈monicIrredFinsetK K n, χ.1 (AdjoinRoot.mk m.1.1 P)*ψ.value P‖

noncomputable def fixedBudget (g : K[X]) (R T n : ℕ) : ℝ :=
  let G := g.natDegree
  (qK K:ℝ)^T*((T+G:ℕ):ℝ)*(rate K (T+G))^n +
    ((n:ℝ)+1)^4*(qK K:ℝ)^(n-T) + (qK K:ℝ)^R*sqrtCost K n

omit [CharP K 2] in
private theorem fixedBudget_nonneg (g : K[X]) (R T n : ℕ) (tp : 0<T) :
    0≤fixedBudget g R T n := by
  have p : (1:ℝ)≤((T+g.natDegree:ℕ):ℝ) := by
    exact_mod_cast (show 1≤T+g.natDegree by omega)
  have rate0 : 0≤rate K (T+g.natDegree) := by
    unfold rate
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr
      (by linarith)))
  unfold fixedBudget sqrtCost
  positivity

set_option maxHeartbeats 1200000 in
/-- Summed nonprincipal variable-character deviations, uniformly for
one fixed twist. The purely auxiliary character terms are separate. -/
theorem total_twisted_mass {g : K[X]} (gm : g.Monic) (ψ : PolynomialCharacter g)
    {R T n : ℕ} (rp : 0<R) (tp : 0<T) (room : 6*(R+g.natDegree)≤n) :
    (n:ℝ)*∑ k : Fin (R+1),errorMass g ψ k.val n ≤
      Real.exp 3 * ((R:ℝ)+1)^2 * fixedBudget g R T n := by
  let B := fixedBudget g R T n
  have B0 : 0≤B := fixedBudget_nonneg g R T n tp
  have one (k : Fin (R+1)) : (n:ℝ)*errorMass g ψ k.val n ≤
      Real.exp 3 * (((R:ℝ)+1)*B) := by
    have kn : k.val<n := by omega
    have H := twisted_degree_regroup kn g ψ.value
    apply (mul_le_mul_of_nonneg_left H (Nat.cast_nonneg (α:=ℝ) n)).trans
    rw [mul_left_comm (n:ℝ) (Real.exp 3)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 3).le
    have E :
        (n:ℝ)*∑ i∈(univ : Finset (ConductorRows K k.val)).filter
          (fun i => 0<(i.1:ℕ) ∧ IsCoprime g (conductor i)),
          (residueUnitCount (conductor i):ℝ)⁻¹*twistedNorm n ψ.value i =
        ∑ j : Fin (k.val+1), if 0<j.val then
          ∑ i : {i : SquarefreeRows K j.val // IsCoprime g (squarefreeRow i).1},
            (residueUnitCount (squarefreeRow i.1).1:ℝ)⁻¹ *
            ((n:ℝ)*‖∑ P∈monicIrredFinsetK K n,
              (productCharacter (squarefreeRow i.1).2 ψ).value P‖) else 0 := by
      rw [mul_sum,sum_filter,Fintype.sum_sigma]
      apply sum_congr rfl
      intro j _
      by_cases hj : 0<j.val
      · let f (i : SquarefreeRows K j.val) : ℝ :=
          (residueUnitCount (squarefreeRow i).1:ℝ)⁻¹ *
            ((n:ℝ)*‖∑ P∈monicIrredFinsetK K n,
              (productCharacter (squarefreeRow i).2 ψ).value P‖)
        have ee : (∑ i∈(univ : Finset (SquarefreeRows K j.val)).filter
              (fun i => IsCoprime g (squarefreeRow i).1),f i) =
            ∑ i : {i : SquarefreeRows K j.val // IsCoprime g (squarefreeRow i).1}, f i.1 :=
          Finset.sum_subtype _ (by intro i; simp) f
        rw [ite_eq_left hj]
        change _ = ∑ i : {i : SquarefreeRows K j.val // IsCoprime g (squarefreeRow i).1}, f i.1
        rw [←ee,sum_filter]
        apply sum_congr rfl
        intro i _
        change (if 0<j.val ∧ IsCoprime g (squarefreeRow i).1 then _ else _) = _
        simp only [hj,true_and]
        split_ifs
        · unfold f
          rw [mul_left_comm (n:ℝ)]
          rfl
        · rfl
      · simp [hj]
    rw [E]
    calc
      _ ≤ ∑ _j : Fin (k.val+1),B := by
        apply sum_le_sum
        intro j _
        split_ifs with hj
        · exact twisted_conductor_budget hj (show j.val≤R by omega) tp gm ψ room
        · exact B0
      _ ≤ _ := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k.val+1≤R+1 by omega)) B0
  rw [mul_sum]
  calc
    _ ≤ ∑ _k : Fin (R+1),Real.exp 3*(((R:ℝ)+1)*B) := sum_le_sum fun k _ => one k
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      unfold B
      ring

end SuperPolyChar2.Part52TwistedPrimeAggregate
#print axioms SuperPolyChar2.Part52TwistedPrimeAggregate.total_twisted_mass
