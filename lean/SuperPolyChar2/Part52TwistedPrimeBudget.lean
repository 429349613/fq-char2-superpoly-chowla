import SuperPolyChar2.Part52TwistedPrimeLargeSieve
import SuperPolyChar2.Part52PrimeAverage

/-! # Quantitative fixed-twist conductor budget -/
namespace SuperPolyChar2.Part52TwistedPrimeBudget
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part47c Part47e Part47k Part48b Part52PrimeAverage Part52PrimeConductorLayers
open Part52FixedTwist Part52TwistedPrimeLargeSieve
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

set_option maxHeartbeats 1600000 in
/-- Piecewise conductor bound in a form suitable for summing the outer
moduli. The split T is an explicit free parameter. -/
theorem twisted_conductor_budget {D R T n : ℕ} (dp : 0<D) (dR : D≤R)
    (tp : 0<T) {g : K[X]} (gm : g.Monic) (ψ : PolynomialCharacter g)
    (room : 6*(R+g.natDegree)≤n) :
    (∑ i : {i : SquarefreeRows K D // IsCoprime g (squarefreeRow i).1},
      (residueUnitCount (squarefreeRow i.1).1:ℝ)⁻¹ *
      ((n:ℝ)*‖∑ P ∈ monicIrredFinsetK K n, (productCharacter (squarefreeRow i.1).2 ψ).value P‖)) ≤
      (qK K:ℝ)^T*((T+g.natDegree:ℕ):ℝ)*(rate K (T+g.natDegree))^n +
      ((n:ℝ)+1)^4*(qK K:ℝ)^(n-T) +
      (qK K:ℝ)^R*sqrtCost K n := by
  classical
  let q : ℝ := qK K
  have q1 : 1 ≤ q := by dsimp [q]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card K)
  have nn : 0<n := by omega
  have rate0 {t : ℕ} (ht : 0<t) : 0≤rate K t := by
    have h : (1:ℝ)≤t := by exact_mod_cast (show 1≤t from ht)
    unfold rate
    exact mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_iff₀
      (by positivity : 0<112*(t:ℝ))).mpr (by linarith)))
  let S := {i : SquarefreeRows K D // IsCoprime g (squarefreeRow i).1}
  have cap : (∑ i : S,(residueUnitCount (squarefreeRow i.1).1:ℝ)⁻¹) ≤ q^D := by
    calc
      _ ≤ ∑ i : SquarefreeRows K D,(residueUnitCount (squarefreeRow i).1:ℝ)⁻¹ := by
        let F := (univ : Finset (SquarefreeRows K D)).filter
          (fun i => IsCoprime g (squarefreeRow i).1)
        have eq : (∑ i∈F,(residueUnitCount (squarefreeRow i).1:ℝ)⁻¹) =
            ∑ i : S,(residueUnitCount (squarefreeRow i.1).1:ℝ)⁻¹ :=
          Finset.sum_subtype F (p := fun i => IsCoprime g (squarefreeRow i).1)
            (by intro i; simp [F]) (fun i => (residueUnitCount (squarefreeRow i).1:ℝ)⁻¹)
        rw [←eq]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ _ := primitive_weight_cap (K:=K) D
  have tp' : 0<T+g.natDegree := by omega
  have dp' : 0<D+g.natDegree := by omega
  by_cases h : D≤T
  · have rat : rate K (D+g.natDegree) ≤ rate K (T+g.natDegree) := by
      have hd : 0<((D+g.natDegree:ℕ):ℝ) := by exact_mod_cast dp'
      have dt : ((D+g.natDegree:ℕ):ℝ)≤((T+g.natDegree:ℕ):ℝ) := by exact_mod_cast Nat.add_le_add_right h g.natDegree
      unfold rate
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sub_le_sub_left
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    have point (i : S) :
        (n:ℝ)*‖∑ P ∈ monicIrredFinsetK K n, (productCharacter (squarefreeRow i.1).2 ψ).value P‖ ≤
          ((T+g.natDegree:ℕ):ℝ)*(rate K (T+g.natDegree))^n + sqrtCost K n := by
      let c := (squarefreeRow i.1).1
      let χ := (squarefreeRow i.1).2
      have hd : c.natDegree=D := i.1.1.1.2.2
      have hχ : ¬χ.IsPrincipal := by
        intro H
        have proper : ¬ c∣(1:K[X]) := fun e => by
          have bad := natDegree_le_of_dvd e (by simp : (1:K[X])≠0)
          rw [hd,natDegree_one] at bad
          omega
        obtain ⟨F,hF,_,bad⟩ := i.1.2.2 1 (one_dvd _) proper
        exact bad (H F hF)
      have fm : c.Monic := i.1.1.1.2.1
      have dgc : (g*c).natDegree=D+g.natDegree := by rw [natDegree_mul gm.ne_zero fm.ne_zero,hd,Nat.add_comm]
      have H := low_conductor_prime_bound gm fm i.1.1.2 i.2
        (show 0<(g*c).natDegree by omega) χ ψ hχ nn
      change (n:ℝ)*‖∑ P ∈ monicIrredFinsetK K n, (productCharacter χ ψ).value P‖ ≤ _
      apply H.trans
      change (((g*c).natDegree:ℝ)*((qK K:ℝ)*(1-1/(112*((g*c).natDegree:ℝ))))^n +
        sqrtCost K n) ≤ _
      rw [dgc]
      apply add_le_add_left
      exact mul_le_mul (by exact_mod_cast Nat.add_le_add_right h g.natDegree) (pow_le_pow_left₀ (rate0 dp') rat _) (pow_nonneg (rate0 dp') _) (by positivity)
    calc
      _ ≤ ∑ i : {i : SquarefreeRows K D // IsCoprime g (squarefreeRow i).1}, (residueUnitCount (squarefreeRow i.1).1:ℝ)⁻¹ *
          (((T+g.natDegree:ℕ):ℝ)*(rate K (T+g.natDegree))^n + sqrtCost K n) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (point i) (by positivity)
      _ ≤ q^D * (((T+g.natDegree:ℕ):ℝ)*(rate K (T+g.natDegree))^n + sqrtCost K n) := by
        rw [←sum_mul]
        exact mul_le_mul_of_nonneg_right cap
          (add_nonneg (mul_nonneg (by positivity) (pow_nonneg (rate0 tp') _)) (by unfold sqrtCost; positivity))
      _ ≤ _ := by
        rw [mul_add,←mul_assoc]
        have tbound := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q1 h)
          (mul_nonneg (by positivity : 0≤((T+g.natDegree:ℕ):ℝ)) (pow_nonneg (rate0 tp') n))
        have rbound := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q1 dR)
          (show 0≤sqrtCost K n by unfold sqrtCost; positivity)
        rw [←mul_assoc] at tbound
        linarith only [tbound,rbound,show 0≤((n:ℝ)+1)^4*(qK K:ℝ)^(n-T) by positivity]
  · have H := twisted_fixed_conductor_prime_sum
      (fun i : S => squarefreeRow i.1)
      (squarefreeRow_injective.comp Subtype.val_injective)
      (fun i => i.1.1.1.2.2) (fun i => i.1.1.1.2.1) (fun i => i.1.2.2)
      gm ψ (fun i => i.2) dp (by omega : 6*(D+g.natDegree)≤n) cap
    apply H.trans
    change ((n:ℝ)+1)^4*q^(n-D)+q^D*sqrtCost K n ≤ _
    have A := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1 (show n-D≤n-T by omega))
      (show 0≤((n:ℝ)+1)^4 by positivity)
    have B := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q1 dR)
      (show 0≤sqrtCost K n by unfold sqrtCost; positivity)
    have C : 0≤(qK K:ℝ)^T*((T+g.natDegree:ℕ):ℝ)*(rate K (T+g.natDegree))^n := by
      exact mul_nonneg (by positivity) (pow_nonneg (rate0 tp') _)
    linarith only [A,B,C]

end SuperPolyChar2.Part52TwistedPrimeBudget
#print axioms SuperPolyChar2.Part52TwistedPrimeBudget.twisted_conductor_budget
