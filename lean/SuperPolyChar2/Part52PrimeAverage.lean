import SuperPolyChar2.Part52PrimeConductorLayers
import SuperPolyChar2.Part52RootGapArithmetic
import SuperPolyChar2.Part52PrimeRegroup
import SuperPolyChar2.Part52PrimeDiscrepancy

/-! # Combining the small and large conductor bounds -/
namespace SuperPolyChar2.Part52PrimeAverage

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46l4 Part47e Part48b Part52PrimeRegroup Part52PrimeDiscrepancy
open Part52RootGapArithmetic Part52PrimeConductorLayers
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

noncomputable def sqrtCost (K : Type*) [Field K] [Fintype K] (n : ℕ) : ℝ :=
  (n:ℝ)*(Real.sqrt (qK K))^n

noncomputable def rate (K : Type*) [Field K] [Fintype K] (T : ℕ) : ℝ :=
  (qK K:ℝ)*(1-1/(112*(T:ℝ)))

/-- Piecewise conductor bound in a form suitable for summing the outer
moduli. The split T is an explicit free parameter. -/
theorem conductor_budget {D R T n : ℕ} (dp : 0<D) (dR : D≤R)
    (tp : 0<T) (room : 6*R≤n) :
    (∑ i : SquarefreeRows K D,
      (residueUnitCount (squarefreeRow i).1:ℝ)⁻¹ *
      ((n:ℝ)*‖∑ P ∈ monicIrredFinsetK K n, (squarefreeRow i).2.value P‖)) ≤
      (qK K:ℝ)^T*(T:ℝ)*(rate K T)^n +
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
  by_cases h : D≤T
  · have rat : rate K D ≤ rate K T := by
      have hd : 0<(D:ℝ) := by exact_mod_cast dp
      have dt : (D:ℝ)≤T := by exact_mod_cast h
      unfold rate
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sub_le_sub_left
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    have point (i : SquarefreeRows K D) :
        (n:ℝ)*‖∑ P ∈ monicIrredFinsetK K n, (squarefreeRow i).2.value P‖ ≤
          (T:ℝ)*(rate K T)^n + sqrtCost K n := by
      let c := (squarefreeRow i).1
      let χ := (squarefreeRow i).2
      have hd : c.natDegree=D := i.1.1.2.2
      have hχ : ¬χ.IsPrincipal := by
        intro H
        have proper : ¬ c∣(1:K[X]) := fun e => by
          have bad := natDegree_le_of_dvd e (by simp : (1:K[X])≠0)
          rw [hd,natDegree_one] at bad
          omega
        obtain ⟨F,hF,_,bad⟩ := i.2.2 1 (one_dvd _) proper
        exact bad (H F hF)
      have H := squarefree_prime_trace_bound i.1.1.2.1 i.1.2 (show 0<c.natDegree by omega) χ hχ nn
      change (n:ℝ)*‖∑ P ∈ monicIrredFinsetK K n, χ.value P‖ ≤ _
      apply H.trans
      change ((c.natDegree:ℝ)*((qK K:ℝ)*(1-1/(112*(c.natDegree:ℝ))))^n +
        sqrtCost K n) ≤ _
      rw [hd]
      apply add_le_add_left
      exact mul_le_mul (by exact_mod_cast h) (pow_le_pow_left₀ (rate0 dp) rat _) (pow_nonneg (rate0 dp) _) (by positivity)
    calc
      _ ≤ ∑ i : SquarefreeRows K D, (residueUnitCount (squarefreeRow i).1:ℝ)⁻¹ *
          ((T:ℝ)*(rate K T)^n + sqrtCost K n) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (point i) (by positivity)
      _ ≤ q^D * ((T:ℝ)*(rate K T)^n + sqrtCost K n) := by
        rw [←sum_mul]
        exact mul_le_mul_of_nonneg_right (primitive_weight_cap (K:=K) D)
          (add_nonneg (mul_nonneg (by positivity) (pow_nonneg (rate0 tp) _)) (by unfold sqrtCost; positivity))
      _ ≤ _ := by
        rw [mul_add,←mul_assoc]
        have tbound := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q1 h)
          (mul_nonneg (by positivity : 0≤(T:ℝ)) (pow_nonneg (rate0 tp) n))
        have rbound := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q1 dR)
          (show 0≤sqrtCost K n by unfold sqrtCost; positivity)
        rw [←mul_assoc] at tbound
        linarith only [tbound,rbound,show 0≤((n:ℝ)+1)^4*(qK K:ℝ)^(n-T) by positivity]
  · have H := squarefree_conductors_prime_sum (K:=K) dp (by omega : 6*D≤n)
    apply H.trans
    change ((n:ℝ)+1)^4*q^(n-D)+q^D*sqrtCost K n ≤ _
    have A := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1 (show n-D≤n-T by omega))
      (show 0≤((n:ℝ)+1)^4 by positivity)
    have B := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q1 dR)
      (show 0≤sqrtCost K n by unfold sqrtCost; positivity)
    have C : 0≤(qK K:ℝ)^T*(T:ℝ)*(rate K T)^n := by
      exact mul_nonneg (by positivity) (pow_nonneg (rate0 tp) _)
    linarith only [A,B,C]

/-- Quantitative total discrepancy for arbitrary choices of reduced
residue class, with uniform bound over all moduli in the given range. -/
theorem total_squarefree_discrepancy {R T n : ℕ} (rp : 0<R) (tp : 0<T)
    (room : 6*R≤n)
    (a : ∀ k : Fin (R+1), SquarefreeModuli K k.val → K[X])
    (ha : ∀ k m, IsCoprime (a k m) m.1.1) :
    (n:ℝ) * (∑ k : Fin (R+1), ∑ m : SquarefreeModuli K k.val,
      discrepancy n m.1.1 (a k m)) ≤
      Real.exp 3 * ((R:ℝ)+1)^2 *
        ((qK K:ℝ)^T*(T:ℝ)*(rate K T)^n +
          ((n:ℝ)+1)^4*(qK K:ℝ)^(n-T) +
          (qK K:ℝ)^R*sqrtCost K n) := by
  classical
  let B : ℝ := (qK K:ℝ)^T*(T:ℝ)*(rate K T)^n +
          ((n:ℝ)+1)^4*(qK K:ℝ)^(n-T) +
          (qK K:ℝ)^R*sqrtCost K n
  have B0 : 0≤B := by
    have T1 : (1:ℝ)≤T := by exact_mod_cast (show 1≤T from tp)
    have h : 0 ≤ rate K T := by
      unfold rate
      exact mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_iff₀
        (by positivity : 0<112*(T:ℝ))).mpr (by linarith)))
    unfold B sqrtCost
    positivity
  have one (k : Fin (R+1)) :
      (n:ℝ)*(∑ m : SquarefreeModuli K k.val, discrepancy n m.1.1 (a k m)) ≤
        Real.exp 3 * (((R:ℝ)+1)*B) := by
    have kr : k.val≤R := by omega
    have kn : k.val<n := by omega
    have pref :
        (∑ m : SquarefreeModuli K k.val, discrepancy n m.1.1 (a k m)) ≤
        Real.exp 3 * ∑ i ∈ (univ : Finset (ConductorRows K k.val)).filter (fun i => 0 < (i.1 : ℕ)),
          (residueUnitCount (conductor i):ℝ)⁻¹ * primeNorm n i :=
      (sum_le_sum (fun m _ => discrepancy_le m (a k m) (ha k m) kn)).trans (fixed_degree_regroup kn)
    apply (mul_le_mul_of_nonneg_left pref (by positivity : 0≤(n:ℝ))).trans
    rw [mul_left_comm (n:ℝ) (Real.exp 3)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 3).le
    have S :
        (n:ℝ) * ∑ i ∈ (univ : Finset (ConductorRows K k.val)).filter (fun i => 0 < (i.1 : ℕ)),
          (residueUnitCount (conductor i):ℝ)⁻¹ * primeNorm n i =
        ∑ j : Fin (k.val+1), if 0 < (j : ℕ) then
          (∑ i : SquarefreeRows K j.val, (residueUnitCount (squarefreeRow i).1:ℝ)⁻¹ *
            ((n:ℝ)*‖∑ P ∈ monicIrredFinsetK K n, (squarefreeRow i).2.value P‖)) else 0 := by
      rw [mul_sum, sum_filter,Fintype.sum_sigma]
      apply sum_congr rfl
      intro j _
      by_cases h : 0<j.val
      · rw [ite_eq_left h]
        apply sum_congr rfl
        intro i _
        simp only [h,ite_true,conductor,primeNorm,inducingValue,squarefreeRow]
        rw [mul_left_comm (n:ℝ)]
        rfl
      · simp [h]
    rw [S]
    calc
      _ ≤ ∑ _j : Fin (k.val+1), B := by
        apply sum_le_sum
        intro j _
        split_ifs with hj
        · exact conductor_budget hj (show j.val≤R by omega) tp room
        · exact B0
      _ ≤ _ := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k.val+1≤R+1 by omega)) B0
  rw [mul_sum]
  calc
    _ ≤ ∑ _k : Fin (R+1), Real.exp 3 * (((R:ℝ)+1)*B) :=
      sum_le_sum (fun k _ => one k)
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      unfold B
      ring

end SuperPolyChar2.Part52PrimeAverage

#print axioms SuperPolyChar2.Part52PrimeAverage.conductor_budget
#print axioms SuperPolyChar2.Part52PrimeAverage.total_squarefree_discrepancy
