import SuperPolyChar2.Part58BVBlocks

/-!
# Ordinary prime distribution with a free reserve

Combine the quarter-cut estimate and the elementary small-conductor
gap. The reserve only needs to satisfy 8T ≤ n and 2(R+T) ≤ n.
-/

namespace SuperPolyChar2.Part58BV

open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46l4 Part47e Part48b Part52PrimeRegroup Part52PrimeDiscrepancy
open Part52PrimeAverage Part52PrimeSieveError Part52PrimeBudget
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

/-- Piecewise conductor bound in a form suitable for summing the outer
moduli. The split T is an explicit free parameter. -/
theorem conductor_budget {D R T n : ℕ} (dp : 0<D) (dR : D≤R)
    (tp : 0<T) (room : 2*(R+T)≤n) (roomT : 8*T≤n) :
    (∑ i : SquarefreeRows K D,
      (residueUnitCount (squarefreeRow i).1:ℝ)⁻¹ *
      ((n:ℝ)*‖∑ P ∈ monicIrredFinsetK K n, (squarefreeRow i).2.value P‖)) ≤
      (qK K:ℝ)^T*(T:ℝ)*(rate K T)^n +
      ((n:ℝ)+1)^4*(qK K:ℝ)^(n-T) +
      (qK K:ℝ)^R*sqrtCost K n := by
  classical
  let q : ℝ := qK K
  have q1 : 1 ≤ q := by dsimp [q]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card K)
  by_cases h : D≤T
  · apply (Part52PrimeAverage.conductor_budget (K:=K) dp (le_refl D) tp
      (by omega : 6*D≤n)).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q1 dR)
      (by unfold sqrtCost; positivity))
  · apply (squarefree_conductors_prime_sum (K:=K) dp (le_of_not_ge h)
      (by omega : 2*(D+T)≤n) roomT).trans
    have T1 : (1:ℝ)≤T := by exact_mod_cast (show 1≤T from tp)
    have h0 : 0 ≤ rate K T := by
      unfold rate
      exact mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_iff₀
        (by positivity : 0<112*(T:ℝ))).mpr (by linarith)))
    exact add_le_add (le_add_of_nonneg_left (by positivity))
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q1 dR) (by positivity))

/-- Quantitative total discrepancy for arbitrary choices of reduced
residue class, with uniform bound over all moduli in the given range. -/
theorem total_squarefree_discrepancy {R T n : ℕ} (rp : 0<R) (tp : 0<T)
    (room : 2*(R+T)≤n) (roomT : 8*T≤n)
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
        · exact conductor_budget hj (show j.val≤R by omega) tp room roomT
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

theorem power_error_term {q : ℝ} (q1 : 1≤q) {R T n : ℕ}
    (enough : R*2+n≤(n-T)*2) :
    q^R*((n:ℝ)*(Real.sqrt q)^n) ≤ (n:ℝ)*q^(n-T) := by
  have q0 : 0≤q := by linarith
  have e : (q^R*(Real.sqrt q)^n)^2 ≤ (q^(n-T))^2 := by
    calc
      _ = q^(R*2+n) := by
        rw [mul_pow, ←pow_mul, ←pow_mul, Nat.mul_comm n 2, pow_mul (Real.sqrt q) 2 n,
          Real.sq_sqrt q0,←pow_add]
      _ ≤ q^((n-T)*2) := pow_le_pow_right₀ q1 enough
      _ = _ := pow_mul _ _ _
  have h : q^R*(Real.sqrt q)^n ≤ q^(n-T) :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp e
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

omit [CharP K 2] in
/-- The extra contribution of prime powers at the enlarged level is
already paid for by the central term of the old budget at R = 0. -/
theorem budget_compare {R T n : ℕ} (tp : 0<T) (room : 2*(R+T)≤n) :
    scaledBudget K R T n ≤ 2*((R:ℝ)+1)^2 * scaledBudget K 0 T n := by
  let q : ℝ := qK K
  have q1 : 1≤q := by dsimp [q]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card K)
  have T1 : (1:ℝ)≤T := by exact_mod_cast (show 1≤T from tp)
  have h0 : 0 ≤ rate K T := by
    unfold rate
    exact mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_iff₀
      (by positivity : 0<112*(T:ℝ))).mpr (by linarith)))
  have hpow : q^R * sqrtCost K n ≤ ((n:ℝ)+1)^4*q^(n-T) := by
    apply (power_error_term q1 (by omega : R*2+n≤(n-T)*2)).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (le_add_of_nonneg_right zero_le_one).trans
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 1≤(n:ℝ)+1) (by decide : 1≤4))
  have P : 0≤q^T*(T:ℝ)*(rate K T)^n := by positivity
  have Q : 0≤sqrtCost K n := by unfold sqrtCost; positivity
  unfold scaledBudget
  rw [Nat.cast_zero,zero_add,one_pow,mul_one,pow_zero,one_mul]
  have B : q^T*(T:ℝ)*(rate K T)^n+((n:ℝ)+1)^4*q^(n-T)+q^R*sqrtCost K n ≤
      2*(q^T*(T:ℝ)*(rate K T)^n+((n:ℝ)+1)^4*q^(n-T)+sqrtCost K n) := by
    linarith only [P,Q,hpow]
  apply (mul_le_mul_of_nonneg_left B
    (by positivity : 0≤Real.exp 3*((R:ℝ)+1)^2)).trans_eq
  dsimp [q]
  ring

theorem reserve_eventually (R : ℕ → ℕ) (room : ∀ᶠ n in atTop, 20*R n≤9*n) :
    ∀ᶠ n in atTop, 0<cubeCut n ∧ 2*(R n+cubeCut n)≤n ∧ 8*cubeCut n≤n := by
  filter_upwards [room,eventually_ge_atTop 216] with n hr hn
  have h := cubeCut_cubes n
  have c5 : 5 ≤ cubeCut n := by
    by_contra! bad
    have l := Nat.pow_le_pow_left (show cubeCut n+1≤5 by omega) 3
    omega
  have l : 20*cubeCut n ≤ cubeCut n ^ 3 := by
    nlinarith [Nat.mul_le_mul_left (cubeCut n) (show 20≤cubeCut n^2 by nlinarith)]
  omega

omit [CharP K 2] in
/-- The scaled budget at any level through 9n/20 decays faster than
every inverse polynomial. -/
theorem budget_vanishes_45 (A : ℕ) (R : ℕ → ℕ)
    (room : ∀ᶠ n in atTop, 20*R n≤9*n) :
    Tendsto (fun n : ℕ => scaledBudget K (R n) (cubeCut n) n /
      (qK K:ℝ)^n * (n:ℝ)^A) atTop (𝓝 0) := by
  have base := (Part52PrimeBudget.budget_vanishes (K:=K) (A+2) (fun _ => 0)
    (Eventually.of_forall fun n => by simp)).const_mul 8
  rw [mul_zero] at base
  have nn (n T R : ℕ) (tp : 0<T) : 0≤scaledBudget K R T n := by
    have T1 : (1:ℝ)≤T := by exact_mod_cast (show 1≤T from tp)
    have h0 : 0 ≤ rate K T := by
      unfold rate
      exact mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_iff₀
        (by positivity : 0<112*(T:ℝ))).mpr (by linarith)))
    unfold scaledBudget sqrtCost
    positivity
  apply squeeze_zero' _ _ base
  · filter_upwards [reserve_eventually R room] with n h
    have := nn n (cubeCut n) (R n) h.1
    positivity
  · filter_upwards [reserve_eventually R room] with n h
    have le : (R n:ℝ)+1 ≤ 2*(n:ℝ) := by exact_mod_cast (show R n+1≤2*n by omega)
    have h0 := nn n (cubeCut n) 0 h.1
    calc
      _ ≤ (2*(2*(n:ℝ))^2 * scaledBudget K 0 (cubeCut n) n) /
          (qK K:ℝ)^n * (n:ℝ)^A := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply (budget_compare h.1 h.2.1).trans
        gcongr
      _ = _ := by rw [pow_add]; ring

/-- The sum of absolute discrepancies beats every inverse polynomial
relative to the monic layer, uniformly in the chosen reduced classes. -/
theorem squarefree_prime_bv (A : ℕ) (R : ℕ → ℕ)
    (rp : ∀ᶠ n in atTop, 0<R n) (room : ∀ᶠ n in atTop, 20*R n≤9*n)
    (a : ∀ n : ℕ, ∀ k : Fin (R n+1), SquarefreeModuli K k.val → K[X])
    (ha : ∀ n k m, IsCoprime (a n k m) m.1.1) :
    Tendsto (fun n : ℕ =>
      ((∑ k : Fin (R n+1), ∑ m : SquarefreeModuli K k.val,
        discrepancy n m.1.1 (a n k m)) / (qK K:ℝ)^n) * (n:ℝ)^A) atTop (𝓝 0) := by
  let E (n : ℕ) := ∑ k : Fin (R n+1), ∑ m : SquarefreeModuli K k.val,
    discrepancy n m.1.1 (a n k m)
  have nonneg (n) : 0≤E n := by
    apply sum_nonneg; intro _ _; apply sum_nonneg; intro _ _
    exact norm_nonneg _
  change Tendsto (fun n => E n/(qK K:ℝ)^n*(n:ℝ)^A) atTop (𝓝 0)
  apply squeeze_zero' (Eventually.of_forall fun n => by
    exact mul_nonneg (div_nonneg (nonneg n) (by positivity)) (by positivity)) _
    (budget_vanishes_45 (K:=K) A R room)
  filter_upwards [rp,reserve_eventually R room,eventually_ge_atTop (1:ℕ)] with n rpn hr nn
  have e : E n≤(n:ℝ)*E n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show (1:ℝ)≤n by exact_mod_cast nn) (nonneg n)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (e.trans (total_squarefree_discrepancy rpn hr.1 hr.2.1 hr.2.2
      (a n) (ha n))) (by positivity)) (by positivity)

end SuperPolyChar2.Part58BV

#print axioms SuperPolyChar2.Part58BV.total_squarefree_discrepancy
#print axioms SuperPolyChar2.Part58BV.budget_vanishes_45
#print axioms SuperPolyChar2.Part58BV.squarefree_prime_bv
