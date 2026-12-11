import SuperPolyChar2.Part52PrimeSieveError
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Simplifying the finite prime discrepancy budget -/
namespace SuperPolyChar2.Part52PrimeBudget

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part52PrimeAverage Part52PrimeSieveError
open scoped Classical
attribute [local instance] fintypeMonicDegK

private theorem low_term {q : ℝ} (q1 : 1≤q) {T n : ℕ} (tp : 0<T) (tn : T≤n)
    (cube : T^3≤n) (logsize : 224*Real.log q ≤ (T:ℝ)) :
    q^T*(T:ℝ)*(q*(1-1/(112*(T:ℝ))))^n ≤ (T:ℝ)*q^(n-T) := by
  have qp : 0<q := by linarith
  have T1 : (1:ℝ)≤T := by exact_mod_cast (show 1≤T from tp)
  have Tpos : (0:ℝ)<T := by positivity
  let δ : ℝ := 1/(112*(T:ℝ))
  have d0 : 0≤1-δ := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (by positivity : 0<112*(T:ℝ))).mpr (by linarith)
  have H : (1-δ)^n ≤ Real.exp ((n:ℝ)*(-δ)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ d0 (by linarith [Real.add_one_le_exp (-δ)]) _
  have m : 2*(T:ℝ)*Real.log q ≤ n*δ := by
    have c : (T:ℝ)^3 ≤ n := by exact_mod_cast cube
    have l := mul_le_mul_of_nonneg_right logsize (sq_nonneg (T:ℝ))
    dsimp [δ]
    rw [mul_one_div]
    apply (le_div_iff₀ (by positivity : 0<112*(T:ℝ))).mpr
    nlinarith only [c,l]
  have E : q^T * (1-δ)^n ≤ (q^T)⁻¹ := by
    apply (mul_le_mul_of_nonneg_left H (by positivity : 0≤q^T)).trans
    rw [show q^T=Real.exp ((T:ℝ)*Real.log q) by rw [Real.exp_nat_mul,Real.exp_log qp]]
    rw [←Real.exp_add,←Real.exp_neg]
    apply Real.exp_le_exp.mpr
    linarith only [m]
  have shift : q^n*(q^T)⁻¹=q^(n-T) := by
    have eq : q^n = q^(n-T)*q^T := by rw [←pow_add,Nat.sub_add_cancel tn]
    rw [eq,mul_assoc,mul_inv_cancel₀ (by positivity : q^T≠0),mul_one]
  change q^T*(T:ℝ)*(q*(1-δ))^n ≤ _
  rw [mul_pow]
  calc
    _ = ((T:ℝ)*q^n)*(q^T*(1-δ)^n) := by ring
    _ ≤ ((T:ℝ)*q^n)*(q^T)⁻¹ := mul_le_mul_of_nonneg_left E (by positivity)
    _ = _ := by rw [mul_assoc,shift]

private theorem power_error_term {q : ℝ} (q1 : 1≤q) {R T n : ℕ}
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

/-- A cube-root scale split removes exponentials involving the inverse
conductor degree from the finite sieve bound. -/
theorem scaledBudget_simplify {K : Type*} [Field K] [Fintype K] {R T n : ℕ}
    (T2 : 2≤T) (cube : T^3≤n) (room : 6*R≤n)
    (logsize : 224*Real.log (qK K:ℝ) ≤ (T:ℝ)) :
    scaledBudget K R T n ≤
      Real.exp 3 * ((R:ℝ)+1)^2 *
        ((T:ℝ)+((n:ℝ)+1)^4+n)*(qK K:ℝ)^(n-T) := by
  let q : ℝ := qK K
  have q1 : 1≤q := by dsimp [q]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card K)
  have hcube : 4*T≤T^3 := by nlinarith [Nat.mul_le_mul_left T (show 4≤T^2 by nlinarith)]
  have tn : T≤n := by omega
  have enough : R*2+n≤(n-T)*2 := by omega
  have low := low_term q1 (show 0<T by omega) tn cube logsize
  have power := power_error_term q1 enough
  have H : q^T*(T:ℝ)*(q*(1-1/(112*(T:ℝ))))^n +
    ((n:ℝ)+1)^4*q^(n-T) + q^R*((n:ℝ)*(Real.sqrt q)^n) ≤
    ((T:ℝ)+((n:ℝ)+1)^4+n)*q^(n-T) := by
    rw [add_mul,add_mul]
    exact add_le_add (add_le_add low le_rfl) power
  unfold scaledBudget
  calc
    _ ≤ Real.exp 3 * ((R:ℝ)+1)^2 * (((T:ℝ)+((n:ℝ)+1)^4+n)*q^(n-T)) :=
      mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by dsimp [q]; ring

open Filter
open scoped Topology

noncomputable def cubeCut (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/3:ℝ)⌋₊

theorem cubeCut_cubes (n : ℕ) :
    cubeCut n ^ 3 ≤ n ∧ n+1 ≤ (cubeCut n+1)^3 := by
  let x := (n:ℝ)^(1/3:ℝ)
  have x0 : 0≤x := Real.rpow_nonneg (by positivity) _
  have e : x^3 = (n:ℝ) := by
    dsimp [x]
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity : (0:ℝ)≤n)]
    norm_num
  have lo : (cubeCut n:ℝ)≤x := Nat.floor_le x0
  have hi : x<(cubeCut n:ℝ)+1 := Nat.lt_floor_add_one _
  have l := pow_le_pow_left₀ (by positivity) lo 3
  have h := pow_lt_pow_left₀ hi x0 (by decide : 3 ≠ 0)
  rw [e] at l h
  have h' : n < (cubeCut n+1)^3 := by exact_mod_cast h
  exact ⟨by exact_mod_cast l, h'⟩

/-- Polynomially amplified finite error, in terms of only one decaying
geometric factor. -/
theorem normalized_budget_le {K : Type*} [Field K] [Fintype K] {R T n : ℕ}
    (A : ℕ) (T2 : 2≤T) (cube : T^3≤n) (room : 6*R≤n)
    (logsize : 224*Real.log (qK K:ℝ) ≤ (T:ℝ)) :
    scaledBudget K R T n / (qK K:ℝ)^n * (n:ℝ)^A ≤
       (3*Real.exp 3)*(1+(n:ℝ))^(A+6)*((qK K:ℝ)^T)⁻¹ := by
  let q : ℝ := qK K
  have qp : 0<q := by dsimp [q]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card K)
  have tn : T≤n := by nlinarith [Nat.pow_le_pow_right (show 0<T by omega) (show 1≤3 by decide)]
  have rn : R≤n := by omega
  have e : q^(n-T)/q^n=(q^T)⁻¹ := by
    have eq : q^n = q^(n-T)*q^T := by rw [←pow_add,Nat.sub_add_cancel tn]
    rw [eq]
    field_simp [pow_ne_zero _ qp.ne']
  have H := scaledBudget_simplify (K:=K) T2 cube room logsize
  apply (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right H (pow_nonneg qp.le n)) (by positivity : 0≤(n:ℝ)^A)).trans
  change Real.exp 3 * ((R:ℝ)+1)^2 * ((T:ℝ)+((n:ℝ)+1)^4+n)*q^(n-T)/q^n*(n:ℝ)^A ≤ _
  rw [mul_div_assoc,e]
  have z : (n:ℝ) ≤ ((n:ℝ)+1)^4 := by
    apply (le_add_of_nonneg_right zero_le_one).trans
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 1≤(n:ℝ)+1) (by decide : 1≤4))
  have rA : (R:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast (show R+1≤n+1 by omega)
  have tN : (T:ℝ)≤n := by exact_mod_cast tn
  have s4 : (T:ℝ)+((n:ℝ)+1)^4+n ≤ 3*((n:ℝ)+1)^4 := by linarith only [z,tN]
  have na : (n:ℝ)^A ≤ ((n:ℝ)+1)^A :=
    pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _
  calc
    _ ≤ Real.exp 3 * ((n:ℝ)+1)^2 * (3*((n:ℝ)+1)^4) * (q^T)⁻¹ * ((n:ℝ)+1)^A := by gcongr
    _ = _ := by
      rw [show A+6=2+4+A by omega, pow_add, pow_add]
      dsimp [q]
      ring

/-- The explicit progression budget beats every inverse power after
normalization by the ambient monic layer. -/
theorem budget_vanishes {K : Type*} [Field K] [Fintype K] (A : ℕ) (R : ℕ → ℕ)
    (room : ∀ᶠ n in atTop, 6*R n≤n) :
    Tendsto (fun n : ℕ => scaledBudget K (R n) (cubeCut n) n /
      (qK K:ℝ)^n * (n:ℝ)^A) atTop (𝓝 0) := by
  let q : ℝ := qK K
  have q1 : 1<q := by dsimp [q]; exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  have qp : 0<q := by linarith
  have logpos := Real.log_pos q1
  have hc : Tendsto cubeCut atTop atTop := by
    unfold cubeCut
    exact (tendsto_nat_floor_atTop (α:=ℝ)).comp
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop)
  have ht : Tendsto (fun n : ℕ => (cubeCut n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hc
  have hu : Tendsto (fun n : ℕ => (cubeCut n:ℝ)+1) atTop atTop := by
    refine tendsto_atTop.mpr (fun b => ?_)
    filter_upwards [ht.eventually_ge_atTop b] with n hn
    linarith
  let A' := 3*(A+6)
  let g (n : ℕ) : ℝ :=
    (3*Real.exp 3*q)*((cubeCut n:ℝ)+1)^A' *
      Real.exp (-Real.log q*((cubeCut n:ℝ)+1))
  have hg : Tendsto g atTop (𝓝 0) := by
    have e := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A':ℝ) (Real.log q)
      logpos).comp hu).const_mul (3*Real.exp 3*q)
    simpa only [g, Function.comp_apply, Real.rpow_natCast, mul_zero, mul_assoc] using e
  apply squeeze_zero' _ _ hg
  · filter_upwards [hc.eventually_ge_atTop 2] with n hT
    have Tpos : (0:ℝ)<cubeCut n := by exact_mod_cast (show 0<cubeCut n by omega)
    have rate0 : 0≤rate K (cubeCut n) := by
      unfold rate
      have one : (1:ℝ)≤cubeCut n := by exact_mod_cast (show 1≤cubeCut n by omega)
      exact mul_nonneg (by positivity) (sub_nonneg.mpr
        ((div_le_iff₀ (by positivity : 0<112*(cubeCut n:ℝ))).mpr (by linarith)))
    unfold scaledBudget sqrtCost
    positivity
  · filter_upwards [room, hc.eventually_ge_atTop 2, ht.eventually_ge_atTop (224*Real.log q)] with n hr hT hlog
    have cubes := cubeCut_cubes n
    apply (normalized_budget_le A hT cubes.1 hr hlog).trans
    change (3*Real.exp 3)*(1+(n:ℝ))^(A+6)*(q^cubeCut n)⁻¹ ≤ _
    have near : 1+(n:ℝ)≤((cubeCut n:ℝ)+1)^3 := by
      exact_mod_cast (show 1+n≤(cubeCut n+1)^3 by omega)
    have eq : q*Real.exp (-Real.log q*((cubeCut n:ℝ)+1))=(q^cubeCut n)⁻¹ := by
      rw [show -Real.log q*((cubeCut n:ℝ)+1) =
        -((cubeCut n:ℝ)*Real.log q)+(-Real.log q) by ring]
      simp only [Real.exp_add,Real.exp_neg,Real.exp_nat_mul,Real.exp_log qp]
      field_simp [qp.ne']
    calc
      _ ≤ (3*Real.exp 3)*(((cubeCut n:ℝ)+1)^3)^(A+6)*(q^cubeCut n)⁻¹ := by gcongr
      _ = _ := by
        rw [←pow_mul,←eq]
        unfold g A'
        ring

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The actual prime count and the local-model term have rapidly
vanishing discrepancy for any uniformly bounded squarefree output
sieve supported on reduced residues. -/
theorem shifted_sieve_error_vanishes (A : ℕ) (R : ℕ → ℕ)
    (Rpos : ∀ᶠ n in atTop, 0<R n) (room : ∀ᶠ n in atTop, 6*R n≤n)
    (h : K[X]) (w : ∀ n : ℕ, ∀ k : Fin (R n+1), Part48b.SquarefreeModuli K k.val → ℝ)
    {W : ℝ} (W0 : 0≤W) (hW : ∀ n k m, |w n k m|≤W)
    (support : ∀ n k m, ¬ IsCoprime h m.1.1 → w n k m=0) :
    Tendsto (fun n : ℕ =>
      |(∑ k : Fin (R n+1), ∑ m : Part48b.SquarefreeModuli K k.val,
          w n k m*(residueCount n m.1.1 (-h):ℝ)) -
        (∑ k : Fin (R n+1), ∑ m : Part48b.SquarefreeModuli K k.val,
          w n k m*localModel n m.1.1)| / (qK K:ℝ)^n * (n:ℝ)^A) atTop (𝓝 0) := by
  let E (n : ℕ) : ℝ :=
    |(∑ k : Fin (R n+1), ∑ m : Part48b.SquarefreeModuli K k.val,
        w n k m*(residueCount n m.1.1 (-h):ℝ)) -
      (∑ k : Fin (R n+1), ∑ m : Part48b.SquarefreeModuli K k.val,
        w n k m*localModel n m.1.1)|
  let q : ℝ := qK K
  let U (n : ℕ) : ℝ := W * (scaledBudget K (R n) (cubeCut n) n / q^n * (n:ℝ)^A)
  have hU : Tendsto U atTop (𝓝 0) := by
    simpa only [U,mul_zero] using (budget_vanishes (K:=K) A R room).const_mul W
  change Tendsto (fun n => E n / q^n * (n:ℝ)^A) atTop (𝓝 0)
  apply squeeze_zero' (Eventually.of_forall fun n => by dsimp [E,q]; positivity) _ hU
  have cT : Tendsto cubeCut atTop atTop := by
    unfold cubeCut
    exact (tendsto_nat_floor_atTop (α:=ℝ)).comp
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [Rpos,room,cT.eventually_ge_atTop 1,eventually_ge_atTop 1] with n rp hr ct nn
  have ne : E n≤(n:ℝ)*E n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show (1:ℝ)≤n by exact_mod_cast nn) (abs_nonneg _)
  have H : (n:ℝ)*E n≤ W*scaledBudget K (R n) (cubeCut n) n :=
    shifted_weighted_bound rp ct hr h (w n) W0 (hW n) (support n)
  apply (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (ne.trans H) (by positivity : 0≤q^n)) (by positivity : 0≤(n:ℝ)^A)).trans_eq
  dsimp [U]
  ring

/-- The actual prime count and the local-model term have rapidly
vanishing discrepancy for any polynomially bounded squarefree output
sieve supported on reduced residues. -/
theorem shifted_polynomial_sieve_error_vanishes (A B : ℕ) (R : ℕ → ℕ)
    (Rpos : ∀ᶠ n in atTop, 0<R n) (room : ∀ᶠ n in atTop, 6*R n≤n)
    (h : K[X]) (w : ∀ n : ℕ, ∀ k : Fin (R n+1), Part48b.SquarefreeModuli K k.val → ℝ)
    {W : ℝ} (W0 : 0≤W) (hW : ∀ n k m, |w n k m|≤W*(n:ℝ)^B)
    (support : ∀ n k m, ¬ IsCoprime h m.1.1 → w n k m=0) :
    Tendsto (fun n : ℕ =>
      |(∑ k : Fin (R n+1), ∑ m : Part48b.SquarefreeModuli K k.val,
          w n k m*(residueCount n m.1.1 (-h):ℝ)) -
        (∑ k : Fin (R n+1), ∑ m : Part48b.SquarefreeModuli K k.val,
          w n k m*localModel n m.1.1)| / (qK K:ℝ)^n * (n:ℝ)^A) atTop (𝓝 0) := by
  let E (n : ℕ) : ℝ :=
    |(∑ k : Fin (R n+1), ∑ m : Part48b.SquarefreeModuli K k.val,
        w n k m*(residueCount n m.1.1 (-h):ℝ)) -
      (∑ k : Fin (R n+1), ∑ m : Part48b.SquarefreeModuli K k.val,
        w n k m*localModel n m.1.1)|
  let q : ℝ := qK K
  let U (n : ℕ) : ℝ := W * (scaledBudget K (R n) (cubeCut n) n / q^n * (n:ℝ)^(A+B))
  have hU : Tendsto U atTop (𝓝 0) := by
    simpa only [U,mul_zero] using (budget_vanishes (K:=K) (A+B) R room).const_mul W
  change Tendsto (fun n => E n / q^n * (n:ℝ)^A) atTop (𝓝 0)
  apply squeeze_zero' (Eventually.of_forall fun n => by dsimp [E,q]; positivity) _ hU
  have cT : Tendsto cubeCut atTop atTop := by
    unfold cubeCut
    exact (tendsto_nat_floor_atTop (α:=ℝ)).comp
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [Rpos,room,cT.eventually_ge_atTop 1,eventually_ge_atTop 1] with n rp hr ct nn
  have ne : E n≤(n:ℝ)*E n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show (1:ℝ)≤n by exact_mod_cast nn) (abs_nonneg _)
  have H : (n:ℝ)*E n≤ (W*(n:ℝ)^B)*scaledBudget K (R n) (cubeCut n) n :=
    shifted_weighted_bound rp ct hr h (w n) (mul_nonneg W0 (by positivity)) (hW n) (support n)
  apply (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (ne.trans H) (by positivity : 0≤q^n)) (by positivity : 0≤(n:ℝ)^A)).trans_eq
  dsimp [U]
  rw [pow_add]
  ring

/-- The weighted progression error is negligible even on the thinner
prime-count-over-cutoff scale needed for the rough prime layer. -/
theorem shifted_sieve_error_relative_to_prime_scale (B : ℕ) (R z : ℕ → ℕ)
    (Rpos : ∀ᶠ n in atTop, 0<R n) (room : ∀ᶠ n in atTop, 6*R n≤n)
    (hz : ∀ᶠ n in atTop, z n≤n)
    (h : K[X]) (w : ∀ n : ℕ, ∀ k : Fin (R n+1), Part48b.SquarefreeModuli K k.val → ℝ)
    {W : ℝ} (W0 : 0≤W) (hW : ∀ n k m, |w n k m|≤W*(n:ℝ)^B)
    (support : ∀ n k m, ¬ IsCoprime h m.1.1 → w n k m=0) :
    Tendsto (fun n : ℕ =>
      |(∑ k : Fin (R n+1), ∑ m : Part48b.SquarefreeModuli K k.val,
          w n k m*(residueCount n m.1.1 (-h):ℝ)) -
        (∑ k : Fin (R n+1), ∑ m : Part48b.SquarefreeModuli K k.val,
          w n k m*localModel n m.1.1)| * (z n:ℝ) / (Iq K n:ℝ)) atTop (𝓝 0) := by
  let E (n : ℕ) : ℝ :=
    |(∑ k : Fin (R n+1), ∑ m : Part48b.SquarefreeModuli K k.val,
        w n k m*(residueCount n m.1.1 (-h):ℝ)) -
      (∑ k : Fin (R n+1), ∑ m : Part48b.SquarefreeModuli K k.val,
        w n k m*localModel n m.1.1)|
  let q : ℝ := qK K
  let g (n : ℕ) := 2*(E n / q^n * (n:ℝ)^2)
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa only [g,mul_zero] using
      (shifted_polynomial_sieve_error_vanishes 2 B R Rpos room h w W0 hW support).const_mul 2
  change Tendsto (fun n => E n*(z n:ℝ)/(Iq K n:ℝ)) atTop (𝓝 0)
  apply squeeze_zero' (Eventually.of_forall fun n => by dsimp [E]; positivity) _ hg
  filter_upwards [hz,eventually_ge_atTop (1:ℕ)] with n hzn hn
  have qp : 0<q^n := pow_pos (qK_cast_pos (K:=K)) _
  have e0 : 0≤E n := abs_nonneg _
  have low : q^n≤2*((n:ℝ)*(Iq K n:ℝ)) := by
    dsimp [q]
    exact_mod_cast Iq_lower_bound (K:=K) hn
  have Ip : 0<(Iq K n:ℝ) := by
    by_contra! ip
    have t := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) n) ip
    linarith only [low,qp,t]
  have r : (z n:ℝ)≤n := by exact_mod_cast hzn
  have H : E n*(z n:ℝ)/(Iq K n:ℝ) ≤ (2*(E n*(n:ℝ)^2))/q^n := by
    apply (div_le_div_iff₀ Ip qp).mpr
    calc
      _ ≤ E n*(n:ℝ)*q^n := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left r e0) qp.le
      _ ≤ E n*(n:ℝ)*(2*((n:ℝ)*(Iq K n:ℝ))) := mul_le_mul_of_nonneg_left low (by positivity)
      _ = _ := by ring
  apply H.trans_eq
  dsimp [g]
  ring

end SuperPolyChar2.Part52PrimeBudget

#print axioms SuperPolyChar2.Part52PrimeBudget.scaledBudget_simplify
#print axioms SuperPolyChar2.Part52PrimeBudget.budget_vanishes
#print axioms SuperPolyChar2.Part52PrimeBudget.shifted_sieve_error_vanishes
#print axioms SuperPolyChar2.Part52PrimeBudget.shifted_polynomial_sieve_error_vanishes
#print axioms SuperPolyChar2.Part52PrimeBudget.shifted_sieve_error_relative_to_prime_scale
