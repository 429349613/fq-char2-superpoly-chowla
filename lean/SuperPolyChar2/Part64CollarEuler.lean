import SuperPolyChar2.Part64CollarPair

/-!
# Common mixed-scale Euler main and zero-main paired splices

Only the two finite differences near the origin matter for the leading
mass. At scales n-1 and n their values are both 1 in the library's
unnormalized weights, hence the leading normalized density is exactly
the old finite-place singular series after division by n(n-1).
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open Char2Chowla.Part27a1
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S94Ch3 SuperPolyChar2.Part63.S94Splice
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option maxHeartbeats 900000

private theorem diff_abs {n : ℕ} {w : ℕ→ℝ} (h : Companion n w) (i : ℕ) :
    |EulerSummation.diff w i| ≤ n := by
  unfold EulerSummation.diff
  have e : |w i-w (i+1)| ≤ |w i| + |w (i+1)| := by simpa using abs_sub_le (w i) 0 (w (i+1))
  exact e.trans ((add_le_add (h.2 i) (h.2 (i+1))).trans_eq (by ring))

/-- The shared low rectangle condition: constant product of differences
until a macroscopic degree. It includes a zero shoulder on either side. -/
def EulerPlateau (n : ℕ) (w v : ℕ→ℝ) (t : ℝ) : Prop :=
  ∀ i j : ℕ, i+j<n/5 → EulerSummation.diff w i*EulerSummation.diff v j = t

theorem ideal_plateau_bound {n : ℕ} {H : K[X]} (hn : 0<n) (ha : Admissible n H)
    {w v : ℕ→ℝ} (hw : Companion n w) (hv : Companion n v) {t : ℝ} (ht : |t| ≤ 1)
    (plateau : EulerPlateau n w v t) :
    |idealWeighted n H w v - t*movingSingular H| ≤
      ((n:ℝ)^2+2)*Real.exp (ch1EulerConst K*(n:ℝ)^((1:ℝ)/4))/(ch2EulerR K)^(n/5) := by
  let R := ch2EulerR K
  let T := Real.exp (ch1EulerConst K*(n:ℝ)^((1:ℝ)/4))
  let Δ := EulerSummation.diff w
  let Θ := EulerSummation.diff v
  let A := ch1Cum H
  let S := range (n+1)
  have r1 : 1<R := ch2_eulerR_pos (K:=K)
  have r₀ : 0<R := zero_lt_one.trans r1
  rw [ideal_eq_raw ha.1.ne_zero, ch1_raw_sbp ha.1.ne_zero _ _ hw.1 hv.1]
  change |(∑ i∈S,∑ j∈S, Δ i*Θ j*A i j)-t*movingSingular H| ≤ _
  let Z := ∑ i∈S,∑ j∈S,A i j
  have eq : (∑ i∈S,∑ j∈S, Δ i*Θ j*A i j)-t*Z =
      ∑ i∈S,∑ j∈S,(Δ i*Θ j-t)*A i j := by
    unfold Z
    simp only [mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have per (i j : ℕ) :
      |(Δ i*Θ j-t)*A i j| * R^(n/5) ≤ ((n:ℝ)^2+1)*(|A i j| * R^(i+j)) := by
    by_cases hh : i+j<n/5
    · rw [show Δ i*Θ j=t from plateau i j hh,sub_self,zero_mul,abs_zero,zero_mul]
      positivity
    · rw [abs_mul,mul_assoc]
      apply mul_le_mul _ (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ r1.le (le_of_not_gt hh)) (abs_nonneg _)) (by positivity) (by positivity)
      apply (show |Δ i*Θ j-t| ≤ |Δ i*Θ j| + |t| from by
        simpa using abs_sub_le (Δ i*Θ j) 0 t).trans
      rw [abs_mul,pow_two]
      exact add_le_add
        (mul_le_mul (diff_abs hw i) (diff_abs hv j) (abs_nonneg _) (Nat.cast_nonneg _)) ht
  have e1 : |(∑ i∈S,∑ j∈S, Δ i*Θ j*A i j)-t*Z| ≤ ((n:ℝ)^2+1)*T/R^(n/5) := by
    rw [eq]
    apply (le_div_iff₀ (pow_pos r₀ _)).mpr
    apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (pow_nonneg r₀.le _)).trans
    rw [sum_mul]
    have hs : (∑ i∈S, |∑ j∈S,(Δ i*Θ j-t)*A i j| * R^(n/5)) ≤
        ((n:ℝ)^2+1)*(∑ i∈S,∑ j∈S,|A i j| * R^(i+j)) := by
      simp only [mul_sum]
      apply sum_le_sum
      intro i _
      apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (pow_nonneg r₀.le _)).trans
      rw [sum_mul]
      exact sum_le_sum (fun j _ => per i j)
    exact hs.trans (mul_le_mul_of_nonneg_left
      (ch1_euler_weighted_bound ha.1.ne_zero hn.ne' ha.2.1.le) (by positivity))
  have e2 : |t*Z-t*movingSingular H| ≤ T/R^(n/5) := by
    rw [←mul_sub,abs_mul]
    calc
      _ ≤ 1 * (T/R^(n+1)) :=
        mul_le_mul ht (by
          rw [abs_sub_comm]
          exact ch1_jointEuler_tail ha.1.ne_zero ha.2.2 hn.ne' ha.2.1.le)
          (abs_nonneg _) (by norm_num)
      _ ≤ _ := by
        rw [one_mul]
        exact div_le_div_of_nonneg_left (by positivity)
          (pow_pos r₀ _) (pow_le_pow_right₀ r1.le (by omega))
  rw [show (∑ i∈S,∑ j∈S, Δ i*Θ j*A i j)-t*movingSingular H =
      ((∑ i∈S,∑ j∈S,Δ i*Θ j*A i j)-t*Z)+(t*Z-t*movingSingular H) by ring]
  exact ((abs_add_le _ _).trans (add_le_add e1 e2)).trans_eq (by ring)

private theorem euler_envelope_zero {R : ℝ} (r1 : 1<R) (C : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ)^2+2)*Real.exp (C*(n:ℝ)^((1:ℝ)/4))/R^(n/5))
      atTop (𝓝 0) := by
  let L := Real.log R/12
  let D := max C 0
  have l₀ : 0<L := div_pos (Real.log_pos r1) (by norm_num)
  have d₀ : 0≤D := le_max_right _ _
  have r₀ := zero_lt_one.trans r1
  let z := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2:ℕ):ℝ) L l₀).comp tendsto_natCast_atTop_atTop
  have Z : Tendsto (fun n : ℕ => 3*(n:ℝ)^2*Real.exp (-L*n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.rpow_natCast,mul_assoc,mul_zero] using z.const_mul (3:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Z
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop (max (30:ℕ) ⌈(D/L)^2⌉₊)] with n hn
    have N := (le_max_left ..).trans hn
    have n₁ : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    have Dn : (D/L)^2≤n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right (30:ℕ) ⌈(D/L)^2⌉₊).trans hn)
    have dB : D≤Real.sqrt n * L :=
      (div_le_iff₀ l₀).mp ((Real.le_sqrt (div_nonneg d₀ l₀.le) (by positivity)).mpr Dn)
    have expo : C*(n:ℝ)^((1:ℝ)/4) ≤ L*(n:ℝ) := calc
      _ ≤ D*(n:ℝ)^((1:ℝ)/4) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ D*Real.sqrt n := by
        rw [Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n₁ (by norm_num)) d₀
      _ ≤ (Real.sqrt n*L)*Real.sqrt n := mul_le_mul_of_nonneg_right dB (Real.sqrt_nonneg _)
      _ = _ := by rw [show (Real.sqrt n*L)*Real.sqrt n=L*(Real.sqrt n)^2 by ring,Real.sq_sqrt (by positivity)]
    have adm : (n:ℝ)≤6*((n/5:ℕ):ℝ) := by exact_mod_cast (show n≤6*(n/5) by omega)
    have den : Real.exp (2*L*(n:ℝ))≤R^(n/5) := by
      rw [←Real.rpow_natCast,Real.rpow_def_of_pos r₀]
      apply Real.exp_le_exp.mpr
      have rr := mul_le_mul_of_nonneg_left adm (Real.log_pos r1).le
      dsimp only [L]
      linarith only [rr]
    have hn₂ : ((n:ℝ)^2+2) ≤ 3*(n:ℝ)^2 := by nlinarith only [n₁]
    calc
      _ ≤ (3*(n:ℝ)^2)*Real.exp (L*n)/R^(n/5) :=
        div_le_div_of_nonneg_right (mul_le_mul hn₂ (Real.exp_le_exp.mpr expo) (by positivity)
          (by positivity)) (by positivity)
      _ ≤ (3*(n:ℝ)^2)*Real.exp (L*n)/Real.exp (2*L*n) :=
        div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) den
      _ = _ := by
        rw [mul_div_assoc,←Real.exp_sub]
        congr 2
        ring

/-- An actual two-sided divisor pair, normalized by the same finite
Euler singular series as the equal-degree theorem. -/
theorem unequal_pair_plateau_limit (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (ε : ℝ) (e₀ : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
      ∀ w v : ℕ→ℝ, ∀ t : ℝ, Companion n w → Companion n v →
      PairSupport n w v → |t| ≤ 1 → EulerPlateau n w v t →
      dist (movingGatedBracket (n-1) H (movingSmoothDivisor n w) (movingSmoothDivisor n v) /
        scale n H) t < ε := by
  have e : 0<ε/20 := by positivity
  have L := (euler_envelope_zero (ch2_eulerR_pos (K:=K)) (ch1EulerConst K)).eventually (gt_mem_nhds e)
  filter_upwards [unequal_error_small K (ε/20) e,L,eventually_ge_atTop 1] with n KN J N
  intro H ha w v t hw hv supp ht he
  let Q := (qK K:ℝ)^(n-1)
  let σ := movingSingular H
  let B := movingGatedBracket (n-1) H (movingSmoothDivisor n w) (movingSmoothDivisor n v)
  let I := idealWeighted n H w v
  have q₀ : 0<Q := pow_pos (qK_cast_pos (K:=K)) _
  have s₁ : (1:ℝ)/9≤σ := movingSingular_ge_ninth ha.2.2
  have s₀ : 0<σ := by linarith
  have a : |B/Q-I| < ε/20 := KN H ha.1 ha.2.1 w v hw hv supp
  have b : |I-t*σ| < ε/20 := (ideal_plateau_bound (show 0<n by omega) ha hw hv ht he).trans_lt J
  rw [Real.dist_eq]
  change |B/(Q*σ)-t| < ε
  rw [show B/(Q*σ)-t = ((B/Q-I)+(I-t*σ))/σ by field_simp [q₀.ne',s₀.ne']; ring,
    abs_div,abs_of_pos s₀]
  apply (div_lt_iff₀ s₀).mpr
  have bb := abs_add_le (B/Q-I) (I-t*σ)
  have tS := mul_le_mul_of_nonneg_left s₁ e₀.le
  linarith only [a,b,bb,tS,e₀]

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.EulerPlateau
#print axioms SuperPolyChar2.Part64.ideal_plateau_bound
#print axioms SuperPolyChar2.Part64.unequal_pair_plateau_limit