import SuperPolyChar2.Part52Main
import SuperPolyChar2.Part46pSignProportions
import SuperPolyChar2.Part46l4FourierAP
import SuperPolyChar2.Part49eElementaryPrimeShifts

/-! # Sign proportions on prime shifts

The squarefree denominator has a positive limit. Its error term is never
used to estimate the bias conditional on being squarefree.
-/

namespace SuperPolyChar2.ExtensionSigns

open Filter Finset Polynomial Asymptotics Char2Chowla.Part27a1
open Char2Chowla.Part27b2A Part46k Part46p Part47h Part49c
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Prime density of the squarefree support, with the fixed-class input supplied. -/
theorem squarefree_density (h : K[X]) :
    Tendsto (squarefreeMass h) atTop (𝓝 (squarefreeConstant K h)) :=
  squarefree_prime_density h (Part46l4.fixed_prime_AP h)

omit [CharP K 2] in
private theorem sign_eq (h : K[X]) {s : ℤ} (hs : s = 1 ∨ s = -1) (n : ℕ) :
    signMass s h n = (squarefreeMass h n + (s:ℝ) * primeMean muK h n) / 2 := by
  obtain ⟨H, D⟩ := sign_mass_identities h n
  change signMass 1 h n - signMass (-1) h n = primeMean muK h n at D
  rcases hs with rfl | rfl <;> push_cast <;> linarith only [H,D]

/-- Each nonzero Möbius value has limiting prime density half the Euler product. -/
theorem mobius_sign_density {h : K[X]} (h0 : h ≠ 0) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Tendsto (signMass s h) atTop (𝓝 (squarefreeConstant K h / 2)) := by
  have H := ((squarefree_density h).add
    ((Part49e.mobius_fixed_prime_shift h0).2.const_mul (s:ℝ))).div_const 2
  rw [mul_zero, add_zero] at H
  exact H.congr' (Eventually.of_forall fun n => (sign_eq h hs n).symm)

/-- The conditional bias has the same decay order as the signed prime mean. -/
theorem mobius_conditional_sign {h : K[X]} (h0 : h ≠ 0) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ((fun n => conditionalSign s h n - 1/2) =O[atTop] fastRate) ∧
    Tendsto (conditionalSign s h) atTop (𝓝 (1/2:ℝ)) := by
  let c := squarefreeConstant K h
  have cp : 0 < c := squarefreeConstant_pos h
  have D : Tendsto (squarefreeMass h) atTop (𝓝 c) := squarefree_density h
  have O : (fun n => conditionalSign s h n - 1/2) =O[atTop] primeMean muK h := by
    apply IsBigO.of_bound (1/c)
    filter_upwards [D.eventually_const_lt (show c/2 < c by linarith)] with n lo
    have pos : 0 < squarefreeMass h n := by linarith
    have ident : conditionalSign s h n - 1/2 =
        (s:ℝ) * primeMean muK h n / (2*squarefreeMass h n) := by
      rw [conditionalSign, sign_eq h hs n]
      field_simp
      ring
    have su : |(s:ℝ)| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ident, abs_div, abs_mul, su, one_mul,
      abs_of_pos (show 0 < 2*squarefreeMass h n by positivity), one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) cp (by linarith)
  refine ⟨O.trans (Part49e.mobius_fixed_prime_shift h0).1, ?_⟩
  have H := (mobius_sign_density h0 hs).div D cp.ne'
  rw [show squarefreeConstant K h / 2 / c = (1/2:ℝ) from by
    change c / 2 / c = _
    field_simp] at H
  exact H

/-- Proportion among all degree-n primes, without a squarefree restriction. -/
noncomputable def liouvilleSign (s : ℤ) (h : K[X]) (n : ℕ) : ℝ :=
  primeMass K n fun P => lambdaK (P+h) = s

private theorem liouville_sign_eq (h : K[X]) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {n : ℕ} (hn : h.natDegree < n) :
    liouvilleSign s h n - 1/2 = (s:ℝ) * primeMean lambdaK h n / 2 := by
  let S := monicIrredFinsetK K n
  have hp : 0 < (Iq K n:ℝ) := by
    have lo := Iq_lower_bound (K:=K) (show 1 ≤ n by omega)
    have p := pow_pos (Fintype.card_pos (α:=K)) n
    by_contra! b
    have z : Iq K n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast b)
    rw [z, mul_zero, mul_zero] at lo
    exact (not_le_of_gt p) lo
  have loc (P : K[X]) (hP : P ∈ S) :
      2 * (if lambdaK (P+h) = s then (1:ℤ) else 0) =
        1 + s * lambdaK (P+h) := by
    have pd := (mem_monicIrredFinsetK_iff.mp hP).2.2
    have ne : P+h ≠ 0 := by
      intro eq
      have d := congrArg natDegree (eq_neg_of_add_eq_zero_left eq)
      rw [natDegree_neg, pd] at d
      omega
    have H : lambdaK (P+h) = 1 ∨ lambdaK (P+h) = -1 := by
      rw [lambdaK, ite_eq_right ne]
      exact neg_one_pow_eq_or ..
    rcases hs with rfl | rfl <;> rcases H with H | H <;> norm_num [H]
  have T : 2 * ((S.filter (fun P => lambdaK (P+h) = s)).card:ℤ) =
      (Iq K n:ℤ) + s * ∑ P ∈ S, lambdaK (P+h) := by
    have E := sum_congr rfl loc
    rw [← mul_sum, sum_boole, sum_add_distrib, ← mul_sum] at E
    simpa only [sum_const, nsmul_eq_mul, mul_one, S, Iq] using E
  have TR : 2 * ((S.filter (fun P => lambdaK (P+h) = s)).card:ℝ) =
      (Iq K n:ℝ) + (s:ℝ) * ((∑ P ∈ S, lambdaK (P+h):ℤ):ℝ) := by
    exact_mod_cast T
  unfold liouvilleSign primeMass primeMean
  dsimp [S] at TR
  field_simp
  rw [mul_comm _ (2:ℝ)]
  apply sub_eq_of_eq_add'
  convert TR using 1
  congr 5

/-- Liouville signs on the full shifted prime layer are equidistributed. -/
theorem liouville_sign_density {h : K[X]} (h0 : h ≠ 0) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ((fun n => liouvilleSign s h n - 1/2) =O[atTop] fastRate) ∧
    Tendsto (liouvilleSign s h) atTop (𝓝 (1/2:ℝ)) := by
  have O : (fun n => liouvilleSign s h n - 1/2) =O[atTop] primeMean lambdaK h := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_gt_atTop h.natDegree] with n hn
    have su : |(s:ℝ)| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [Real.norm_eq_abs, Real.norm_eq_abs, liouville_sign_eq h hs hn, abs_div, abs_mul,
      su, one_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_nonneg (primeMean lambdaK h n)]
  obtain ⟨B,T⟩ := Part49e.liouville_fixed_prime_shift h0
  refine ⟨O.trans B, ?_⟩
  have H := (O.trans_tendsto T).add_const (1/2:ℝ)
  simpa only [sub_add_cancel, zero_add] using H


open Part52DyadicCoefficients Part52DyadicBrackets Part52LocalDensity
open Part52DyadicDenominator Part52DyadicModel Part52DyadicPrimeError
open Part52DyadicSigned Part52DyadicPrimeGap Part52PrimeBudget Part52PrimeSieveError

/-- Transfer the additive errors to relative error with no unknown constants. -/
private theorem relative_error {I V Z N Q C A U M G B t : ℝ}
    (ip : 0 < I) (zp : 0 < Z) (np : 0 < N) (qp : 0 < Q) (cp : 0 < C)
    (low : C/Z ≤ V) (zn : Z ≤ N) (qi : Q ≤ 2*(N*I))
    (ga : 0 ≤ U-A) (gap : U-A ≤ G) (err : |U-I*M| ≤ B)
    (v : V ≤ M) (up : M ≤ V*(1+t)) :
    |A/(I*V)-1| ≤ t + (G*Z/I + 2*(B/Q*N^2))/C := by
  have vp : 0 < V := (div_pos cp zp).trans_le low
  have den := mul_pos ip vp
  have gp : 0 ≤ G := ga.trans gap
  have bp : 0 ≤ B := (abs_nonneg _).trans err
  have cv := (div_le_iff₀ zp).mp low
  have cost : |A-I*V| ≤ (G+B) + I*V*t := by
    have ab := abs_le.mp err
    have l := mul_le_mul_of_nonneg_left v ip.le
    have u := mul_le_mul_of_nonneg_left up ip.le
    apply abs_le.mpr
    constructor <;> linarith only [ab.1,ab.2,l,u,ga,gap,bp,gp]
  have norm : (G+B)/(I*V) ≤ ((G+B)*Z/I)/C := by
    rw [← div_mul_eq_div_div, div_le_div_iff₀ den (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left cv (show 0 ≤ (G+B)*I by positivity)]
  have scale : B*Z/I ≤ 2*(B/Q*N^2) := by
    rw [show 2*(B/Q*N^2) = 2*B*N^2/Q by ring, div_le_div_iff₀ ip qp]
    nlinarith only [mul_le_mul_of_nonneg_left qi (show 0 ≤ B*Z by positivity),
      mul_le_mul_of_nonneg_left zn (show 0 ≤ 2*B*N*I by positivity)]
  rw [div_sub_one den.ne', abs_div, abs_of_pos den]
  calc
    _ ≤ ((G+B)+I*V*t)/(I*V) := div_le_div_of_nonneg_right cost den.le
    _ = t+(G+B)/(I*V) := by rw [add_div, mul_div_cancel_left₀ _ den.ne', add_comm]
    _ ≤ _ := by
      apply add_le_add_right
      apply norm.trans
      apply div_le_div_of_nonneg_right _ cp.le
      rw [add_mul,add_div]
      exact add_le_add le_rfl scale

set_option maxHeartbeats 1800000 in
/-- On any sublinear growing cutoff the true prime count is asymptotic
to the prime count times the product of the admissible local densities. -/
theorem rough_prime_asymptotic {h : K[X]} (h0 : h ≠ 0) (z : ℕ → ℕ)
    (zg : Tendsto z atTop atTop)
    (sub : Tendsto (fun n : ℕ => (z n:ℝ)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (roughPrimeCount h n (z n):ℝ) /
      ((Iq K n:ℝ) * densityProduct h (z n))) atTop (𝓝 1) := by
  obtain ⟨R,k,_,kg,_,rp,room,support,zn⟩ :=
    Part52DyadicSchedule.exists_sublinear_schedule z zg sub
  have hz := zg.eventually_ge_atTop (max 2 (h.natDegree+1))
  let C := Real.exp (-(Real.log ((max 2 (h.natDegree+1):ℕ):ℝ)+16))
  have cp : 0 < C := Real.exp_pos _
  have gap := actualGap_tendsto h0 R z k rp room support hz zn kg
  have B := budget_vanishes (K:=K) 2 R room
  have T := (gapRate_tendsto.comp kg).add ((gap.add (B.const_mul 2)).div_const C)
  simp only [mul_zero, add_zero, zero_div, Function.comp_apply] at T
  have cut : Tendsto cubeCut atTop atTop := by
    unfold cubeCut
    exact (tendsto_nat_floor_atTop (α:=ℝ)).comp
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ T
  filter_upwards [rp,room,support,hz,zn,cut.eventually_ge_atTop 1,eventually_ge_atTop 1]
    with n rn ro su zl zu tn nn
  have N1 : (1:ℝ) ≤ n := by exact_mod_cast nn
  have np : (0:ℝ) < n := by linarith
  have zp : (0:ℝ) < z n := by exact_mod_cast (show 0 < z n by omega)
  have qp : 0 < (qK K:ℝ)^n := by exact_mod_cast pow_pos (Fintype.card_pos (α:=K)) n
  have qi : (qK K:ℝ)^n ≤ 2*((n:ℝ)*(Iq K n:ℝ)) := by exact_mod_cast Iq_lower_bound (K:=K) nn
  have ip : (0:ℝ) < Iq K n := by
    by_contra! bad
    linarith only [qp,qi,mul_nonpos_of_nonneg_of_nonpos np.le bad]
  let U := ∑ P ∈ monicIrredFinsetK K n, actual h (z n) (deep (k n)) (P+h)
  have ga : 0 ≤ U - (roughPrimeCount h n (z n):ℝ) ∧
      U - (roughPrimeCount h n (z n):ℝ) ≤ actualGap h n (z n) (k n) := by
    unfold U roughPrimeCount actualGap
    rw [← sum_boole, ← sum_sub_distrib]
    exact ⟨sum_nonneg fun P _ => sub_nonneg.mpr (actual_bracket h (z n) (k n) (P+h)).2,
      sum_le_sum fun P _ => sub_le_sub_left (actual_bracket h (z n) (k n) (P+h)).1 _⟩
  have err : |U - (Iq K n:ℝ)*model h (z n) (deep (k n))| ≤
      scaledBudget K (R n) (cubeCut n) n := by
    apply le_trans _ (prime_model_error rn tn ro su h (deep (k n)) (fun _ _ => le_rfl))
    exact le_mul_of_one_le_left (abs_nonneg _) N1
  rw [Real.norm_eq_abs]
  exact relative_error ip zp np qp cp (density_bounds h0 zl).1 (by exact_mod_cast zu)
    qi ga.1 ga.2 err (bin_model_gap h (z n) (k n)).1
    (Part52PrimeStripMass.upper_model_le h (z n) (k n))

end SuperPolyChar2.ExtensionSigns
