import SuperPolyChar2.Part52DyadicDenominator
import SuperPolyChar2.Part52PrimeBudget

/-! # Positive asymptotic mass on admissibly rough prime shifts -/
namespace SuperPolyChar2.Part52DyadicLimit
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Real
open Part52DyadicDenominator Part52PrimeAverage Part52PrimeSieveError
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

open Filter
open scoped Topology

/-- Once the dyadic depth and the sublinear support satisfy their
elementary schedule inequalities, the actual denominator is bounded
below on the prime-count-over-cutoff scale. -/
theorem actual_denominator_eventually {h : K[X]} (h0 : h≠0)
    (R z k : ℕ→ℕ)
    (Rpos : ∀ᶠ n in atTop, 0<R n) (room : ∀ᶠ n in atTop, 6*R n≤n)
    (support : ∀ᶠ n in atTop, 4*(k n+2)*z n≤R n)
    (hz : ∀ᶠ n in atTop, max 2 (h.natDegree+1)≤z n)
    (zle : ∀ᶠ n in atTop, z n≤n)
    (small : ∀ᶠ n in atTop,
      let E := (4/3:ℝ)*Real.exp 12*(1/2:ℝ)^(2*k n+2); Real.exp E*E≤1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,
      c*(Iq K n:ℝ)/(z n:ℝ) ≤ roughPrimeCount h n (z n) := by
  let c := Real.exp (-(Real.log ((max 2 (h.natDegree+1):ℕ):ℝ)+16))
  have cp : 0<c := Real.exp_pos _
  refine ⟨c/4,by positivity,?_⟩
  have cut : Tendsto Part52PrimeBudget.cubeCut atTop atTop := by
    unfold Part52PrimeBudget.cubeCut
    exact (tendsto_nat_floor_atTop (α:=ℝ)).comp
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop)
  have van := Part52PrimeBudget.budget_vanishes (K:=K) 2 R room
  have tiny := (tendsto_order.mp van).2 (c/40) (by positivity)
  filter_upwards [Rpos,room,support,hz,zle,small,cut.eventually_ge_atTop 1,tiny,
    eventually_ge_atTop (1:ℕ)] with n rn ro su hn zn sk tn Ti np
  let Q : ℝ := (qK K:ℝ)^n
  let S := scaledBudget K (R n) (Part52PrimeBudget.cubeCut n) n
  let Z : ℝ := z n
  let N : ℝ := n
  let I : ℝ := Iq K n
  have Qp : 0<Q := pow_pos (qK_cast_pos (K:=K)) _
  have Zp : 0<Z := by
    dsimp [Z]
    exact_mod_cast (show 0<z n by omega)
  have ZN : Z≤N := by dsimp [Z,N]; exact_mod_cast zn
  have N1 : 1≤N := by dsimp [N]; exact_mod_cast np
  have S0 : 0≤S := by
    have T1 : (1:ℝ)≤Part52PrimeBudget.cubeCut n := by exact_mod_cast tn
    have rate0 : 0≤Part52PrimeAverage.rate K (Part52PrimeBudget.cubeCut n) := by
      unfold Part52PrimeAverage.rate
      exact mul_nonneg (by positivity) (sub_nonneg.mpr
        ((div_le_iff₀ (by positivity : 0<112*(Part52PrimeBudget.cubeCut n:ℝ))).mpr
          (by linarith)))
    unfold S scaledBudget Part52PrimeAverage.sqrtCost
    positivity
  have budget : S*N^2≤(c/40)*Q := by
    change S/Q*N^2 < c/40 at Ti
    rw [div_mul_eq_mul_div] at Ti
    exact (div_le_iff₀ Qp).mp Ti.le
  have lower : Q≤2*(N*I) := by
    dsimp [Q,N,I]
    exact_mod_cast Iq_lower_bound (K:=K) np
  have size : (2*Z+3)*Z≤5*N^2 := by
    calc
      _ ≤ (5*N)*N := mul_le_mul (by linarith only [ZN,N1]) ZN Zp.le (by linarith)
      _ = _ := by ring
  have error : ((2*Z+3)*S)*Z ≤ N*I*c/4 := by
    calc
      _ = ((2*Z+3)*Z)*S := by ring
      _ ≤ (5*N^2)*S := mul_le_mul_of_nonneg_right size S0
      _ = 5*(S*N^2) := by ring
      _ ≤ 5*((c/40)*Q) := mul_le_mul_of_nonneg_left budget (by norm_num)
      _ ≤ 5*((c/40)*(2*(N*I))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lower (by positivity)) (by norm_num)
      _ = _ := by ring
  let count : ℝ := roughPrimeCount h n (z n)
  have H := actual_rough_denominator rn tn ro su h0 hn sk
  change N*I*(c/(2*Z))-(2*Z+3)*S ≤ N*count at H
  have main := mul_le_mul_of_nonneg_right H Zp.le
  have id : (N*I*(c/(2*Z))-(2*Z+3)*S)*Z =
      N*I*c/2-((2*Z+3)*S)*Z := by
    field_simp [Zp.ne']
  rw [id] at main
  change (c/4)*I/Z ≤ count
  apply (div_le_iff₀ Zp).mpr
  have step : N*((c/4)*I)≤N*(count*Z) := by linarith only [main,error]
  exact le_of_mul_le_mul_left step (by linarith)

end SuperPolyChar2.Part52DyadicLimit

#print axioms SuperPolyChar2.Part52DyadicLimit.actual_denominator_eventually

