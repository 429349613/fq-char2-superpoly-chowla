import SuperPolyChar2.Part63S86CaseOneCoeff
namespace SuperPolyChar2.Part63.S86.CaseOne
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part52BinMoments SuperPolyChar2.Part52JointBinBound
open SuperPolyChar2.Part52BinnedEventPolynomial SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52InputBins SuperPolyChar2.Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]


open Filter
open scoped Topology

/-- Endpoint error margin. The large constant is paid before the n limit:
for each fixed x we lose at most half the saved prime degree. -/
def DiscrepancyPaid (K : Type*) [Field K] [Fintype K] (x : ℝ) (n : ℕ) : Prop :=
  ∀ (m r d : ℕ), m ≤ n → r ≤ ⌊x⌋₊ → d ≤ n →
    (n:ℝ) * ((m+1:ℝ)*tagBudget K x n*(((m:ℝ)+1+d)^r + r*(m:ℝ)*Real.exp 3)
      / (qK K:ℝ)^⌈(n:ℝ)/x⌉₊) ≤ 1/9

variable [CharP K 2]

theorem paid_eventually {x : ℝ} (hx : 20000 < x) :
    ∀ᶠ n : ℕ in atTop, DiscrepancyPaid K x n := by
  let k := ⌊x⌋₊
  let q : ℝ := qK K
  let C := q^(tagHead K x) * (1+Real.exp 3) * (6*x)^(2+k)
  have hx' : 0 < x := by linarith
  have hq : 1 < q := by unfold q; linarith [qK_cast_ge_two (K:=K)]
  have hq0 : 0 < q := by linarith
  have hlim : Tendsto (fun j : ℕ => (j:ℝ)^(2+k) / q^j) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt _ hq
  have hc := hlim.const_mul C
  rw [mul_zero] at hc
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hc.eventually_lt_const (by norm_num : (0:ℝ)<1/9))
  filter_upwards [eventually_ge_atTop (⌈2*x*J⌉₊),eventually_ge_atTop (1:ℕ)] with n hn hn1
  let a := ⌈(n:ℝ)/x⌉₊
  let j := a-a/2
  have nj : (n:ℝ) ≤ 2*x*j := by
    have ha : (n:ℝ) ≤ (a:ℝ)*x := (div_le_iff₀ hx').mp (Nat.le_ceil _)
    have he : (a:ℝ) ≤ 2*(j:ℝ) := by
      exact_mod_cast (show a ≤ 2*j by unfold j; omega)
    nlinarith only [ha,mul_le_mul_of_nonneg_right he hx'.le]
  have jj : J ≤ j := by
    have hJ' : (J:ℝ) ≤ (j:ℝ) := le_of_mul_le_mul_left
      ((Nat.ceil_le.mp hn).trans nj) (by positivity : 0 < 2*x)
    exact_mod_cast hJ'
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have j1 : (1:ℝ) ≤ j := by
    have : 0 < j := by
      by_contra! zj
      rw [show j = 0 by omega, Nat.cast_zero,mul_zero] at nj
      linarith
    exact_mod_cast this
  let T := 6*x*j
  have t3 : 3*(n:ℝ) ≤ T := by unfold T; linarith only [nj]
  have t1 : 1 ≤ T := by linarith
  have k2 : 2 ≤ k := by unfold k; apply Nat.le_floor; norm_num; linarith
  intro m r d hm hr hd
  have m' : (m:ℝ) ≤ n := by exact_mod_cast hm
  have d' : (d:ℝ) ≤ n := by exact_mod_cast hd
  have t2 : (m:ℝ)+1+d ≤ T := by linarith
  have t4 : (r:ℝ) ≤ T := by
    have rx : (r:ℝ) ≤ x := (Nat.cast_le.mpr hr).trans (Nat.floor_le hx'.le)
    unfold T
    nlinarith only [rx,hx,mul_le_mul_of_nonneg_left j1 hx'.le]
  have hpoly : ((m:ℝ)+1+d)^r + r*(m:ℝ)*Real.exp 3 ≤ (1+Real.exp 3)*T^k := by
    have rtm : (r:ℝ)*m ≤ T^k := by
      apply le_trans _ (pow_le_pow_right₀ t1 k2)
      rw [sq]
      exact mul_le_mul t4 (by linarith) (by positivity) (by linarith)
    have p := (pow_le_pow_left₀ (by positivity) t2 r).trans (pow_le_pow_right₀ t1 hr)
    rw [add_mul,one_mul,mul_comm (Real.exp 3)]
    exact add_le_add p (mul_le_mul_of_nonneg_right rtm (by positivity))
  have ht : (n:ℝ)*((m:ℝ)+1) ≤ T^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have he : tagBudget K x n / (qK K:ℝ)^a = q^(tagHead K x)/q^j := by
    change q^(tagHead K x + a/2) / q^a = _
    rw [pow_add, div_eq_div_iff (pow_pos hq0 _).ne' (pow_pos hq0 _).ne', mul_assoc,
      ←pow_add,show a/2+j = a by unfold j;omega]
  have hp : 0 ≤ tagBudget K x n / (qK K:ℝ)^a := by rw [he]; positivity
  apply le_trans _ (hJ j jj).le
  calc
    _ = (n:ℝ)*(m+1) * (((m:ℝ)+1+d)^r + r*(m:ℝ)*Real.exp 3) *
        (tagBudget K x n / (qK K:ℝ)^a) := by unfold a;ring
    _ ≤ T^2 * ((1+Real.exp 3)*T^k) * (tagBudget K x n / (qK K:ℝ)^a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul ht hpoly (by positivity) (sq_nonneg T)) hp
    _ = _ := by
      rw [he]
      unfold C T
      rw [pow_add, pow_add, mul_pow, mul_pow]
      ring

end
end SuperPolyChar2.Part63.S86.CaseOne

#print axioms SuperPolyChar2.Part63.S86.CaseOne.paid_eventually