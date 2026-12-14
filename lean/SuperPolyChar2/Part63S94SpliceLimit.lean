import SuperPolyChar2.Part63S94SpliceSupport

/-! Glue the verified Case 2 into the S94 collar. Case 1 and the true
divisor-pair errors remain visibly quantified inputs. The single compact
signed-box obligation is not claimed here. -/

namespace SuperPolyChar2.Part63.S94Splice
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
open S86CaseTwo
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

def lightActualCollar (x : ℝ) (n : ℕ) (F : K[X]) : ℝ :=
  if (2:ℝ)/5*n < ((smoothPart ((1/x)*n) F).natDegree:ℝ)
  then 0 else movingSmoothCollar n (s86SmoothDegreeWeight x n) F

omit [CharP K 2] in
theorem actual_light_heavy (x : ℝ) (n : ℕ) (h : K[X]) :
    movingGatedBracket n h (movingSmoothCollar n (s86SmoothDegreeWeight x n)) (fixedGammaUnnormalized n) =
      movingGatedBracket n h (lightActualCollar x n) (fixedGammaUnnormalized n) +
      movingGatedBracket n h (heavyActualCollar (1/x) n) (fixedGammaUnnormalized n) := by
  unfold movingGatedBracket
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro F _
  unfold lightActualCollar heavyActualCollar
  rw [one_div_one_div]
  by_cases hF : IsCoprime h F.val <;> by_cases H : (2:ℝ)/5*n < ((smoothPart ((1/x)*n) F.val).natDegree:ℝ) <;>
    simp only [hF,H,ite_true,ite_false,zero_mul,zero_add,add_zero]

def expAbsorptionConst : ℝ := ((100:ℝ)/3)*(Real.log 2)⁻¹

theorem expAbsorptionConst_pos : 0<expAbsorptionConst := by
  unfold expAbsorptionConst
  exact mul_pos (by norm_num) (inv_pos.mpr (Real.log_pos (by norm_num)))

theorem rate_pos {x : ℝ} (hx : 1<x) : 0<smoothCollarRate x :=
  div_pos (Real.log_pos hx) (Real.rpow_pos_of_pos (lt_trans zero_lt_one hx) _)

/-- The stronger Case 2 exponential is absorbed without modifying the
already fixed S86 endpoint scale. The constant is numerical. -/
theorem exp_absorb {x : ℝ} (hx : 2≤x) :
    Real.exp (-(3:ℝ)/(100*(1/x))) ≤ expAbsorptionConst*smoothCollarRate x := by
  have x0 : 0<x := (by norm_num : (0:ℝ)<2).trans_le hx
  have x1 : 1≤x := (by norm_num : (1:ℝ)≤2).trans hx
  have L0 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have L := Real.log_le_log (by norm_num : (0:ℝ)<2) hx
  have E : smoothCollarExponent≤1 := by
    have s : 1≤Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    unfold smoothCollarExponent
    linarith only [s]
  have p : 0<x^smoothCollarExponent := Real.rpow_pos_of_pos x0 _
  have P : x^smoothCollarExponent≤x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le x1 E
  have a : 0<(3:ℝ)*x/100 := by positivity
  have e : (3:ℝ)*x/100≤Real.exp ((3:ℝ)*x/100) := by
    have H := Real.add_one_le_exp ((3:ℝ)*x/100)
    linarith only [H]
  have invBound : 1/x≤(Real.log 2)⁻¹*smoothCollarRate x := calc
    _ ≤ 1/(x^smoothCollarExponent) := one_div_le_one_div_of_le p P
    _ = (Real.log 2 / x^smoothCollarExponent) / Real.log 2 := by field_simp
    _ ≤ (Real.log x / x^smoothCollarExponent) / Real.log 2 :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right L p.le) L0.le
    _ = _ := by unfold smoothCollarRate; ring
  have e₁ : -(3:ℝ)/(100*(1/x)) = -((3:ℝ)*x/100) := by field_simp
  calc
    _ = 1/Real.exp ((3:ℝ)*x/100) := by rw [e₁,Real.exp_neg,one_div]
    _ ≤ 1/((3:ℝ)*x/100) := one_div_le_one_div_of_le a e
    _ = ((100:ℝ)/3)*(1/x) := by field_simp
    _ ≤ _ := by
      unfold expAbsorptionConst
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left invBound (by norm_num)

theorem scale_pos {n : ℕ} {h : K[X]} (ha : MovingPrimePower.Admissible n h) :
    0<s86MovingScale n h := by
  have q0 : 0<(qK K:ℝ) := by exact_mod_cast
    (lt_of_lt_of_le (by decide : 0<2) (two_le_qK (K:=K)))
  have S0 : 0<movingSingular h := (by norm_num : (0:ℝ)<1/9).trans_le (movingSingular_ge_ninth ha.2.2)
  exact mul_pos (pow_pos q0 _) S0

/-- The precise Case 1 interface. An absolute-mass Case 1 estimate is
stronger; the gate, light threshold, fixed Gamma and scaling are fixed. -/
def CaseOneEstimate (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ x : ℝ, 20000<x → ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], MovingPrimePower.Admissible n h →
      |movingGatedBracket n h (lightActualCollar x n) (fixedGammaUnnormalized n)| /
        s86MovingScale n h ≤ C*smoothCollarRate x

/-- Pure CRT on (H,g), reciprocal corner on (H,u), (H,reverse u) and
(H,H). This is the actual composed error and not a bound on free kernels. -/
def DivisorShellEstimate (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000<x → ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], MovingPrimePower.Admissible n h →
      |divisorShell x n h|/s86MovingScale n h ≤ ε

theorem caseTwo_at_smooth_rate :
    ∃ C : ℝ, 0≤C ∧ ∀ x : ℝ, 20000<x → ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], MovingPrimePower.Admissible n h →
        |movingGatedBracket n h (heavyActualCollar (1/x) n) (fixedGammaUnnormalized n)| /
          s86MovingScale n h ≤ C*smoothCollarRate x := by
  obtain ⟨C,c0,HC⟩ := s86_caseTwo_signed_uniform (K:=K)
  refine ⟨C*expAbsorptionConst,mul_nonneg c0.le expAbsorptionConst_pos.le,?_⟩
  intro x hx
  have h2 : 2≤x := (by norm_num : (2:ℝ)≤20000).trans hx.le
  have h1 : 1≤x := (by norm_num : (1:ℝ)≤2).trans h2
  have xp : 0<x := lt_of_lt_of_le zero_lt_one h1
  have d1 : 1/x≤1 := (div_le_iff₀ xp).mpr (by simpa only [one_mul] using h1)
  filter_upwards [HC (1/x) (one_div_pos.mpr xp) d1] with n H
  intro h hh
  exact (H h hh).trans ((mul_le_mul_of_nonneg_left (exp_absorb h2) c0.le).trans_eq (by ring))

theorem normalized_splice_bound {x : ℝ} {n : ℕ} (hn : 0<n) {h : K[X]}
    (ha : MovingPrimePower.Admissible n h) :
    dist (MovingPrimePower.gated n h / s86MovingScale n h)
      (s86MovingCompact x n h / s86MovingScale n h) ≤
      2*(|movingGatedBracket n h (lightActualCollar x n) (fixedGammaUnnormalized n)|/s86MovingScale n h +
        |movingGatedBracket n h (heavyActualCollar (1/x) n) (fixedGammaUnnormalized n)|/s86MovingScale n h) +
      |divisorShell x n h|/s86MovingScale n h := by
  let S := s86MovingScale n h
  let B := movingGatedBracket n h
  let G := fixedGammaUnnormalized (K:=K) n
  let L := B (lightActualCollar x n) G
  let H := B (heavyActualCollar (1/x) n) G
  let R := divisorShell x n h
  have sp : 0<S := scale_pos ha
  rw [Real.dist_eq,←sub_div,actual_splice x hn ha.2.1,actual_light_heavy x n h,
    abs_div,abs_of_pos sp]
  change |-2*(L+H)+R|/S ≤ 2*(|L|/S+|H|/S)+|R|/S
  have A := abs_add_le (-2*(L+H)) R
  have Bnd := abs_add_le L H
  rw [abs_mul,show |(-2:ℝ)|=2 by norm_num] at A
  have num : |-2*(L+H)+R| ≤ 2*(|L|+|H|)+|R| :=
    A.trans (add_le_add (mul_le_mul_of_nonneg_left Bnd (by norm_num)) (le_refl _))
  calc
    _ ≤ (2*(|L|+|H|)+|R|)/S := div_le_div_of_nonneg_right num sp.le
    _ = _ := by ring

/-- Every admissible moving h is treated uniformly. Only the actual light
case and four divisor-pair remainder estimates are inputs. -/
theorem uniform_actual_collar (HC : CaseOneEstimate K) (HS : DivisorShellEstimate K) :
    ∃ C : ℝ, 0<C ∧ ∀ x : ℝ, 20000<x → ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], MovingPrimePower.Admissible n h →
        dist (MovingPrimePower.gated n h / s86MovingScale n h)
          (s86MovingCompact x n h / s86MovingScale n h) ≤ C*smoothCollarRate x := by
  obtain ⟨C1,c1,H1⟩ := HC
  obtain ⟨C2,c2,H2⟩ := caseTwo_at_smooth_rate (K:=K)
  refine ⟨2*(C1+C2)+1,by positivity,?_⟩
  intro x hx
  have pr : 0<smoothCollarRate x := rate_pos ((by norm_num : (1:ℝ)<20000).trans hx)
  filter_upwards [H1 x hx,H2 x hx,HS x hx _ pr,eventually_ge_atTop (1:ℕ)] with n Hn1 Hn2 HnR hn
  intro h ha
  apply (normalized_splice_bound (x:=x) hn ha).trans
  have H1' := Hn1 h ha
  have H2' := Hn2 h ha
  have HR' := HnR h ha
  apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add H1' H2') (by norm_num)) HR').trans_eq
  ring

theorem moving_estimates_of_splice
    (compact : ∀ x : ℝ, 20000<x → ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], MovingPrimePower.Admissible n h →
        dist (s86MovingCompact x n h / s86MovingScale n h) 1 < ε)
    (HC : CaseOneEstimate K) (HS : DivisorShellEstimate K) : S86MovingEstimates K := by
  obtain ⟨C,_,H⟩ := uniform_actual_collar HC HS
  exact ⟨compact,⟨C,H⟩⟩

end
end SuperPolyChar2.Part63.S94Splice

#print axioms SuperPolyChar2.Part63.S94Splice.actual_light_heavy
#print axioms SuperPolyChar2.Part63.S94Splice.exp_absorb
#print axioms SuperPolyChar2.Part63.S94Splice.uniform_actual_collar
#print axioms SuperPolyChar2.Part63.S94Splice.moving_estimates_of_splice

