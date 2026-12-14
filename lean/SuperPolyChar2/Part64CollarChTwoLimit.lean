import SuperPolyChar2.Part64CollarChTwoRows

/-! Unequal smooth-column Euler and AP comparison. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open SuperPolyChar2.Part47e SuperPolyChar2.Part46f SuperPolyChar2.Part46h1 SuperPolyChar2.Part63 SuperPolyChar2.Part63.S94Ch3
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK
set_option maxHeartbeats 1300000


private theorem source_degree (b : Bool) (n : ℕ) :
    n-1≤divisorSide b n ∧ divisorSide b n≤ n := by cases b <;> simp [divisorSide]

theorem column_cut_le {b : Bool} {x : ℝ} (hx : 12≤ x) {n : ℕ} (hn : 3≤ n)
    (hnx : x≤ n) :
    let c := ch2SmoothCut x (divisorSide b n)
    2*c≤ n-1 ∧ (c:ℝ)≤(1/2-1/x)*n := by
  intro c
  let k := divisorSide b n
  have kN := source_degree b n
  have x₀ : 0<x := by linarith
  have kN' : (k:ℝ)≤ n := by exact_mod_cast kN.2
  have zero : 0≤(1/2-1/x:ℝ) := by
    have L : 1/x≤1/(12:ℝ) := one_div_le_one_div_of_le (by norm_num) hx
    linarith
  have A : (c:ℝ)≤(1/2-1/x)*n :=
    (Nat.floor_le (mul_nonneg zero (by positivity : 0≤(k:ℝ)))).trans
      (mul_le_mul_of_nonneg_left kN' zero)
  have e : 1 ≤ (n:ℝ)/x := (le_div_iff₀ x₀).mpr (by simpa only [one_mul] using hnx)
  have N : (2:ℝ)*c+1 ≤ n := by
    have F : ((1/2-1/x)*(n:ℝ))=(n:ℝ)/2-(n:ℝ)/x := by ring
    rw [F] at A
    linarith only [A,e]
  have N' : 2*c+1≤ n := by exact_mod_cast N
  exact ⟨by omega,A⟩

theorem column_ideal_exp (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∃ C : ℝ,0<C ∧ ∀ (b : Bool) {x : ℝ} {n : ℕ} {h : K[X]}, 12≤ x → 3≤ n → x≤ n →
      h.Monic → h.natDegree=n →
      let k := divisorSide b n
      let w := s86SmoothDegreeWeight x k
      |Column b n h w/(qK K:ℝ)^(n-1)-(∑ d∈range (k+1),w d*ch2Coeff h d)| ≤
        C*(n:ℝ)^3*(qK K:ℝ)^(-(n:ℝ)/x) := by
  obtain ⟨D,d₀,B⟩ := uniform_column_row (gate_long_column_AP K)
  let q : ℝ := qK K
  have q₀ : 0<q := qK_cast_pos (K:=K)
  have q₁ : 1≤q := by linarith [qK_cast_ge_two (K:=K)]
  refine ⟨6*D*q,by positivity,?_⟩
  intro b x n h hx hn hnx hm hd k w
  let c := ch2SmoothCut x k
  let Q := q^(n-1)
  let Z := Real.sqrt q
  let E := D*(6*(n:ℝ)*Z^n)
  let R := (n:ℝ)/2
  have R₀ : 0≤R := by unfold R; positivity
  have E₀ : 0≤E := by unfold E Z; positivity
  have Q₀ : 0<Q := pow_pos q₀ _
  have Z₁ : 1≤Z := Real.one_le_sqrt.mpr q₁
  have kN := source_degree b n
  have k₀ : 0 < k := by change 0<divisorSide b n; omega
  have kN' : (k:ℝ)≤ n := by exact_mod_cast kN.2
  have N' : (1:ℝ)≤ n := by exact_mod_cast (show 1≤ n by omega)
  obtain ⟨c₁,c₂⟩ := column_cut_le (b:=b) hx hn hnx
  change 2*c ≤ n-1 at c₁
  obtain ⟨_,w0⟩ := ch2_smooth_cut_spec hx k₀
  have wR (d : ℕ) : |w d| ≤ R :=
    ((companion_w x k).2 d).trans (by unfold R; linarith only [kN'])
  have term (d : ℕ) (dc : d≤c) :
      |(∑ M∈monics K d,(muK M:ℝ)*ColumnRow b n h M)-Q*ch2Coeff h d| ≤ q^c*E := by
    rw [ch2Coeff,mul_sum,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    refine (sum_le_sum (g := fun _ => E) (fun M hM => ?_)).trans ?_
    · obtain ⟨mm,dd⟩ := mem_monic_layer.mp hM
      have ed := B b hn hm hd mm (by rw [dd]; omega)
      rw [dd] at ed
      have ex : (3*(d:ℝ)+2)*Z^n+n≤6*(n:ℝ)*Z^n := by
        have nn : (d:ℝ)≤ n := by exact_mod_cast (show d≤ n by change d≤ch2SmoothCut x k at dc; omega)
        have Zp : 1≤Z^n := one_le_pow₀ Z₁
        have p : (n:ℝ)≤ n*Z^n := le_mul_of_one_le_right (by positivity) Zp
        have q := mul_le_mul_of_nonneg_right (show 3*(d:ℝ)+2≤5*n by linarith only [nn,N'])
            (pow_nonneg (zero_le_one.trans Z₁) n)
        linarith only [p,q]
      have eq : (muK M:ℝ)*ColumnRow b n h M -
          Q*(if IsCoprime M h then (muK M:ℝ)/(residueUnitCount M:ℝ) else 0) =
          (muK M:ℝ)*(ColumnRow b n h M -
            (if IsCoprime M h then Q/(residueUnitCount M:ℝ) else 0)) := by
        by_cases hM0 : IsCoprime M h <;> simp only [hM0,ite_true,ite_false,mul_zero] <;> ring
      rw [eq,abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) (show |(muK M:ℝ)| ≤ 1 by exact_mod_cast abs_muK_le_one M)).trans
      exact ed.trans (mul_le_mul_of_nonneg_left ex d₀.le)
    · rw [sum_const,nsmul_eq_mul,S94Corner.monics_card,Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q₁ dc) E₀
  let S := range (k+1)
  have whole : |Column b n h w-Q*(∑ d∈S,w d*ch2Coeff h d)| ≤ (2*n:ℝ)*(R*(q^c*E)) := by
    rw [column_rows,mul_sum,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    have J (d : ℕ) (_ : d∈S) :
        |w d*(∑ M∈monics K d,(muK M:ℝ)*ColumnRow b n h M)-Q*(w d*ch2Coeff h d)| ≤ R*(q^c*E) := by
      by_cases dc : d≤c
      · rw [show ∀ X Y : ℝ, w d*X-Q*(w d*Y) = w d*(X-Q*Y) from fun _ _ => by ring,abs_mul]
        exact mul_le_mul (wR d) (term d dc) (abs_nonneg _) R₀
      · rw [show w d=0 from w0 d (lt_of_not_ge dc),zero_mul,zero_mul,mul_zero,sub_self,abs_zero]
        positivity
    apply (sum_le_sum J).trans
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have e : (S.card:ℝ)=(k:ℝ)+1 := by simp only [S,card_range,Nat.cast_add,Nat.cast_one]
    rw [e]
    linarith only [N',kN']
  have Zq : Z^n=q^((n:ℝ)/2) := by
    unfold Z
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast q₀.le]
    congr 1
    ring
  have Qq : q^c*Z^n/Q ≤ q^(1-(n:ℝ)/x) := by
    rw [Zq,←Real.rpow_natCast q c,←Real.rpow_add q₀]
    unfold Q
    rw [←Real.rpow_natCast q (n-1),←Real.rpow_sub q₀]
    apply Real.rpow_le_rpow_of_exponent_le q₁
    have F : ((1/2-1/x)*(n:ℝ))=(n:ℝ)/2-(n:ℝ)/x := by ring
    have cm : (c:ℝ)≤(1/2-1/x)*n := c₂
    rw [Nat.cast_sub (show 1≤ n by omega),Nat.cast_one]
    rw [F] at cm
    linarith only [cm]
  change |Column b n h w/Q-(∑ d∈S,w d*ch2Coeff h d)| ≤ _
  rw [show Column b n h w/Q-(∑ d∈S,w d*ch2Coeff h d) =
    (Column b n h w-Q*(∑ d∈S,w d*ch2Coeff h d))/Q by field_simp [Q₀.ne'],
    abs_div,abs_of_pos Q₀]
  apply (div_le_div_of_nonneg_right whole Q₀.le).trans
  calc
    _ = (6*D*(n:ℝ)^3)*(q^c*Z^n/Q) := by unfold R E; ring
    _ ≤ (6*D*(n:ℝ)^3)*q^(1-(n:ℝ)/x) :=
      mul_le_mul_of_nonneg_left Qq (by positivity)
    _ = _ := by rw [sub_eq_add_neg,Real.rpow_add q₀,Real.rpow_one]; unfold q; ring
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
    have n₁ : (1:ℝ)≤ n := by exact_mod_cast (show 1≤ n by omega)
    have Dn : (D/L)^2≤ n :=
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


private theorem column_euler_bound {b : Bool} {x : ℝ} (hx : 12≤ x)
    {n : ℕ} (hn : 20≤ n) {H : K[X]} (ha : Admissible n H) :
    let k := divisorSide b n
    let w := s86SmoothDegreeWeight x k
    |(∑ d∈range (k+1),w d*ch2Coeff H d)-movingSingular H| ≤
      ((n:ℝ)^2+2)*Real.exp (ch2EulerConst K*(n:ℝ)^((1:ℝ)/4))/(ch2EulerR K)^(n/5) := by
  intro k w
  let T := Real.exp (ch2EulerConst K*(n:ℝ)^((1:ℝ)/4))
  let R := ch2EulerR K
  let Z (j : ℕ) := ∑ d∈range (j+1), ch2Cum H d
  let M := ∑ d∈range (k+1),w d*ch2Coeff H d
  have Kspan := source_degree b n
  have k₀ : 0 < k := by change 0<divisorSide b n; omega
  have kN : k≤ n := Kspan.2
  have mK : n-1≤ k := Kspan.1
  have r₁ : 1<R := ch2_eulerR_pos (K:=K)
  have r₀ := zero_lt_one.trans r₁
  have n₀ : n≠0 := by omega
  have nR : (20:ℝ)≤ n := by exact_mod_cast hn
  have kR : (k:ℝ)≤ n := by exact_mod_cast kN
  have W := ch2_euler_weighted_bound ha.1.ne_zero n₀ ha.2.1.le
  have L : (∑ d∈range (k+1),|ch2Cum H d| * R^d) ≤ T :=
    (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
      (fun _ _ _=>by positivity)).trans W
  have J : |M-Z k| ≤ (((n:ℝ)/2+1)*T)/R^(n/5) := by
    apply (le_div_iff₀ (pow_pos r₀ _)).mpr
    have h₁ : R^(n/5) ≤ R^(k/3) := pow_le_pow_right₀ r₁.le (by omega)
    calc
      _ ≤ |M-Z k| * R^(k/3) := mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
      _ ≤ (((k:ℝ)/2+1)*(∑ d∈range (k+1), |ch2Cum H d| * R^d)) :=
        ch2_smooth_sbp_tail hx k₀ H r₁.le
      _ ≤ _ := mul_le_mul (by linarith only [kR]) L (by positivity) (by positivity)
  have tail : |Z n-movingSingular H| ≤ T/R^(n/5) := by
    rw [abs_sub_comm]
    exact (ch2_euler_value_tail ha.1.ne_zero ha.2.2 n₀ ha.2.1.le).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos r₀ _) (pow_le_pow_right₀ r₁.le (by omega)))
  have near : |Z k-Z n| ≤ T/R^(n/5) := by
    by_cases kEq : k=n
    · rw [kEq,sub_self,abs_zero]
      positivity
    · have ke : k=n-1 := by omega
      have zn : Z n = Z k + ch2Cum H n := by
        have e : n=k+1 := by omega
        unfold Z
        rw [show n+1=(k+1)+1 by omega,sum_range_succ,←e]
      rw [zn,sub_add_cancel_left,abs_neg]
      have E : |ch2Cum H n| * R^n ≤ T :=
        (single_le_sum (fun d _=>by positivity : ∀ d∈range (n+1),0≤|ch2Cum H d| * R^d)
          (mem_range.mpr (by omega) : n∈range (n+1))).trans W
      exact ((le_div_iff₀ (pow_pos r₀ n)).mpr E).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos r₀ _) (pow_le_pow_right₀ r₁.le (by omega)))
  have p : |Z k-movingSingular H| ≤ T/R^(n/5)+T/R^(n/5) := (abs_sub_le _ _ _).trans
    (add_le_add near tail)
  change |M-movingSingular H| ≤ _
  apply ((abs_sub_le _ _ _).trans (add_le_add J p)).trans
  rw [show (((n:ℝ)/2+1)*T)/R^(n/5)+(T/R^(n/5)+T/R^(n/5)) =
    ((n:ℝ)/2+3)*(T/R^(n/5)) by ring,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [nR]) (by positivity)

private theorem AP_envelope_small (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (C : ℝ) {x ε : ℝ} (x₀ : 0<x) (e₀ : 0<ε) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^3*(qK K:ℝ)^(-(n:ℝ)/x) < ε := by
  let b := Real.log (qK K)/x
  have q₁ : 1<(qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  have b₀ : 0<b := div_pos (Real.log_pos q₁) x₀
  have L := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((3:ℕ):ℝ) b b₀).comp tendsto_natCast_atTop_atTop
  have Y : Tendsto (fun n : ℕ=>C*(n:ℝ)^3*Real.exp (-b*n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.rpow_natCast,mul_assoc,mul_zero] using L.const_mul C
  filter_upwards [Y.eventually (gt_mem_nhds e₀)] with n H
  rw [Real.rpow_def_of_pos (qK_cast_pos (K:=K)),show Real.log (qK K)*(-(n:ℝ)/x) = -b*n
    by unfold b; ring]
  exact H

theorem unequal_ch2_both (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {x ε : ℝ} (hx : 20000<x) (e₀ : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H → ∀ b : Bool,
      dist (Column b n H (s86SmoothDegreeWeight x (divisorSide b n))/scale n H) 1 < ε := by
  obtain ⟨C,c₀,P⟩ := column_ideal_exp K
  have pε : 0<ε/20 := by positivity
  have x₀ : 0<x := by linarith
  have L := (euler_envelope_zero (ch2_eulerR_pos (K:=K)) (ch2EulerConst K)).eventually (gt_mem_nhds pε)
  filter_upwards [L,AP_envelope_small K C x₀ pε, eventually_ge_atTop 20,
    eventually_ge_atTop ⌈x⌉₊] with n E A N X
  intro H ha b
  let q := (qK K:ℝ)^(n-1)
  let σ := movingSingular H
  let k := divisorSide b n
  let w := s86SmoothDegreeWeight x k
  let col := Column b n H w
  let I := ∑ d∈range (k+1),w d*ch2Coeff H d
  have σ₁ : (1:ℝ)/9≤σ := movingSingular_ge_ninth ha.2.2
  have σ₀ : 0<σ := by linarith
  have q₀ : 0<q := pow_pos (qK_cast_pos (K:=K)) _
  have c : |col/q-I| < ε/20 :=
    (P b (by linarith only [hx] : 12≤ x) (show 3≤ n by omega) (Nat.ceil_le.mp X) ha.1 ha.2.1).trans_lt A
  have i : |I-σ| < ε/20 := (column_euler_bound (b:=b) (by linarith only [hx]) N ha).trans_lt E
  rw [Real.dist_eq]
  change |col/(q*σ)-1| < ε
  rw [show col/(q*σ)-1=((col/q-I)+(I-σ))/σ by field_simp [q₀.ne',σ₀.ne']; ring,
    abs_div,abs_of_pos σ₀]
  apply (div_lt_iff₀ σ₀).mpr
  have B := abs_add_le (col/q-I) (I-σ)
  have h := mul_le_mul_of_nonneg_right σ₁ e₀.le
  linarith only [B,c,i,h,e₀]

def HeadlineCh2 (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ,20000<x → ∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,
    ∀ H : K[X], Admissible n H →
    dist (movingGatedBracket (n-1) H (movingSmoothDivisor (n-1) (s86SmoothDegreeWeight x (n-1)))
      movingLambda/scale n H) 1 < ε ∧
    dist (movingGatedBracket (n-1) H movingLambda (movingSmoothDivisor n (s86SmoothDegreeWeight x n))
      /scale n H) 1 < ε

theorem unequal_headline_Ch2 : HeadlineCh2 K := by
  intro x hx ε e
  filter_upwards [unequal_ch2_both K hx e] with n Z
  exact fun h ha => ⟨Z h ha true,Z h ha false⟩

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.column_cut_le
#print axioms SuperPolyChar2.Part64.column_ideal_exp
#print axioms SuperPolyChar2.Part64.unequal_ch2_both
#print axioms SuperPolyChar2.Part64.unequal_headline_Ch2