import SuperPolyChar2.Part63S94Ch3Ideal
import SuperPolyChar2.Part63S94SpliceChannels

/-! Turn the already proved ideal and pure-CRT estimates into actual
collar-pair bounds with an explicit remaining true-minus-ideal corner.
The H×g term has no such corner. -/

namespace SuperPolyChar2.Part63.S94Ch3
open Polynomial Finset Filter Part46f Part46h1 Part36b1b S94Splice
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section

private theorem natPolynomialExp {b : ℝ} (b0 : 0<b) (r : ℕ) (C : ℝ) :
    Tendsto (fun n : ℕ => C*(n:ℝ)^r*Real.exp (-b*n)) atTop (𝓝 0) := by
  have L := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r:ℝ) b b0).comp tendsto_natCast_atTop_atTop
  have M := L.const_mul C
  rw [mul_zero] at M
  simpa only [Function.comp_apply,Real.rpow_natCast,mul_assoc] using M

private theorem ideal_majorant_tendsto {R : ℝ} (hR : 1<R) (C : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*Real.exp (C*(n:ℝ)^((1:ℝ)/4))/R^(n/3)) atTop (𝓝 0) := by
  let L := Real.log R/8
  let D := max C 0
  have l0 : 0<L := div_pos (Real.log_pos hR) (by norm_num)
  have d0 : 0≤D := le_max_right _ _
  have r0 : 0<R := zero_lt_one.trans hR
  have z := natPolynomialExp l0 2 1
  simp only [one_mul] at z
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop (max (12:ℕ) ⌈(D/L)^2⌉₊)] with n hn
    have n12 : 12≤n := (le_max_left ..).trans hn
    have n1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    have n0 : (0:ℝ)≤n := Nat.cast_nonneg _
    have Dn : (D/L)^2≤n := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right (12:ℕ) ⌈(D/L)^2⌉₊).trans hn)
    have dB : D≤Real.sqrt n * L :=
      (div_le_iff₀ l0).mp ((Real.le_sqrt (div_nonneg d0 l0.le) n0).mpr Dn)
    have expo : C*(n:ℝ)^((1:ℝ)/4) ≤ L*(n:ℝ) := calc
      _ ≤ D*(n:ℝ)^((1:ℝ)/4) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ D*Real.sqrt n := by
        rw [Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)) d0
      _ ≤ (Real.sqrt n*L)*Real.sqrt n := mul_le_mul_of_nonneg_right dB (Real.sqrt_nonneg _)
      _ = _ := by rw [show (Real.sqrt n*L)*Real.sqrt n=L*(Real.sqrt n)^2 by ring,Real.sq_sqrt n0]
    have adm : (n:ℝ)≤4*((n/3:ℕ):ℝ) := by exact_mod_cast (show n≤4*(n/3) by omega)
    have den : Real.exp (2*L*(n:ℝ))≤R^(n/3) := by
      rw [←Real.rpow_natCast,Real.rpow_def_of_pos r0]
      apply Real.exp_le_exp.mpr
      have rr := mul_le_mul_of_nonneg_left adm (Real.log_pos hR).le
      dsimp only [L]
      linarith only [rr]
    calc
      _ ≤ (n:ℝ)^2*Real.exp (L*n)/R^(n/3) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr expo) (by positivity)) (by positivity)
      _ ≤ (n:ℝ)^2*Real.exp (L*n)/Real.exp (2*L*n) :=
        div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) den
      _ = _ := by
        rw [mul_div_assoc,←Real.exp_sub]
        congr 2
        ring

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private theorem pure_majorant_tendsto (C : ℝ) (c0 : 0≤C) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*((n:ℝ)/2)*((n:ℝ)/2) * C *
      (qK K:ℝ)^(-(77/200000:ℝ)*n)) atTop (𝓝 0) := by
  let q : ℝ := qK K
  have qp : 1<q := by dsimp [q]; exact_mod_cast (lt_of_lt_of_le (by decide : 1<2) (two_le_qK (K:=K)))
  let b := (77/200000:ℝ)*Real.log q
  have b0 : 0<b := mul_pos (by norm_num) (Real.log_pos qp)
  have e (n : ℕ) : q^(-(77/200000:ℝ)*n) = Real.exp (-b*n) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans qp)]
    unfold b
    congr 1
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (natPolynomialExp b0 4 C)
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have n1 : 1≤(n:ℝ) := by exact_mod_cast hn
    have bnd : ((n:ℝ)+1)^2*((n:ℝ)/2)*((n:ℝ)/2)≤(n:ℝ)^4 := by
      have xb : (n:ℝ)+1≤2*n := by linarith only [n1]
      have pb := pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)+1) xb 2
      exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pb (by positivity : (0:ℝ)≤n/2))
        (by positivity : (0:ℝ)≤n/2))).trans_eq (by ring)
    change ((n:ℝ)+1)^2*((n:ℝ)/2)*((n:ℝ)/2)*C*q^(-(77/200000:ℝ)*n) ≤ _
    rw [e n]
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bnd c0) (Real.exp_pos _).le)).trans_eq (by ring)

/-- The only analytic input to a genuine collar pair product. The corner
involves the signed *difference* from the ideal per row. -/
def CornerEstimate (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (u : ℝ → ℕ → ℕ → ℝ) : Prop :=
  ∀ x : ℝ, 20000<x → ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], MovingPrimePower.Admissible n h →
      |weightedBoxError (cornerBox n (n/2500)) n h (hWeight x n) (u x n)| < ε

def PairedEstimate (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (u : ℝ → ℕ → ℕ → ℝ) : Prop :=
  ∀ x : ℝ, 20000<x → ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], MovingPrimePower.Admissible n h →
      |movingGatedBracket n h (movingSmoothDivisor n (hWeight x n))
          (movingSmoothDivisor n (u x n))|/s86MovingScale n h < ε

theorem paired_of_corner (u : ℝ → ℕ → ℕ → ℝ)
    (cu : ∀ x : ℝ, 20000<x → ∀ n : ℕ, 0<n → Companion n (u x n))
    (HC : CornerEstimate K u) : PairedEstimate K u := by
  obtain ⟨C,c0,H⟩ := s94_pure_box_exp (K:=K)
  intro x hx ε ε0
  have e0 : 0<ε/30 := by positivity
  have E := (ideal_majorant_tendsto (ch2_eulerR_pos (K:=K)) (ch1EulerConst K)).eventually (gt_mem_nhds e0)
  have N := (pure_majorant_tendsto (K:=K) C c0.le).eventually (gt_mem_nhds e0)
  filter_upwards [HC x hx (ε/30) e0,E,N,eventually_ge_atTop (1:ℕ)] with n cor ni np hn
  intro h ha
  let R := (qK K:ℝ)^n
  let σ := movingSingular h
  let w := hWeight x n
  let v := u x n
  let Z := movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothDivisor n v)
  let I := idealWeighted n h w v
  let P := weightedBoxError (pureBox n (n/2500)) n h w v
  let D := weightedBoxError (cornerBox n (n/2500)) n h w v
  have r0 : 0<R := pow_pos (by exact_mod_cast (Fintype.card_pos (α:=K))) _
  have sm : (1:ℝ)/9≤σ := movingSingular_ge_ninth ha.2.2
  have s0 : 0<σ := (by norm_num : (0:ℝ)<1/9).trans_le sm
  have hd := ha.2.1
  have nh : h.natDegree≤n := ((natDegree_lt_iff_degree_lt ha.1).mpr hd).le
  have ib : |I|<ε/30 := (ideal_H_companion_bound hx hn ha.1 nh v (cu x hx n hn)).trans_lt ni
  have pb : |P|<ε/30 := (H ha.1 hd w v (by positivity) (by positivity)
    (fun i _=>(companion_H hx hn).2 i) (fun j _=>(cu x hx n hn).2 j)).trans_lt np
  have cb : |D|<ε/30 := cor h ha
  have splitE : Z/R-I=P+D := actual_divisor_error_split hd (n/2500) w v
  have ZE : Z/R=I+P+D := by linarith only [splitE]
  have absZ : |Z/R|<ε/9 := by
    rw [ZE]
    have A := abs_add_le I P
    have B := abs_add_le (I+P) D
    linarith only [A,B,ib,pb,cb,ε0]
  change |Z|/(R*σ)<ε
  rw [←div_div,←show |Z/R|=|Z|/R by rw [abs_div,abs_of_pos r0]]
  apply (div_lt_iff₀ s0).mpr
  exact absZ.trans_le (by
    simpa only [div_eq_mul_inv,one_div,one_mul] using mul_le_mul_of_nonneg_left sm ε0.le)

omit [CharP K 2] in
/-- The first splice is entirely in the pure CRT region. -/
theorem corner_g_zero {x : ℝ} (hx : 20000<x) {n : ℕ} (hn : 0<n) (h : K[X]) :
    weightedBoxError (cornerBox n (n/2500)) n h (hWeight x n) (gWeight n)=0 := by
  unfold weightedBoxError
  apply sum_eq_zero
  intro p hp
  have hij := (mem_filter.mp hp).1
  have ht := (mem_filter.mp hp).2
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  have iN := Nat.lt_succ_iff.mp (mem_range.mp hi)
  by_cases e : hWeight x n p.1=0 <;> by_cases f : gWeight n p.2=0 <;> try simp only [e,f,mul_zero,zero_mul]
  exfalso
  have hm := pure_crt_margin hx hn iN e f
  have H : (n:ℝ)<(p.1:ℝ)+p.2+(n/2500:ℕ) := by exact_mod_cast ht
  linarith only [hm,H,Nat.cast_nonneg (α:=ℝ) n]

theorem pure_splice_g : PairedEstimate K (fun _ n => gWeight n) := by
  apply paired_of_corner _ (fun _ _ _ hn=>companion_g hn)
  intro x hx ε e0
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  intro h _
  rw [corner_g_zero hx hn,abs_zero]
  exact e0

theorem ch3_of_signed_corner
    (HC : CornerEstimate K s86SmoothDegreeWeight) : Ch3ActualRemainder K := by
  have H := paired_of_corner s86SmoothDegreeWeight (fun x _ n _ => companion_w x n) HC
  intro x hx ε e0
  filter_upwards [H x hx ε e0] with n kn
  intro h ha
  rw [movingGatedBracket_comm ha.2.1]
  exact kn h ha

end
end SuperPolyChar2.Part63.S94Ch3

#print axioms SuperPolyChar2.Part63.S94Ch3.paired_of_corner
#print axioms SuperPolyChar2.Part63.S94Ch3.pure_splice_g
#print axioms SuperPolyChar2.Part63.S94Ch3.ch3_of_signed_corner

