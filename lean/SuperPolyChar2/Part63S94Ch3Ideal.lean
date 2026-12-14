import SuperPolyChar2.Part63S94Ch3CRTBox
import SuperPolyChar2.Part63S94SpliceSupport
import SuperPolyChar2.Part63S94Ch1Euler

/-! The ideal Ch3 and all four ideal splice products have zero main term.
This is a full rectangle SBP result, not a claim about the pure triangle
by itself. The already proved Ch1 Euler bound is reused verbatim. -/

namespace SuperPolyChar2.Part63.S94Ch3
open Polynomial Finset Part46f Part46h1 Part36b1b S94Splice S86CaseTwo
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

theorem fullMean_eq_hitFactor {h : K[X]} (hh : h≠0) : fullMean h = ch1HitFactor h := by
  have H := ch1_rawKernel_factor h hh (D:=(1:K[X])) (E:=(1:K[X])) monic_one monic_one
  simpa [ch1RawKernel, fullMean, ch1PairKernel, muK_one, natDegree_normalize, isCoprime_one_left] using H

theorem pairMean_eq_coeff (h : K[X]) (i j : ℕ) : pairMean h i j = ch1Coeff h i j := by
  unfold pairMean ch1Coeff
  have e : (∑ D∈monics K i,∑ E∈monics K j,legalWeight h D E) =
      ∑ D∈monics K i,∑ E∈monics K j,ch1PairKernel h D E := by
    apply sum_congr rfl
    intro D _
    apply sum_congr rfl
    intro E _
    by_cases c : Legal h D E
    · have c' : IsCoprime D h ∧ IsCoprime E h ∧ IsCoprime D E := c
      simp [legalWeight,ch1PairKernel,c,c']
    · have c' : ¬ (IsCoprime D h ∧ IsCoprime E h ∧ IsCoprime D E) := c
      simp only [legalWeight,ch1PairKernel,c,c',ite_false]
  rw [e,div_eq_mul_inv,pow_add,mul_inv_rev,inv_pow,inv_pow]
  ring

theorem ideal_eq_raw {h : K[X]} (hh : h≠0) (n : ℕ) (w v : ℕ→ℝ) :
    idealWeighted n h w v =
      ∑ i∈range (n+1),∑ j∈range (n+1),w i*v j*
        (∑ D∈monics K i,∑ E∈monics K j,ch1RawKernel h D E) := by
  unfold idealWeighted fullBox
  rw [sum_product]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [fullMean_eq_hitFactor hh,pairMean_eq_coeff,←ch1_coeff_actual h hh]

omit [Fintype K] in
private theorem legalWeight_comm (h D E : K[X]) :
    legalWeight h D E = legalWeight h E D := by
  have eq : Legal h D E ↔ Legal h E D :=
    ⟨fun z=> ⟨z.2.1,z.1,z.2.2.symm⟩,fun z=> ⟨z.2.1,z.1,z.2.2.symm⟩⟩
  simp only [legalWeight,eq,mul_comm (muK D:ℝ) (muK E:ℝ)]

theorem ideal_weighted_comm (n : ℕ) (h : K[X]) (w v : ℕ→ℝ) :
    idealWeighted n h w v = idealWeighted n h v w := by
  have e (i j : ℕ) : pairMean h i j = pairMean h j i := by
    unfold pairMean
    rw [sum_comm,Nat.add_comm i j]
    congr 1
    exact sum_congr rfl fun E _=>sum_congr rfl fun D _=>legalWeight_comm h D E
  unfold idealWeighted fullBox
  simp only [sum_product]
  rw [sum_comm]
  exact sum_congr rfl fun j _=>sum_congr rfl fun i _=>by rw [e,mul_comm (w i) (v j)]

/-- Companion weights of the collar need only vanish at the last SBP
boundary and be bounded pointwise by n/2. -/
def Companion (n : ℕ) (u : ℕ→ℝ) : Prop := u (n+1)=0 ∧ ∀ i, |u i|≤(n:ℝ)/2

private theorem halfWeight_bounds (n d : ℕ) :
    0≤halfWeight n d ∧ halfWeight n d≤(n:ℝ)/2 :=
  ⟨le_max_left _ _,max_le (by positivity) (sub_le_self _ (Nat.cast_nonneg _))⟩

private theorem gWeight_bounds {n : ℕ} (hn : 0<n) (d : ℕ) :
    0≤gWeight n d ∧ gWeight n d≤(n:ℝ)/2 := by
  by_cases g : gWeight n d=0
  · rw [g]
    exact ⟨le_refl _,by positivity⟩
  · have t := gWeight_support g
    have d0 : 0≤(d:ℝ)/n := by positivity
    have e : 0≤1/2-(d:ℝ)/n := by linarith only [t]
    let v : ℝ := (d:ℝ)/n
    have q₀ : 0≤(1/2-v)*Real.smoothTransition (v+1) :=
      mul_nonneg e (Real.smoothTransition.nonneg _)
    have p₀ : 0 ≤ splice v := mul_nonneg q₀ (Real.smoothTransition.nonneg _)
    have pp : splice v≤1/2 := calc
      _ ≤ (1/2-v)*Real.smoothTransition (v+1) :=
        mul_le_of_le_one_right q₀ (Real.smoothTransition.le_one _)
      _ ≤ 1/2-v := mul_le_of_le_one_right e (Real.smoothTransition.le_one _)
      _ ≤ _ := sub_le_self _ d0
    exact ⟨mul_nonneg (Nat.cast_nonneg _) p₀,(mul_le_mul_of_nonneg_left pp (Nat.cast_nonneg _)).trans_eq (by ring)⟩

private theorem diff_of_nonneg_abs {n : ℕ} {a b : ℝ}
    (a0 : 0≤a) (a1 : a≤(n:ℝ)/2) (b0 : 0≤b) (b1 : b≤(n:ℝ)/2) :
    |a-b|≤(n:ℝ)/2 := abs_le.mpr ⟨by linarith only [a0,b1],by linarith only [b0,a1]⟩

theorem companion_w (x : ℝ) (n : ℕ) : Companion n (s86SmoothDegreeWeight x n) := by
  constructor
  · unfold s86SmoothDegreeWeight halfWeight
    rw [Nat.cast_add,Nat.cast_one,max_eq_left (by linarith only [Nat.cast_nonneg (α:=ℝ) n]),
      zero_mul]
  · intro d
    rw [abs_of_nonneg (s94_smooth_weight_nonneg x n d)]
    exact s94_smooth_weight_le_half x n d

theorem companion_g {n : ℕ} (hn : 0<n) : Companion n (gWeight n) := by
  constructor
  · by_contra g
    have t := gWeight_support g
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn
    have h := (div_lt_iff₀ hn').mp t
    rw [Nat.cast_add,Nat.cast_one] at h
    linarith only [h,hn']
  · intro d
    rw [abs_of_nonneg (gWeight_bounds hn d).1]
    exact (gWeight_bounds hn d).2

theorem companion_u (x : ℝ) {n : ℕ} (hn : 0<n) : Companion n (uWeight x n) := by
  constructor
  · rw [uWeight,(companion_w x n).1,(companion_g hn).1,sub_zero]
  · intro d
    exact diff_of_nonneg_abs (s94_smooth_weight_nonneg x n d) (s94_smooth_weight_le_half x n d)
      (gWeight_bounds hn d).1 (gWeight_bounds hn d).2

theorem companion_reverse_u {x : ℝ} (hx : 20000<x) {n : ℕ} (hn : 0<n) :
    Companion n (reverseWeight n (uWeight x n)) := by
  constructor
  · unfold reverseWeight
    rw [show n-(n+1)=0 by omega]
    by_contra e
    have L := (uWeight_support hx hn e).1
    rw [Nat.cast_zero,zero_div] at L
    norm_num at L
  · exact fun d => (companion_u x hn).2 (n-d)

private theorem shoulder_bounds (x : ℝ) (n d : ℕ) :
    0≤S86.shoulder x n d ∧ S86.shoulder x n d≤(n:ℝ)/2 := by
  have v₀ := s94_smooth_weight_nonneg x n d
  have v₁ : s86SmoothDegreeWeight x n d ≤ halfWeight n d :=
    mul_le_of_le_one_right (halfWeight_bounds n d).1 (Real.smoothTransition.le_one _)
  exact ⟨sub_nonneg.mpr v₁,(sub_le_self _ v₀).trans (halfWeight_bounds n d).2⟩

theorem companion_H {x : ℝ} (hx : 20000<x) {n : ℕ} (hn : 0<n) :
    Companion n (hWeight x n) := by
  constructor
  · unfold hWeight
    rw [S86.kernel_zero hx hn (Or.inr (by omega)),mul_zero]
  · intro d
    have n0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    have eq : hWeight x n d = S86.shoulder x n d-S86.shoulder x n (n-d) := by
      unfold hWeight S86.kernel
      field_simp
    rw [eq]
    exact diff_of_nonneg_abs (shoulder_bounds x n d).1 (shoulder_bounds x n d).2
      (shoulder_bounds x n (n-d)).1 (shoulder_bounds x n (n-d)).2

theorem hDiff_zero_left {x : ℝ} (hx : 20000<x) {n d : ℕ} (hn : 0<n) (hd : d<n/3) :
    EulerSummation.diff (hWeight x n) d=0 := by
  unfold EulerSummation.diff hWeight
  rw [S86.kernel_zero hx hn (Or.inl (show 100*d≤49*n by omega)),
    S86.kernel_zero hx hn (Or.inl (show 100*(d+1)≤49*n by omega)),mul_zero,sub_self]

private theorem diff_abs {n : ℕ} {u : ℕ→ℝ} (p : Companion n u) (i : ℕ) :
    |EulerSummation.diff u i|≤n := by
  unfold EulerSummation.diff
  have h : |u i - u (i+1)|≤|u i|+|u (i+1)| := by simpa using abs_sub_le (u i) 0 (u (i+1))
  exact h.trans ((add_le_add (p.2 i) (p.2 (i+1))).trans_eq (by ring))

variable [CharP K 2]

/-- One theorem covers the ideal Ch3 and all four ideal splice weights.
The sole n-large factor is the already stored Ch1 cumulative bound. -/
theorem ideal_H_companion_bound {x : ℝ} (hx : 20000<x) {n : ℕ} (hn : 0<n)
    {h : K[X]} (h0 : h≠0) (hd : h.natDegree≤n) (u : ℕ→ℝ) (hu : Companion n u) :
    |idealWeighted n h (hWeight x n) u| ≤
      (n:ℝ)^2*Real.exp (ch1EulerConst K*(n:ℝ)^((1:ℝ)/4))/(ch2EulerR K)^(n/3) := by
  rw [ideal_eq_raw h0, ch1_raw_sbp h0 _ _ (companion_H hx hn).1 hu.1]
  let H := EulerSummation.diff (hWeight x n)
  let U := EulerSummation.diff u
  let R := ch2EulerR K
  have r1 : 1<R := ch2_eulerR_pos (K:=K)
  have rp : 0<R^(n/3) := pow_pos (zero_lt_one.trans r1) _
  have hRow (i j : ℕ) :
      |H i*U j*ch1Cum h i j| * R^(n/3) ≤
        (n:ℝ)^2*(|ch1Cum h i j| * R^(i+j)) := by
    by_cases hi : i<n/3
    · rw [show H i=0 from hDiff_zero_left hx hn hi,zero_mul,zero_mul,abs_zero,zero_mul]
      positivity
    · rw [abs_mul,abs_mul,mul_assoc,pow_two]
      have s : |ch1Cum h i j| * R^(n/3)≤|ch1Cum h i j| * R^(i+j) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r1.le (by omega)) (abs_nonneg _)
      have d : |H i| * |U j|≤(n:ℝ)*(n:ℝ) :=
        mul_le_mul (diff_abs (companion_H hx hn) i) (diff_abs hu j) (abs_nonneg _) (Nat.cast_nonneg _)
      exact mul_le_mul d s (mul_nonneg (abs_nonneg _) rp.le) (by positivity)
  apply (le_div_iff₀ rp).mpr
  calc
    _ ≤ (∑ i∈range (n+1),∑ j∈range (n+1), |H i*U j*ch1Cum h i j|)*R^(n/3) := by
      apply mul_le_mul_of_nonneg_right _ rp.le
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _=>abs_sum_le_sum_abs _ _)
    _ ≤ (n:ℝ)^2*(∑ i∈range (n+1),∑ j∈range (n+1),|ch1Cum h i j| * R^(i+j)) := by
      simp only [sum_mul,mul_sum]
      exact sum_le_sum fun i _=>sum_le_sum fun j _=>hRow i j
    _ ≤ _ := mul_le_mul_of_nonneg_left (ch1_euler_weighted_bound h0 hn.ne' hd) (by positivity)

end
end SuperPolyChar2.Part63.S94Ch3

#print axioms SuperPolyChar2.Part63.S94Ch3.fullMean_eq_hitFactor
#print axioms SuperPolyChar2.Part63.S94Ch3.companion_H
#print axioms SuperPolyChar2.Part63.S94Ch3.ideal_H_companion_bound



