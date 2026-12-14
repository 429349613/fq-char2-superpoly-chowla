import SuperPolyChar2.Part63S94Ch3CornerGlue
import SuperPolyChar2.Part63S94Ch3TagToCell

/-!
# From the local S94 reciprocal corner to its weighted signed shell

All interactions below concern errorCell = true gated count minus its
ideal Euler term. The input is uniform in moving h and in the *two*
degrees. No per-weight hypothesis or assertion of independence of the
gate and the pair is used. The nonsymmetric splice and reflected splice
are separate cases.
-/
namespace SuperPolyChar2.Part63.S94Ch3
open Polynomial Finset Filter S94Splice
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option maxHeartbeats 600000

def CornerCells (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], MovingPrimePower.Admissible n h → ∀ i j : ℕ,
    499*n ≤ 1000*i → 1000*i ≤ 501*n → 499*n ≤ 1000*j → 1000*j ≤ 501*n →
    n < i+j+n/2500 → |errorCell n h i j| ≤ C*(qK K:ℝ)^(-c*n)

private theorem corner_nat {n i : ℕ} (hn : 0<n) (hi : InCorner n i) :
    499*n ≤ 1000*i ∧ 1000*i ≤ 501*n := by
  have n₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have a := (le_div_iff₀ n₀).mp hi.1
  have b := (div_le_iff₀ n₀).mp hi.2
  constructor
  · exact_mod_cast (show (499:ℝ)*n ≤ 1000*i by linarith)
  · exact_mod_cast (show (1000:ℝ)*i ≤ 501*n by linarith)

/-- Support condition applies only to the nonzero intersection with the
truncated corner. In particular, neither w nor Γ needs a global lower cutoff. -/
def CornerSupport (n : ℕ) (w v : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ n → j ≤ n → n < i+j+n/2500 → w i ≠ 0 → v j ≠ 0 →
    InCorner n i ∧ InCorner n j

theorem weighted_corner_exp (H : CornerCells K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], MovingPrimePower.Admissible n h → ∀ w v : ℕ → ℝ,
      Companion n w → Companion n v → CornerSupport n w v →
      |weightedBoxError (cornerBox n (n/2500)) n h w v| ≤
        C*(n:ℝ)^4*(qK K:ℝ)^(-c*n) := by
  obtain ⟨C,c,C₀,c₀,cell⟩ := H
  refine ⟨C,c,C₀,c₀,?_⟩
  filter_upwards [cell, eventually_ge_atTop 1] with n hn n₁
  intro h ha w v hw hv hs
  let L := cornerBox n (n/2500)
  let A := (n:ℝ)/2
  let R := C*(qK K:ℝ)^(-c*n)
  have r₀ : 0 ≤ R := by unfold R; positivity
  have a₀ : 0 ≤ A := by unfold A; positivity
  have hl : (L.card:ℝ) ≤ (2*(n:ℝ))^2 := by
    have hn' : L.card ≤ (2*n)^2 := calc
      _ ≤ (fullBox n).card := card_le_card (filter_subset ..)
      _ = (n+1)^2 := by simp [fullBox,pow_two]
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
    exact_mod_cast hn'
  change |∑ p ∈ L, w p.1 * v p.2 * errorCell n h p.1 p.2| ≤ _
  calc
    _ ≤ ∑ p ∈ L, |w p.1 * v p.2 * errorCell n h p.1 p.2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ L, A*A*R := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hf,hc⟩ := mem_filter.mp hp
      obtain ⟨hi,hj⟩ := mem_product.mp hf
      by_cases wi : w p.1 = 0
      · rw [wi,zero_mul,zero_mul,abs_zero]; positivity
      by_cases vj : v p.2 = 0
      · rw [vj,mul_zero,zero_mul,abs_zero]; positivity
      obtain ⟨I,J⟩ := hs _ _ (Nat.lt_succ_iff.mp (mem_range.mp hi))
        (Nat.lt_succ_iff.mp (mem_range.mp hj)) hc wi vj
      obtain ⟨i₁,i₂⟩ := corner_nat n₁ I
      obtain ⟨j₁,j₂⟩ := corner_nat n₁ J
      rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul (hw.2 _) (hv.2 _) (abs_nonneg _) a₀)
        (hn h ha _ _ i₁ i₂ j₁ j₂ hc) (abs_nonneg _) (by positivity)
    _ ≤ (2*(n:ℝ))^2 * (A*A*R) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by unfold A R; ring

private theorem scaled_exp_small (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (C : ℝ) {c : ℝ} (c₀ : 0 < c) (ε : ℝ) (e₀ : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^4*(qK K:ℝ)^(-c*n) < ε := by
  have hq : 1 < (qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  let b := c * Real.log (qK K)
  have b₀ : 0 < b := mul_pos c₀ (Real.log_pos hq)
  have hlim : Tendsto (fun n : ℕ => C*(n:ℝ)^4*Real.exp (-b*n)) atTop (𝓝 0) := by
    have L := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((4:ℕ):ℝ) b b₀).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_apply,Real.rpow_natCast,mul_assoc,mul_zero] using L.const_mul C
  filter_upwards [hlim.eventually (gt_mem_nhds e₀)] with n he
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hq),
    show Real.log (qK K) * (-(c:ℝ)*n) = -b*n by unfold b; ring]
  exact he

theorem weighted_corner_limit (H : CornerCells K) (ε : ℝ) (e₀ : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], MovingPrimePower.Admissible n h → ∀ w v : ℕ → ℝ,
      Companion n w → Companion n v → CornerSupport n w v →
      |weightedBoxError (cornerBox n (n/2500)) n h w v| < ε := by
  obtain ⟨C,c,_,c₀,Hc⟩ := weighted_corner_exp H
  filter_upwards [Hc, scaled_exp_small K C c₀ ε e₀] with n hn he
  exact fun h ha w v hw hv hs => (hn h ha w v hw hv hs).trans_lt he

theorem hh_corner_of_cells (H : CornerCells K) : CornerEstimate K hWeight := by
  intro x hx ε e₀
  filter_upwards [weighted_corner_limit H ε e₀, eventually_ge_atTop 1] with n hn n₁
  intro h ha
  exact hn h ha _ _ (companion_H hx n₁) (companion_H hx n₁) fun _ _ hi hj _ wi wj =>
    ⟨corner_hWeight hx n₁ hi wi,corner_hWeight hx n₁ hj wj⟩

theorem hu_corner_of_cells (H : CornerCells K) : CornerEstimate K uWeight := by
  intro x hx ε e₀
  filter_upwards [weighted_corner_limit H ε e₀, eventually_ge_atTop 1] with n hn n₁
  intro h ha
  exact hn h ha _ _ (companion_H hx n₁) (companion_u x n₁) fun _ _ hi _ _ wi wj =>
    ⟨corner_hWeight hx n₁ hi wi,corner_uWeight hx n₁ wj⟩

theorem hr_corner_of_cells (H : CornerCells K) :
    CornerEstimate K (fun x n => reverseWeight n (uWeight x n)) := by
  intro x hx ε e₀
  filter_upwards [weighted_corner_limit H ε e₀, eventually_ge_atTop 1] with n hn n₁
  intro h ha
  exact hn h ha _ _ (companion_H hx n₁) (companion_reverse_u hx n₁) fun _ _ hi hj _ wi wj =>
    ⟨corner_hWeight hx n₁ hi wi,corner_reverse_uWeight hx n₁ hj wj⟩

theorem hw_corner_of_cells (H : CornerCells K) : CornerEstimate K s86SmoothDegreeWeight := by
  intro x hx ε e₀
  filter_upwards [weighted_corner_limit H ε e₀, eventually_ge_atTop 1] with n hn n₁
  intro h ha
  refine hn h ha _ _ (companion_H hx n₁) (companion_w x n) ?_
  intro i j hi _ hc wi wj
  refine ⟨corner_hWeight hx n₁ hi wi,?_⟩
  obtain ⟨_,L,U⟩ := ch3_corner_window hx n₁ hi wi wj hc
  exact ⟨by linarith only [L],by linarith only [U]⟩

private theorem smooth_low {n d : ℕ} {x : ℝ} (h : s86SmoothDegreeWeight x n d ≠ 0) :
    2*d < n := by
  by_contra! hi
  have a : (n:ℝ) ≤ 2*d := by exact_mod_cast hi
  apply h
  unfold s86SmoothDegreeWeight halfWeight
  rw [max_eq_left (by linarith only [a] : (n:ℝ)/2-d≤0),zero_mul]

theorem low_low_support (x : ℝ) {n : ℕ} (hn : 0 < n) :
    CornerSupport n (s86SmoothDegreeWeight x n) (s86SmoothDegreeWeight x n) := by
  intro i j _ _ hc wi wj
  have I := smooth_low wi
  have J := smooth_low wj
  have n₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have pair (d : ℕ) (a : 499*n ≤ 1000*d) (b : 1000*d ≤ 501*n) : InCorner n d := by
    have A : (499:ℝ)*n ≤ 1000*d := by exact_mod_cast a
    have B : (1000:ℝ)*d ≤ 501*n := by exact_mod_cast b
    exact ⟨(le_div_iff₀ n₀).mpr (by linarith only [A]),
      (div_le_iff₀ n₀).mpr (by linarith only [B])⟩
  exact ⟨pair i (by omega) (by omega),pair j (by omega) (by omega)⟩

/-- Shared corner estimate for the low-low term of channel 1. -/
theorem low_low_corner_of_cells (H : CornerCells K) (x : ℝ) (ε : ℝ) (e₀ : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
      |weightedBoxError (cornerBox n (n/2500)) n h
        (s86SmoothDegreeWeight x n) (s86SmoothDegreeWeight x n)| < ε := by
  filter_upwards [weighted_corner_limit H ε e₀, eventually_ge_atTop 1] with n hn n₁
  exact fun h ha => hn h ha _ _ (companion_w x n) (companion_w x n) (low_low_support x n₁)

theorem divisor_shell_of_cells (H : CornerCells K) : DivisorShellEstimate K :=
  divisor_shell_of_signed_corners (hu_corner_of_cells H) (hr_corner_of_cells H)
    (hh_corner_of_cells H)

theorem ch3_of_cells (H : CornerCells K) : Ch3ActualRemainder K :=
  ch3_of_signed_corner (hw_corner_of_cells H)

/-- The short-tag estimate alone covers the moving gate. Pure tags are
removed by exact CRT before any power saving is requested. -/
def ShortTagSaving (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∃ C κ : ℝ, 0 ≤ C ∧ (71:ℝ)/200000 ≤ κ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], MovingPrimePower.Admissible n h → ∀ i j : ℕ,
    499*n ≤ 1000*i → 1000*i ≤ 501*n → 499*n ≤ 1000*j → 1000*j ≤ 501*n →
    ∀ R ∈ compactLowShortTags h (n/2500), n < i+j+R.natDegree →
      |tagDeviation n h i j R| ≤ C*(qK K:ℝ)^(-κ*n)

theorem cells_of_short_tags (H : ShortTagSaving K) : CornerCells K := by
  obtain ⟨C,κ,c₀,k₀,hh⟩ := H
  obtain ⟨D,d₀,s⟩ := s94_cell_of_tag_exp (K:=K)
  refine ⟨D*(1+C),7/20000,by positivity,by norm_num,?_⟩
  filter_upwards [hh] with n T
  intro h ha i j a b c d _
  exact s ha.1 ha.2.1 k₀ c₀ (T h ha i j a b c d)

private theorem pure_low_limit (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (x ε : ℝ) (e₀ : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
      |weightedBoxError (pureBox n (n/2500)) n h
        (s86SmoothDegreeWeight x n) (s86SmoothDegreeWeight x n)| < ε := by
  obtain ⟨C,c₀,P⟩ := s94_pure_box_exp (K:=K)
  filter_upwards [scaled_exp_small K C (c:=77/200000) (by norm_num) ε e₀,
    eventually_ge_atTop 1] with n kn hn
  intro h ha
  have pn := P ha.1 ha.2.1 _ _ (by positivity) (by positivity)
    (fun i _ => (companion_w x n).2 i) (fun i _ => (companion_w x n).2 i)
  have hx : (n:ℝ)+1 ≤ 2*n := by linarith only [show (1:ℝ) ≤ n by exact_mod_cast hn]
  apply lt_of_le_of_lt (pn.trans ?_) kn
  calc
    _ ≤ (2*(n:ℝ))^2*(n/2)*(n/2)*C*(qK K:ℝ)^(-(77/200000:ℝ)*n) := by gcongr
    _ = _ := by ring

/-- Actual channel one, normalized by the true singular factor. It is
important here that the exact error is true *minus* ideal per cell,
since the ideal supplies the entire main term. -/
theorem ch1_of_cells (H : CornerCells K) : Ch1ActualLimit K := by
  intro x hx ε e₀
  have e : 0 < ε/30 := by positivity
  have A := ch1_smooth_euler_relative_uniform (K:=K) (x:=x) (by linarith) (ε/3) (by positivity)
  filter_upwards [A,pure_low_limit K x (ε/30) e,low_low_corner_of_cells H x (ε/30) e]
    with n in₀ pn dn
  intro h ha
  let R := (qK K:ℝ)^n
  let σ := movingSingular h
  let w := s86SmoothDegreeWeight x n
  let Z := movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothDivisor n w)
  let I := idealWeighted n h w w
  let P := weightedBoxError (pureBox n (n/2500)) n h w w
  let D := weightedBoxError (cornerBox n (n/2500)) n h w w
  have i₀ : dist (I/σ) 1 < ε/3 := by
    unfold I
    rw [ideal_eq_raw ha.1]
    exact in₀ h ha
  have p₀ : |P| < ε/30 := pn h ha
  have d₀ : |D| < ε/30 := dn h ha
  have sm : (1:ℝ)/9 ≤ σ := movingSingular_ge_ninth ha.2.2
  have s₀ : 0 < σ := by linarith
  have diff : Z/R-I=P+D := actual_divisor_error_split ha.2.1 (n/2500) w w
  have q₀ : dist (Z/(R*σ)) (I/σ) < 2*ε/3 := by
    rw [Real.dist_eq, ←div_div, ←sub_div,diff,abs_div,abs_of_pos s₀]
    apply (div_lt_iff₀ s₀).mpr
    have ep := mul_le_mul_of_nonneg_left sm e₀.le
    linarith only [ep,abs_add_le P D,p₀,d₀,e₀]
  exact (dist_triangle (Z/(R*σ)) (I/σ) 1).trans_lt (by linarith only [i₀,q₀])

/-- This is precisely the propagated analytic input, not a proof of the
signed compact box. -/
theorem divisor_channels_of_short_tags (H : ShortTagSaving K) :
    Ch1ActualLimit K ∧ Ch3ActualRemainder K ∧ DivisorShellEstimate K := by
  have T := cells_of_short_tags H
  exact ⟨ch1_of_cells T, ch3_of_cells T, divisor_shell_of_cells T⟩
end
end SuperPolyChar2.Part63.S94Ch3
