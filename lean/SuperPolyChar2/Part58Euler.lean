import SuperPolyChar2.Part58WallDefs

/-! # Partial summation for the single-wall degree kernels

The hypotheses below are solely on cumulative coefficients, not on shifted
prime counts. In particular the small triangle is paid for without any
information about the sign of the region above the line.
-/
namespace SuperPolyChar2.Part58Euler
open Filter Finset Part58
open scoped Topology
noncomputable section
set_option maxHeartbeats 850000

theorem S_lower : (1 : ℝ)/9 ≤ S := by
  exact Part53InfiniteSingular.singularSeries_admissible_lower
    Part54CStripBinaryBox.shift_monic.ne_zero (dvd_of_eq Part54CStripBinaryBox.shift_factor.symm)

theorem S_pos : 0 < S := lt_of_lt_of_le (by norm_num) S_lower

def mixed (n : ℕ) (k : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (L n+1), ((n:ℝ)-i) * k i

def rect (n : ℕ) (k : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (L n+1), ∑ j ∈ range (L n+1), ((n:ℝ)-i)*((n:ℝ)-j)*k i j

def tri (n : ℕ) (k : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
    if L n < i ∧ L n < j ∧ i+j ≤ n then ((n:ℝ)-i)*((n:ℝ)-j)*k i j else 0

def cum (k : ℕ → ℝ) (i : ℕ) : ℝ := ∑ r ∈ range (i+1), k r

def cum₂ (k : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ r ∈ range (i+1), ∑ s ∈ range (j+1), k r s

def MixedEuler (k : ℕ → ℝ) : Prop :=
  Tendsto (fun d => ∑ i ∈ range d, cum k i) atTop (𝓝 S) ∧
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ i, |cum k i| ≤ C*ρ^i

def PairEuler (k : ℕ → ℕ → ℝ) : Prop :=
  Tendsto (fun d => ∑ i ∈ range d, ∑ j ∈ range d, cum₂ k i j) atTop (𝓝 S) ∧
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ i j, |cum₂ k i j| ≤ C*ρ^(max i j)

theorem cutoff_tendsto : Tendsto L atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop (3*b)] with n hn
  unfold L
  omega

theorem partial_sum (n d : ℕ) (k : ℕ → ℝ) :
    (∑ i ∈ range (d+1), ((n:ℝ)-i)*k i) =
      (∑ i ∈ range d, cum k i) + ((n:ℝ)-d)*cum k d := by
  induction d with
  | zero => simp [cum]
  | succ d ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => cum k i)]
    have e : cum k (d+1) = cum k d + k (d+1) := sum_range_succ k (d+1)
    rw [e, Nat.cast_succ]
    ring

theorem mixed_formula (n : ℕ) (k : ℕ → ℝ) :
    mixed n k = (∑ i ∈ range (L n), cum k i) + ((n:ℝ)-L n)*cum k (L n) :=
  partial_sum n (L n) k

theorem rect_formula (n : ℕ) (k : ℕ → ℕ → ℝ) :
    rect n k =
      (∑ i ∈ range (L n), ∑ j ∈ range (L n), cum₂ k i j) +
      ((n:ℝ)-L n)*(∑ i ∈ range (L n), cum₂ k i (L n)) +
      ((n:ℝ)-L n)*(∑ j ∈ range (L n), cum₂ k (L n) j) +
      ((n:ℝ)-L n)^2*cum₂ k (L n) (L n) := by
  let d := L n
  let W := fun i : ℕ => ∑ j ∈ range (d+1), ((n:ℝ)-j)*k i j
  have hh (i : ℕ) : cum W i =
      (∑ j ∈ range d, cum₂ k i j) + ((n:ℝ)-d)*cum₂ k i d := by
    unfold cum W
    rw [sum_comm]
    simp_rw [←mul_sum]
    rw [partial_sum n d (fun j => ∑ r ∈ range (i+1), k r j)]
    have H (s : ℕ) : cum (fun j => ∑ r ∈ range (i+1), k r j) s = cum₂ k i s :=
      Finset.sum_comm
    simp_rw [H]
  have first : rect n k = ∑ i ∈ range (d+1), ((n:ℝ)-i)*W i := by
    unfold rect W d
    simp_rw [mul_sum, mul_assoc]
  rw [first, partial_sum]
  simp_rw [hh]
  rw [sum_add_distrib, ←mul_sum]
  unfold d
  ring

private theorem cutoff_decay {C ρ : ℝ} (C0 : 0 ≤ C) (r0 : 0 ≤ ρ) (r1 : ρ < 1)
    (A : ℕ) : Tendsto (fun n : ℕ => ((n:ℝ)+1)^A*(C*ρ^(L n))) atTop (𝓝 0) := by
  have lim := ((tendsto_pow_const_mul_const_pow_of_lt_one A r0 r1).comp cutoff_tendsto).const_mul
    ((4:ℝ)^A*C)
  rw [mul_zero] at lim
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ lim
  filter_upwards [eventually_ge_atTop 8] with n hn
  change _ ≤ 4^A*C*((L n:ℝ)^A*ρ^(L n))
  have h : (n:ℝ)+1 ≤ 4*(L n:ℝ) := by exact_mod_cast (show n+1≤4*L n by unfold L; omega)
  calc
    _ ≤ (4*(L n:ℝ))^A*(C*ρ^(L n)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h A) (by positivity)
    _ = _ := by rw [mul_pow]; ring

private theorem cutoff_bound (n : ℕ) : |(n:ℝ)-L n| ≤ n+1 := by
  have hn : (L n:ℝ) ≤ n := by exact_mod_cast (show L n ≤ n by unfold L; omega)
  exact abs_le.mpr ⟨by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) (L n)]⟩

theorem mixed_tendsto {k : ℕ → ℝ} (p : MixedEuler k) :
    Tendsto (fun n => mixed n k) atTop (𝓝 S) := by
  obtain ⟨ht,C,ρ,c0,r0,r1,b⟩ := p
  have h : Tendsto (fun n : ℕ => ((n:ℝ)-L n)*cum k (L n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero (fun _ => abs_nonneg _) _ (cutoff_decay c0 r0 r1 1)
    intro n
    rw [abs_mul,pow_one]
    exact mul_le_mul (cutoff_bound n) (b _) (abs_nonneg _) (by positivity)
  simp_rw [mixed_formula]
  simpa only [Function.comp_def, add_zero] using (ht.comp cutoff_tendsto).add h

private theorem small_boundary {C ρ : ℝ} (c0 : 0 ≤ C) (r0 : 0 ≤ ρ) (r1 : ρ < 1)
    (a : ℕ → ℕ → ℝ) (ha : ∀ n i, |a n i| ≤ C*ρ^(L n)) :
    Tendsto (fun n : ℕ => ((n:ℝ)-L n)*(∑ i ∈ range (L n), a n i)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero (fun _ => abs_nonneg _) _ (cutoff_decay c0 r0 r1 2)
  intro n
  rw [abs_mul, sq, mul_assoc]
  refine mul_le_mul (cutoff_bound n) ?_ (abs_nonneg _) (by positivity)
  calc
    _ ≤ ∑ i ∈ range (L n), |a n i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ range (L n), C*ρ^(L n) := sum_le_sum (fun i _ => ha n i)
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show L n ≤ n+1 by unfold L; omega)

theorem rect_tendsto {k : ℕ → ℕ → ℝ} (p : PairEuler k) :
    Tendsto (fun n => rect n k) atTop (𝓝 S) := by
  obtain ⟨ht,C,ρ,c0,r0,r1,b⟩ := p
  have one (i j d : ℕ) (hd : d ≤ max i j) : |cum₂ k i j| ≤ C*ρ^d :=
    (b i j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one r0 r1.le hd) c0)
  have r := small_boundary c0 r0 r1 (fun n i => cum₂ k i (L n))
    (fun n i => one _ _ _ (le_max_right _ _))
  have s := small_boundary c0 r0 r1 (fun n j => cum₂ k (L n) j)
    (fun n j => one _ _ _ (le_max_left _ _))
  have corner : Tendsto (fun n : ℕ => ((n:ℝ)-L n)^2*cum₂ k (L n) (L n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero (fun _ => abs_nonneg _) _ (cutoff_decay c0 r0 r1 2)
    intro n
    rw [abs_mul,abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (cutoff_bound n) _)
      (one _ _ _ (le_max_left _ _)) (abs_nonneg _) (by positivity)
  simp_rw [rect_formula]
  simpa only [Function.comp_def,add_zero] using (((ht.comp cutoff_tendsto).add r).add s).add corner

theorem recover (k : ℕ → ℕ → ℝ) (i j : ℕ) :
    k (i+1) (j+1) = (cum₂ k (i+1) (j+1) - cum₂ k i (j+1)) -
      (cum₂ k (i+1) j - cum₂ k i j) := by
  unfold cum₂
  rw [sum_range_succ _ (i+1), sum_range_succ _ (i+1)]
  rw [sum_range_succ (k (i+1)) (j+1)]
  ring

/-- The diagonal i+j=n is included. No strip along it has been discarded. -/
theorem tri_tendsto {k : ℕ → ℕ → ℝ} (p : PairEuler k) :
    Tendsto (fun n => tri n k) atTop (𝓝 0) := by
  obtain ⟨_,C,ρ,c0,r0,r1,b⟩ := p
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero (fun _ => abs_nonneg _) _ (cutoff_decay (show 0 ≤ 4*C by positivity) r0 r1 4)
  intro n
  have e (i j : ℕ) (hi : L n < i) (hj : L n < j) : |k i j| ≤ 4*C*ρ^(L n) := by
    have one (a b' : ℕ) (ha : L n ≤ a) : |cum₂ k a b'| ≤ C*ρ^(L n) :=
      (b a b').trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one r0 r1.le (ha.trans (le_max_left _ _))) c0)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    rw [recover k i j]
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_sub _ _) (abs_sub _ _)).trans
    linarith only [one (i+1) (j+1) (by omega), one i (j+1) (by omega),
      one (i+1) j (by omega), one i j (by omega)]
  have w (i : ℕ) (hi : i ∈ range (n+1)) : |(n:ℝ)-i| ≤ n+1 := by
    have h : (i:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  unfold tri
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _i ∈ range (n+1), ∑ _j ∈ range (n+1), ((n:ℝ)+1)^2*(4*C*ρ^(L n)) := by
      refine sum_le_sum fun i hi => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj => ?_)
      split
      · next h =>
          rw [abs_mul, abs_mul, sq]
          exact mul_le_mul (mul_le_mul (w _ hi) (w _ hj) (abs_nonneg _) (by positivity))
            (e _ _ h.1 h.2.1) (abs_nonneg _) (by positivity)
      · rw [abs_zero]
        positivity
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]; ring

end
end SuperPolyChar2.Part58Euler
