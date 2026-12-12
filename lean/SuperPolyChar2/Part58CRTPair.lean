import SuperPolyChar2.Part58CRTMixed
import SuperPolyChar2.Part58BVEuler
import SuperPolyChar2.Part58WallProduct
import SuperPolyChar2.Part58Euler
import SuperPolyChar2.Part58EulerPair

/-! # Part 58: rectangular completion of the equal-support two-variable product -/
namespace SuperPolyChar2.Part58CRT
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part36b1b Part46f Part46h1 Part58 Part58Euler Part58WallProduct Part53InfiniteSingular
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 700000

private def val (p : R × R) : ℝ :=
  if irredSuppK p.1 = irredSuppK p.2 then
    (∏ P ∈ irredSuppK p.1, c P) * ((2:ℝ)⁻¹)^(p.1.natDegree + p.2.natDegree) else 0

private def mass (p : R × R) : ℝ :=
  if irredSuppK p.1 = irredSuppK p.2 then
    (3/5:ℝ)^(p.1.natDegree + p.2.natDegree) else 0

private theorem amplified {D : ℕ} {p : R × R}
    (hd : D ≤ p.1.natDegree + p.2.natDegree) :
    |val p| ≤ (5/6:ℝ)^D * mass p := by
  unfold val mass
  split
  · have C : |∏ P ∈ irredSuppK p.1, c P| = 1 := by
      rw [Finset.abs_prod]
      apply prod_eq_one
      intro P _
      unfold c
      split <;> norm_num
    rw [abs_mul,C,one_mul,abs_of_nonneg (by positivity : 0 ≤ ((2:ℝ)⁻¹)^_),
      show ((2:ℝ)⁻¹) = (5/6:ℝ)*(3/5:ℝ) by norm_num,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd) (by positivity)
  · simp

private theorem sum_bound {D : ℕ} {A : Finset R} {U : Finset (R × R)}
    (hs : U ⊆ A ×ˢ A) (hd : ∀ p ∈ U, D ≤ p.1.natDegree + p.2.natDegree)
    (hb : (∑ p ∈ A ×ˢ A, mass p) ≤ Real.exp 32) :
    |∑ p ∈ U, val p| ≤ (5/6:ℝ)^D * Real.exp 32 := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (fun p hp => amplified (hd p hp))).trans ?_
  rw [←mul_sum]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hs ?_).trans hb)
    (by positivity)
  intro p _ _
  unfold mass
  split <;> positivity

private def boxVal (D m : ℕ) : ℝ :=
  ∏ P ∈ prefixPrimes D, (1 + c P * (∑ e ∈ range m, ((2:ℝ)⁻¹)^((e+1)*P.natDegree))^2)

private theorem get_box (D m : ℕ) (hd : D ≤ m) :
    ∃ A : Finset R, (∀ a ∈ A, a.Monic) ∧ (∀ a : R, a.Monic → a.natDegree ≤ D → a ∈ A) ∧
      boxVal D m = ∑ p ∈ A ×ˢ A, val p ∧
      (∑ p ∈ A ×ˢ A, mass p) ≤ Real.exp 32 := by
  obtain ⟨A,hm,hA,_,eq⟩ := Part58BVEuler.box D m hd
  refine ⟨A,hm,hA,?_,?_⟩
  · rw [sum_product]
    exact eq c ((2:ℝ)⁻¹)
  · have B := pair_bound D m
    rw [eq (fun _ => 1) (3/5:ℝ)] at B
    rw [sum_product]
    simpa only [mass,prod_const_one,one_mul] using B

private theorem pair_layer (i j : ℕ) :
    (∑ p ∈ monics (ZMod 2) i ×ˢ monics (ZMod 2) j, val p) =
      (2:ℝ)⁻¹ ^ i * ((2:ℝ)⁻¹ ^ j *
        ∑ A ∈ monics (ZMod 2) i, ∑ B ∈ monics (ZMod 2) j,
          if irredSuppK A = irredSuppK B then
            ∏ p ∈ irredSuppK A, (if p ∣ h then (1:ℝ) else -1) else 0) := by
  rw [sum_product]
  simp only [mul_sum]
  apply sum_congr rfl
  intro A hA
  apply sum_congr rfl
  intro B hB
  simp only [val,c,(mem_monic_layer.mp hA).2,(mem_monic_layer.mp hB).2,pow_add]
  split <;> ring

private def layer (i j : ℕ) : ℝ :=
  ∑ p ∈ monics (ZMod 2) i ×ˢ monics (ZMod 2) j, val p

private def cutoff (D : ℕ) : Finset R := monicDegLeFinsetK (ZMod 2) D

private theorem box_layers (D : ℕ) :
    (∑ i ∈ range (D+1), ∑ j ∈ range (D+1), layer i j) =
      ∑ p ∈ cutoff D ×ˢ cutoff D, val p := by
  unfold cutoff layer
  simp only [sum_product]
  rw [sum_layers]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun a _ => (sum_layers (fun b => val (a,b))).symm

private theorem box_gap (D m : ℕ) (hm : D ≤ m) :
    |boxVal D m - ∑ i ∈ range (D+1), ∑ j ∈ range (D+1), layer i j| ≤
      (5/6:ℝ)^D * Real.exp 32 := by
  obtain ⟨A,am,inc,eq,bd⟩ := get_box D m hm
  have sub : cutoff D ⊆ A := fun a ha =>
    inc a (mem_monicDegLeFinsetK.mp ha).1 (mem_monicDegLeFinsetK.mp ha).2
  have ss : cutoff D ×ˢ cutoff D ⊆ A ×ˢ A := product_subset_product sub sub
  rw [eq,box_layers,←sum_sdiff_eq_sub ss]
  refine sum_bound sdiff_subset ?_ bd
  intro p hp
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_sdiff.mp hp).1
  by_contra! hlt
  exact (mem_sdiff.mp hp).2 (mem_product.mpr
    ⟨mem_monicDegLeFinsetK.mpr ⟨am _ ha,by omega⟩,
     mem_monicDegLeFinsetK.mpr ⟨am _ hb,by omega⟩⟩)

private theorem layer_bound (i j : ℕ) :
    |layer i j| ≤ Real.exp 32 * (5/6:ℝ)^(max i j) := by
  obtain ⟨A,_,inc,_,bd⟩ := get_box (max i j) _ le_rfl
  rw [mul_comm]
  refine sum_bound ?_ ?_ bd
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨am,ad⟩ := mem_monic_layer.mp ha
    obtain ⟨bm,bd⟩ := mem_monic_layer.mp hb
    exact mem_product.mpr ⟨inc _ am (ad.le.trans (le_max_left ..)),
      inc _ bm (bd.le.trans (le_max_right ..))⟩
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    rw [(mem_monic_layer.mp ha).2,(mem_monic_layer.mp hb).2]
    omega

private theorem layer_limit :
    Tendsto (fun d => ∑ i ∈ range d, ∑ j ∈ range d, layer i j) atTop (𝓝 S) := by
  have gap (D : ℕ) :
      |prefixProduct D h - ∑ i ∈ range (D+1), ∑ j ∈ range (D+1), layer i j| ≤
        (5/6:ℝ)^D * Real.exp 32 := by
    apply le_of_tendsto (((pair_limit D).sub_const _).abs)
    filter_upwards [eventually_ge_atTop D] with m hm
    exact box_gap D m hm
  have pref : Tendsto (fun d => prefixProduct d h) atTop (𝓝 S) :=
    prefix_tendsto_singularSeries Part54CStripBinaryBox.shift_monic.ne_zero
  have z : Tendsto (fun d : ℕ => (5/6:ℝ)^d * Real.exp 32) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 5/6)
        (by norm_num)).mul_const (Real.exp 32)
  have t : Tendsto (fun D : ℕ => prefixProduct D h -
      ∑ i ∈ range (D+1), ∑ j ∈ range (D+1), layer i j) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) gap z
  have H := pref.sub t
  simp only [sub_sub_cancel,sub_zero] at H
  exact (tendsto_add_atTop_iff_nat 1).mp H

theorem pair_euler_of_support
    (hf : ∀ i j : ℕ, cum₂ pairKernel i j =
      (2:ℝ)⁻¹ ^ i * ((2:ℝ)⁻¹ ^ j *
        ∑ A ∈ monics (ZMod 2) i, ∑ B ∈ monics (ZMod 2) j,
          if irredSuppK A = irredSuppK B then
            ∏ p ∈ irredSuppK A, (if p ∣ h then (1:ℝ) else -1) else 0)) :
    PairEuler pairKernel := by
  have eq : cum₂ pairKernel = layer := by
    funext i j
    exact (hf i j).trans (pair_layer i j).symm
  unfold PairEuler
  rw [eq]
  exact ⟨layer_limit,Real.exp 32,5/6,by positivity,by norm_num,by norm_num,layer_bound⟩

/-- The actual double cumulative kernel has a positive singular limit and a
geometric coefficient bound uniform in both degrees. -/
theorem pair_euler : PairEuler pairKernel :=
  pair_euler_of_support pair_cum_support

end
end SuperPolyChar2.Part58CRT
#print axioms SuperPolyChar2.Part58CRT.pair_euler
