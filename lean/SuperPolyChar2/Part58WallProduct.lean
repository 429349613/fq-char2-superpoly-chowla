import SuperPolyChar2.Part58WallDefs

/-! # Controlled finite Euler products at the binary shift

The exponent cutoff m is independent of the prime-degree screen D. Holding D
fixed while sending m to infinity avoids any uniform-in-D local limit swap.
At 3/5 the two weighted products are bounded independently of both cutoffs.
-/
namespace SuperPolyChar2.Part58WallProduct
open Polynomial Finset Filter Char2Chowla.Part27a1
open Part58 Part53InfiniteSingular Part53AbsoluteRayBins
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 800000

def c (P : R) : ℝ := if P ∣ h then 1 else -1
def c1 (P : R) : ℝ := if P ∣ h then 1 else -1 / ((2:ℝ)^P.natDegree - 1)

theorem hit_degree {P : R} (hp : Irreducible P) (hd : P ∣ h) : P.natDegree = 1 := by
  rw [h,Part54CStripBinaryBox.shift_factor] at hd
  have pd := hp.natDegree_pos
  rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp).dvd_or_dvd hd with hx|hx
  · have le := natDegree_le_of_dvd hx X_ne_zero
    rw [natDegree_X] at le
    omega
  · have hm : (X + 1 : R).Monic := by
      simpa only [map_one] using (monic_X_add_C (1 : ZMod 2))
    have le := natDegree_le_of_dvd hx hm.ne_zero
    rw [show (X + 1 : R) = X + C (1 : ZMod 2) by rw [map_one],natDegree_X_add_C] at le
    omega

theorem c1_eq {P : R} (hp : Irreducible P) :
    c1 P = c P / ((2:ℝ)^P.natDegree - 1) := by
  unfold c1 c
  split_ifs with hP
  · norm_num [hit_degree hp hP]
  · rfl

private theorem geom_limit {d : ℕ} (hd : 0 < d) :
    Tendsto (fun m : ℕ => ∑ e ∈ range m, ((2:ℝ)⁻¹)^((e+1)*d)) atTop
      (𝓝 (1 / ((2:ℝ)^d-1))) := by
  have h2 : 1 < (2:ℝ)^d := one_lt_pow₀ (by norm_num) hd.ne'
  have ht := (hasSum_geometric_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ h2)).tendsto_sum_nat.mul_const ((2:ℝ)^d)⁻¹
  have he : (1-((2:ℝ)^d)⁻¹)⁻¹ * ((2:ℝ)^d)⁻¹ = 1 / ((2:ℝ)^d-1) := by
    field_simp
  rw [he] at ht
  refine ht.congr fun m => ?_
  rw [sum_mul]
  apply sum_congr rfl
  intro e _
  rw [Nat.mul_comm (e+1) d,pow_mul,inv_pow (2:ℝ) d,pow_succ]

private theorem prime_data {D : ℕ} {P : R} (hp : P ∈ prefixPrimes D) :
    P.Monic ∧ Irreducible P ∧ P.natDegree ≤ D :=
  Part53FixedRoughBinPrime.mem_primesUpTo.mp hp

private theorem local_limit {P : R} (hp : Irreducible P) :
    1 + c P * (1/((2:ℝ)^P.natDegree-1))^2 =
      singular (Fintype.card (ZMod 2) ^ P.natDegree : ℝ) (decide (P ∣ h)) := by
  have nz : (2:ℝ)^P.natDegree-1 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (one_lt_pow₀ (by norm_num) hp.natDegree_pos.ne'))
  unfold c singular
  by_cases hP : P ∣ h
  · norm_num [hP,ZMod.card,hit_degree hp hP]
  · simp only [hP,decide_false,Bool.false_eq_true,ite_false,ZMod.card,Nat.cast_ofNat]
    field_simp
    ring

theorem pair_limit (D : ℕ) :
    Tendsto (fun m : ℕ => ∏ P ∈ prefixPrimes D,
      (1 + c P * (∑ e ∈ range m, ((2:ℝ)⁻¹)^((e+1)*P.natDegree))^2))
      atTop (𝓝 (prefixProduct D h)) := by
  unfold prefixProduct Part53MovingBoxes.singularTail
  apply tendsto_finsetProd
  intro P hp
  have pi := (prime_data hp).2.1
  rw [←local_limit pi]
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul ((geom_limit pi.natDegree_pos).pow 2))

theorem mixed_limit (D : ℕ) :
    Tendsto (fun m : ℕ => ∏ P ∈ prefixPrimes D,
      (1 + c1 P * ∑ e ∈ range m, ((2:ℝ)⁻¹)^((e+1)*P.natDegree)))
      atTop (𝓝 (prefixProduct D h)) := by
  unfold prefixProduct Part53MovingBoxes.singularTail
  apply tendsto_finsetProd
  intro P hp
  have pi := (prime_data hp).2.1
  rw [←local_limit pi, show c P * (1/((2:ℝ)^P.natDegree-1))^2 =
      c1 P * (1/((2:ℝ)^P.natDegree-1)) by rw [c1_eq pi]; ring]
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul (geom_limit pi.natDegree_pos))

private theorem geo_bound (m d : ℕ) (hd : 0 < d) :
    (∑ e ∈ range m, (3/5:ℝ)^((e+1)*d)) ≤ (5/2:ℝ) * (3/5:ℝ)^d := by
  let x : ℝ := (3/5:ℝ)^d
  have xp : 0 ≤ x := by unfold x; positivity
  have xu : x ≤ 3/5 := by
    simpa only [pow_one] using
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/5) (by norm_num) (show 1≤d from hd))
  have xt : x < 1 := by linarith
  have b : ∑ e ∈ range m, x^e ≤ 5/2 := by
    refine ((summable_geometric_of_lt_one xp xt).sum_le_tsum (range m)
      (fun _ _ => by positivity)).trans ?_
    rw [tsum_geometric_of_lt_one xp xt,← one_div,div_le_iff₀ (by linarith : 0 < 1-x)]
    linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right b xp)
  rw [sum_mul]
  apply sum_congr rfl
  intro e _
  rw [Nat.mul_comm (e+1) d,pow_mul,pow_succ]

private theorem c1_bound {P : R} (hp : Irreducible P) :
    |c1 P| ≤ (5/2:ℝ) * (3/5:ℝ)^P.natDegree := by
  have bound : (2:ℝ) ≤ 2^P.natDegree := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 1≤P.natDegree from hp.natDegree_pos)
  have absC : |c P| = 1 := by unfold c; split <;> norm_num
  rw [c1_eq hp,abs_div,absC,abs_of_pos (by linarith : 0 < (2:ℝ)^P.natDegree-1)]
  calc
    _ ≤ 2 * ((2:ℝ)⁻¹)^P.natDegree := by
      rw [inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by linarith) (by positivity)]
      linarith
    _ ≤ _ := mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (by positivity) (by positivity)

private theorem total_bound (D : ℕ) :
    (∏ P ∈ prefixPrimes D, (1 + ((5/2:ℝ) * (3/5:ℝ)^P.natDegree)^2)) ≤ Real.exp 32 := by
  refine (Real.prod_one_add_le_exp_sum (prefixPrimes D)
    (f:=fun P => ((5/2:ℝ) * (3/5:ℝ)^P.natDegree)^2) (fun _ => sq_nonneg _)).trans ?_
  apply Real.exp_le_exp.mpr
  have maps (P : R) (hp : P ∈ prefixPrimes D) : P.natDegree ∈ range (D+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (prime_data hp).2.2)
  rw [← sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ d ∈ range (D+1), (5/2:ℝ)^2 * (18/25:ℝ)^d := by
      apply sum_le_sum
      intro d _
      have bd : (((prefixPrimes D).filter fun P => P.natDegree=d).card : ℝ) ≤ (2:ℝ)^d := by
        have b := monic_degree_bin_le (prefixPrimes D) d (fun _ hp => (prime_data hp).1)
        rw [ZMod.card] at b
        exact_mod_cast b
      rw [sum_congr rfl (fun P hp => by rw [(mem_filter.mp hp).2] :
        ∀ P ∈ (prefixPrimes D).filter (fun P => P.natDegree=d),
          ((5/2:ℝ) * (3/5:ℝ)^P.natDegree)^2 = ((5/2:ℝ) * (3/5:ℝ)^d)^2),
        sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right bd (sq_nonneg _)).trans_eq ?_
      rw [mul_pow,pow_right_comm (3/5:ℝ),show (18/25:ℝ)=2*(3/5:ℝ)^2 by norm_num,mul_pow]
      ring
    _ ≤ _ := by
      rw [← mul_sum]
      have t := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤18/25)
        (by norm_num)).sum_le_tsum (range (D+1)) (fun _ _ => by positivity)
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at t
      linarith

theorem pair_bound (D m : ℕ) :
    (∏ P ∈ prefixPrimes D,
      (1 + (1:ℝ) * (∑ e ∈ range m, (3/5:ℝ)^((e+1)*P.natDegree))^2)) ≤ Real.exp 32 := by
  refine le_trans ?_ (total_bound D)
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro P hp
  rw [one_mul]
  exact add_le_add_right (pow_le_pow_left₀ (by positivity)
    (geo_bound m _ (prime_data hp).2.1.natDegree_pos) 2) _

theorem mixed_bound (D m : ℕ) :
    (∏ P ∈ prefixPrimes D,
      (1 + |c1 P| * ∑ e ∈ range m, (3/5:ℝ)^((e+1)*P.natDegree))) ≤ Real.exp 32 := by
  refine le_trans ?_ (total_bound D)
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro P hp
  rw [pow_two]
  have pi := (prime_data hp).2.1
  exact add_le_add_right (mul_le_mul (c1_bound pi) (geo_bound m _ pi.natDegree_pos)
    (by positivity) (by positivity)) _

end
end SuperPolyChar2.Part58WallProduct
#print axioms SuperPolyChar2.Part58WallProduct.pair_limit
#print axioms SuperPolyChar2.Part58WallProduct.mixed_limit
#print axioms SuperPolyChar2.Part58WallProduct.pair_bound
#print axioms SuperPolyChar2.Part58WallProduct.mixed_bound
