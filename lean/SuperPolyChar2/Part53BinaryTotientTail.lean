import SuperPolyChar2.Part48eTotientCofactors

/-! # Elementary binary finite-conductor and cofactor decay -/
namespace SuperPolyChar2.Part53BinaryTotientTail
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part33a Part36b1a Part46l5 Part47e Part48e
open scoped Classical
noncomputable section
abbrev F := ZMod 2
attribute [local instance] fintypeMonicDegK

private theorem single_cost (d : ℕ) (d2 : 2≤d) :
    (1+((2:ℝ)^d)⁻¹)^6 ≤ (63/32:ℝ)^d := by
  have Q : (4:ℝ)≤(2:ℝ)^d := by
    rw [show (4:ℝ)=2^2 by norm_num]
    exact pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ)) d2
  have I : ((2:ℝ)^d)⁻¹≤1/4 := by
    rw [one_div]
    exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr Q
  calc
    _ ≤ (5/4:ℝ)^6 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ (63/32:ℝ)^2 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) d2

private theorem total_degree {m : F[X]} (hm : m.Monic) :
    (∑ p∈irredSuppK m,p.natDegree)≤m.natDegree := by
  conv_rhs => rw [monic_eq_prod_irredSuppK hm]
  rw [natDegree_prod_of_monic _ _ (fun p hp => (monic_of_mem_irredSuppK hp).pow _)]
  apply sum_le_sum
  intro p hp
  rw [(monic_of_mem_irredSuppK hp).natDegree_pow]
  have pp := multK_pos_of_mem_irredSuppK hp
  exact Nat.le_mul_of_pos_left _ pp

/-- Degree-normalized inverse-totient cubed is bounded by an
exponential with base strictly smaller than two. This uses the
already verified majorant fBadModK, not a Mertens estimate. -/
theorem reciprocal_cube {m : F[X]} (hm : m.Monic) :
    (residueUnitCount m:ℝ)⁻¹^3 ≤ 144*(63/256:ℝ)^m.natDegree := by
  classical
  let S := irredSuppK m
  let L := S.filter (fun p => p.natDegree=1)
  let N := S.filter (fun p => p.natDegree≠1)
  have q : qK F=2 := by decide
  have lc : L.card≤2 := by
    have H : L⊆monicIrredFinsetK F 1 := by
      intro p hp
      obtain ⟨hs,hd⟩ := mem_filter.mp hp
      exact mem_monicIrredFinsetK_iff.mpr ⟨monic_of_mem_irredSuppK hs,irreducible_of_mem_irredSuppK hs,hd⟩
    have E : (monicIrredFinsetK F 1).card≤2 := by
      have G := Iq_upper_bound (K:=F) (d:=1) (by decide)
      simpa [q,Iq] using G
    exact (card_le_card H).trans E
  let C (p : F[X]) := (1+((2:ℝ)^p.natDegree)⁻¹)^6
  have linear : (∏ p∈L,C p)≤144 := by
    calc
      _ ≤ ∏ _p∈L,(12:ℝ) := Finset.prod_le_prod₀ (fun _ _=>by dsimp [C]; positivity)
        (fun p hp=>by dsimp [C]; rw [(mem_filter.mp hp).2]; norm_num)
      _ = (12:ℝ)^L.card := by simp
      _ ≤ (12:ℝ)^2 := pow_le_pow_right₀ (by norm_num) lc
      _ = _ := by norm_num
  have nd : (∑ p∈N,p.natDegree)≤m.natDegree :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans (total_degree hm)
  have nonlinear : (∏ p∈N,C p)≤(63/32:ℝ)^m.natDegree := by
    calc
      _ ≤ ∏ p∈N,(63/32:ℝ)^p.natDegree := Finset.prod_le_prod₀
        (fun _ _=>by dsimp [C]; positivity) (fun p hp => by
          obtain ⟨hs,h1⟩ := mem_filter.mp hp
          have pos := (irreducible_of_mem_irredSuppK hs).natDegree_pos
          exact single_cost _ (by omega))
      _ = (63/32:ℝ)^(∑ p∈N,p.natDegree) := prod_pow_eq_pow_sum ..
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) nd
  have prod : (fBadModK m)^6≤144*(63/32:ℝ)^m.natDegree := by
    unfold fBadModK
    rw [q,←prod_pow]
    simp only [Nat.cast_ofNat,zpow_neg,zpow_natCast]
    change (∏ p∈S,C p)≤_
    rw [←Finset.prod_filter_mul_prod_filter_not S (fun p=>p.natDegree=1)]
    exact mul_le_mul linear nonlinear (by dsimp [N,C]; positivity) (by norm_num)
  have pos : (0:ℝ)<residueUnitCount m := totient_pos hm
  have H := normalized_totient_cost hm
  rw [q,Nat.cast_ofNat] at H
  have R : ((2:ℝ)^m.natDegree)/(residueUnitCount m:ℝ)≤(fBadModK m)^2 :=
    (div_le_iff₀ pos).mpr (by simpa only [mul_comm] using H)
  have E := pow_le_pow_left₀ (by positivity : 0≤(2:ℝ)^m.natDegree/(residueUnitCount m:ℝ)) R 3
  have J : ((2:ℝ)^m.natDegree)^3*(residueUnitCount m:ℝ)⁻¹^3≤144*(63/32:ℝ)^m.natDegree :=
    (by simpa only [div_eq_mul_inv,mul_pow,←pow_mul] using E : _ ≤ (fBadModK m)^6).trans prod
  calc
    _ ≤ (144*(63/32:ℝ)^m.natDegree)/((2:ℝ)^m.natDegree)^3 :=
      (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact J)
    _ = _ := by
      rw [pow_right_comm, mul_div_assoc,←div_pow]
      norm_num

/-- Summable, explicit degree-layer bound for all binary cofactors;
restrictions such as squarefree and coprime only reduce this sum. -/
theorem reciprocal_cube_layer (d : ℕ) :
    (∑ m : MonicDegK F d,(residueUnitCount m.val:ℝ)⁻¹^3)≤144*(63/128:ℝ)^d := by
  calc
    _ ≤ ∑ _m : MonicDegK F d,144*(63/256:ℝ)^d :=
      sum_le_sum fun m _=>by simpa only [m.property.2] using reciprocal_cube m.property.1
    _ = _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul,card_monicDegK,show qK F=2 by decide,Nat.cast_pow,Nat.cast_ofNat]
      rw [show (63/128:ℝ)=2*(63/256) by norm_num,mul_pow]
      ring


/-- The total degree tail decays geometrically, uniformly in the upper cutoff. -/
theorem reciprocal_cube_tail (w L : ℕ) :
    (∑ j ∈ Finset.range L, ∑ m : MonicDegK F (w+j),
      (residueUnitCount m.val : ℝ)⁻¹^3) ≤
      (144*(63/128:ℝ)^w)/(1-63/128) := by
  let r : ℝ := 63/128
  have hr0 : 0 ≤ r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have S := summable_geometric_of_lt_one hr0 hr1
  calc
    _ ≤ ∑ j ∈ Finset.range L, 144*r^(w+j) :=
      sum_le_sum fun j _ => reciprocal_cube_layer (w+j)
    _ = (144*r^w)*(∑ j ∈ Finset.range L, r^j) := by
      simp only [pow_add, mul_assoc, Finset.mul_sum]
    _ ≤ (144*r^w)*(∑' j : ℕ, r^j) := by
      exact mul_le_mul_of_nonneg_left
        (S.sum_le_tsum _ (fun j _ => pow_nonneg hr0 j)) (by positivity)
    _ = _ := by rw [tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]


end
end SuperPolyChar2.Part53BinaryTotientTail
#print axioms SuperPolyChar2.Part53BinaryTotientTail.reciprocal_cube_layer