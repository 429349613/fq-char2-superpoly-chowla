import SuperPolyChar2.Part52ProductEnvelope
import SuperPolyChar2.Part32c1DirSelectionAndMertens

/-! # Finite local density for the concrete reduced prime sieve -/
namespace SuperPolyChar2.Part52LocalDensity

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32c Part52ProductEnvelope
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def primeBand (K : Type*) [Field K] [Fintype K] (a z : ℕ) : Finset K[X] :=
  (Icc a z).biUnion (monicIrredFinsetK K)

noncomputable def densityPrimes (h : K[X]) (z : ℕ) : Finset K[X] :=
  (primeBand K 1 z).filter (fun P => ¬ P∣h ∧ 4≤qK K^P.natDegree)

noncomputable def densityProduct (h : K[X]) (z : ℕ) : ℝ :=
  ∏ P ∈ densityPrimes h z, (1-1/((qK K:ℝ)^P.natDegree-1))

omit [CharP K 2] in
private theorem band_sum (a z : ℕ) (f : ℕ→ℝ) :
    ∑ P ∈ primeBand K a z, f P.natDegree =
      ∑ j ∈ Icc a z, (Iq K j:ℝ)*f j := by
  classical
  unfold primeBand
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro j _
    rw [sum_congr rfl (fun P hP => congrArg f (mem_monicIrredFinsetK_iff.mp hP).2.2)]
    simp [Iq,nsmul_eq_mul]
  · intro i _ j _ hne
    apply disjoint_left.mpr
    intro P hi hj
    exact hne ((mem_monicIrredFinsetK_iff.mp hi).2.2.symm.trans
      (mem_monicIrredFinsetK_iff.mp hj).2.2)

omit [CharP K 2] in
private theorem tail_subset {h : K[X]} (h0 : h≠0) (z : ℕ) :
    primeBand K (max 2 (h.natDegree+1)) z ⊆ densityPrimes h z := by
  intro P hp
  obtain ⟨j,hj,hpj⟩ := mem_biUnion.mp hp
  obtain ⟨_,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hpj
  have jlo := (mem_Icc.mp hj).1
  have jhi := (mem_Icc.mp hj).2
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨by omega,jhi⟩,hpj⟩,?_,?_⟩
  · intro hd
    have bad := natDegree_le_of_dvd hd h0
    exact (by omega : False)
  · rw [pd]
    have q2 : 2≤qK K := Fintype.one_lt_card
    calc
      4 = 2^2 := by decide
      _ ≤ qK K^2 := Nat.pow_le_pow_left q2 2
      _ ≤ qK K^j := Nat.pow_le_pow_right (by omega) (by omega)

/-- The concrete local product has a positive dimension-one scale for
every sufficiently large cutoff, including the binary forced-place convention. -/
theorem density_bounds {h : K[X]} (h0 : h≠0) {z : ℕ}
    (hz : max 2 (h.natDegree+1)≤z) :
    Real.exp (-(Real.log ((max 2 (h.natDegree+1):ℕ):ℝ)+16))/(z:ℝ) ≤ densityProduct h z ∧
    densityProduct h z ≤ Real.exp (Real.log ((max 2 (h.natDegree+1):ℕ):ℝ)+8)/(z:ℝ) := by
  classical
  let a := max 2 (h.natDegree+1)
  let q : ℝ := qK K
  let x (P : K[X]) := (q^P.natDegree)⁻¹
  let S := densityPrimes h z
  let B : ℝ := Real.log (a:ℝ)+4
  have q2 : 2≤q := qK_cast_ge_two
  have qp : 0<q := by linarith
  have ap : 1≤a := by dsimp [a]; omega
  have zn : 1≤z := ap.trans hz
  have zp : 0<(z:ℝ) := by exact_mod_cast zn
  have ax (P : K[X]) : 0≤x P := by positivity
  have xbound (P) (hp : P∈S) : x P≤1/4 := by
    have h : (4:ℝ)≤q^P.natDegree := by
      dsimp only [q]
      exact_mod_cast (mem_filter.mp hp).2.2
    simpa only [x, one_div] using ((inv_le_inv₀ (pow_pos qp _) (by norm_num : (0:ℝ)<4)).mpr h)
  have L : Real.log (z:ℝ)-B ≤ ∑ P ∈ S,x P := by
    have h := Part32c.sum_Iq_div_qpow_ge (K:=K) ap hz
    have logle : Real.log (z:ℝ)≤Real.log ((z+1:ℕ):ℝ) :=
      Real.log_le_log zp (by exact_mod_cast (Nat.le_succ z))
    have aa : (a:ℝ)≠0 := by positivity
    rw [Real.log_div (by positivity) aa] at h
    have lower : Real.log (z:ℝ)-B ≤
        ∑ j ∈ Icc a z, (Iq K j:ℝ)*(q^j)⁻¹ := by
      dsimp [B,q]
      simp only [div_eq_mul_inv] at h
      linarith only [logle,h]
    apply lower.trans
    rw [←band_sum]
    exact sum_le_sum_of_subset_of_nonneg (tail_subset h0 z) (fun _ _ _ => ax _)
  have H : (∑ P ∈ S,x P)≤Real.log (z:ℝ)+B := by
    apply (sum_le_sum_of_subset_of_nonneg
      (show S⊆primeBand K 1 z from filter_subset _ _) (fun _ _ _ => ax _)).trans
    change (∑ P ∈ primeBand K 1 z,(q^P.natDegree)⁻¹)≤_
    rw [band_sum (K:=K) 1 z (fun j => (q^j)⁻¹)]
    have harmonic := Part32c.sum_inv_Icc_le_log (show 1≤(1:ℕ) by decide) zn
    simp only [Nat.cast_one,div_one] at harmonic
    have leterm (j : ℕ) (hj : j∈Icc 1 z) :
        (Iq K j:ℝ)*(q^j)⁻¹ ≤ 1/(j:ℝ) := by
      have jp := (mem_Icc.mp hj).1
      have jpos : 0<(j:ℝ) := by exact_mod_cast (show 0<j from jp)
      rw [←div_eq_mul_inv]
      apply (div_le_div_iff₀ (pow_pos qp _) jpos).mpr
      dsimp [q]
      rw [one_mul]
      exact_mod_cast (show Iq K j*j≤qK K^j by simpa only [mul_comm] using Iq_upper_bound (K:=K) jp)
    have la : 0≤Real.log (a:ℝ) := Real.log_nonneg (by exact_mod_cast ap)
    exact (sum_le_sum leterm).trans (harmonic.trans (by dsimp [B]; linarith))
  have Q : (∑ P ∈ S,(x P)^2)≤2 := by
    apply (sum_le_sum_of_subset_of_nonneg
      (show S⊆primeBand K 1 z from filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
    change (∑ P ∈ primeBand K 1 z,((q^P.natDegree)⁻¹)^2)≤_
    rw [band_sum (K:=K) 1 z (fun j => ((q^j)⁻¹)^2)]
    have h := Part32c.sum_Iq_div_qpow_sq_le (K:=K) (z:=z) (show 1≤(1:ℕ) by decide)
    simp only [Nat.cast_one,one_mul,pow_one,div_eq_mul_inv,inv_pow] at h ⊢
    apply h.trans
    simpa only [div_eq_mul_inv] using (div_le_self (by norm_num : (0:ℝ)≤2) (by linarith : 1≤q))
  have product := reduced_local_density_scale S x zp (fun P _ => ax P) xbound L H Q
  have eq (P : K[X]) (hp : P∈S) : x P/(1-x P) = 1/(q^P.natDegree-1) := by
    have pos : 0<q^P.natDegree := pow_pos qp _
    have large : (4:ℝ)≤q^P.natDegree := by
      dsimp only [q]
      exact_mod_cast (mem_filter.mp hp).2.2
    dsimp [x]
    field_simp [pos.ne',show q^P.natDegree-1≠0 by linarith]
  have he : (∏ P ∈ S, (1-x P/(1-x P))) = densityProduct h z := by
    apply prod_congr rfl
    intro P hp
    rw [eq P hp]
  rw [he] at product
  have lowEq : -(B+6*(2:ℝ))=-(Real.log (a:ℝ)+16) := by dsimp [B]; ring
  have upEq : B+2*(2:ℝ)=Real.log (a:ℝ)+8 := by dsimp [B]; ring
  rw [lowEq,upEq] at product
  exact product

/-- A concrete degree bin whose upper endpoint is at most twice its
lower endpoint has uniformly bounded reduced-class probability mass. -/
theorem degree_bin_mass (h : K[X]) (z a b : ℕ) (a1 : 1≤a) (ab : a≤b) (ratio : b≤2*a) :
    (∑ P ∈ densityPrimes h z ∩ primeBand K a b,
      1/((qK K:ℝ)^P.natDegree-1)) ≤ (3:ℝ) := by
  classical
  let S := densityPrimes h z ∩ primeBand K a b
  let q : ℝ := qK K
  let x (P : K[X]) := (q^P.natDegree)⁻¹
  have q2 : 2≤q := qK_cast_ge_two
  have qp : 0<q := by linarith
  have bound (P) (hp : P∈S) : 1/(q^P.natDegree-1)≤(4/3:ℝ)*x P := by
    have big : (4:ℝ)≤q^P.natDegree := by
      dsimp only [q]
      exact_mod_cast (mem_filter.mp (mem_inter.mp hp).1).2.2
    dsimp [x]
    rw [←one_div (q^P.natDegree), mul_one_div]
    apply (div_le_div_iff₀ (by linarith : 0<q^P.natDegree-1) (pow_pos qp _)).mpr
    nlinarith only [big]
  have harmon : (∑ j∈Icc a b,(1:ℝ)/(j:ℝ)) ≤ 2 := by
    have H := Part32c.sum_inv_Icc_le_log a1 ab
    have ap : (0:ℝ)<a := by exact_mod_cast (show 0<a from a1)
    have bp : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
    have r : (b:ℝ)/(a:ℝ) ≤ 2 := by
      apply (div_le_iff₀ ap).mpr
      exact_mod_cast ratio
    have log2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have l := Real.log_le_log (div_pos bp ap) r
    have ai : (1:ℝ)/(a:ℝ) ≤ 1 := (div_le_one ap).mpr (by exact_mod_cast a1)
    exact H.trans (by linarith only [log2,l,ai])
  have wb : (∑ P∈primeBand K a b,x P)≤2 := by
    dsimp [x]
    rw [band_sum (K:=K) a b (fun j => (q^j)⁻¹)]
    apply le_trans _ harmon
    apply sum_le_sum
    intro j hj
    have jp := (mem_Icc.mp hj).1
    have jpos : 0<(j:ℝ) := by exact_mod_cast (show 0<j by omega)
    rw [←div_eq_mul_inv]
    apply (div_le_div_iff₀ (pow_pos qp _) jpos).mpr
    rw [one_mul]
    dsimp [q]
    have ub := Iq_upper_bound (K:=K) (by omega : 0<j)
    rw [mul_comm]
    exact_mod_cast ub
  calc
    _ ≤ ∑ P∈S,(4/3:ℝ)*x P := sum_le_sum bound
    _ = (4/3:ℝ)*∑ P∈S,x P := by rw [mul_sum]
    _ ≤ (4/3:ℝ)*2 := by
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => by dsimp [x]; positivity)).trans wb)
        (by norm_num)
    _ ≤ _ := by norm_num

end SuperPolyChar2.Part52LocalDensity

#print axioms SuperPolyChar2.Part52LocalDensity.density_bounds
#print axioms SuperPolyChar2.Part52LocalDensity.degree_bin_mass
