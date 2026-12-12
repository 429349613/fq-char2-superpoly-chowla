import SuperPolyChar2.Part58Euler
import SuperPolyChar2.Part58WallProduct
import SuperPolyChar2.Part47jCharacterWeights

/-! # Exact common-support formula for the cumulative CRT layer -/
namespace SuperPolyChar2.Part58Euler
open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open Part36b1b Part36b2b Part46f Part46h1 Part47c Part58
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
attribute [local instance] fintypeMonicDegK

/-- Summing successive degrees of a normalized divisor kernel amounts
to averaging the exact divisor sum on a single monic layer. -/
theorem divisor_average (v : R → ℝ) (i : ℕ) :
    (∑ r ∈ range (i+1), ∑ a ∈ monics (ZMod 2) r, (2:ℝ)⁻¹^r * v a) =
      (2:ℝ)⁻¹^i * ∑ A ∈ monics (ZMod 2) i, ∑ a ∈ monicDivisorsK A, v a := by
  rw [← Part53AdditiveVaughanArithmetic.pair_layer (fun a _ => v a), mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  have ri := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have card {K : Type} [Field K] [Fintype K] (d : ℕ) : (monics K d).card = (qK K)^d := by
    rw [monics,card_image_of_injective _ Subtype.val_injective,card_univ,card_monicDegK]
  rw [sum_const, nsmul_eq_mul, card,show qK (ZMod 2) = 2 by simp [qK], Nat.cast_pow, Nat.cast_ofNat,
    inv_pow,inv_pow,show (2:ℝ)^i = 2^(i-r)*2^r by rw [←pow_add,Nat.sub_add_cancel ri]]
  field_simp

def joint (a c : R) : ℝ :=
  if gcd a c ∣ h then (muK a : ℝ)*(muK c : ℝ)*2^(gcd a c).natDegree else 0

theorem joint_normalize {a c : R} (am : a.Monic) (cm : c.Monic) :
    (if gcd a c ∣ h then (muK a : ℝ)*(muK c : ℝ) / (2:ℝ)^(lcm a c).natDegree else 0) =
      (2:ℝ)⁻¹^a.natDegree * ((2:ℝ)⁻¹^c.natDegree * joint a c) := by
  have gn := ne_zero_of_dvd_ne_zero am.ne_zero (gcd_dvd_left a c)
  have ln := ne_zero_of_dvd_ne_zero (am.mul cm).ne_zero (lcm_dvd_mul a c)
  have D : (gcd a c).natDegree + (lcm a c).natDegree = a.natDegree+c.natDegree := by
    rw [←natDegree_mul gn ln, ←natDegree_mul am.ne_zero cm.ne_zero]
    exact le_antisymm (natDegree_le_of_dvd (gcd_mul_lcm a c).dvd (am.mul cm).ne_zero)
      (natDegree_le_of_dvd (gcd_mul_lcm a c).symm.dvd (mul_ne_zero gn ln))
  unfold joint
  split
  · have E := congrArg (fun i => (2:ℝ)^i) D
    simp only [pow_add] at E
    rw [inv_pow,inv_pow]
    field_simp
    linear_combination -((muK a : ℝ)*(muK c : ℝ)) * E
  · ring

theorem pair_cum_divisors (i j : ℕ) :
    cum₂ pairKernel i j = (2:ℝ)⁻¹ ^ i * ((2:ℝ)⁻¹ ^ j *
      ∑ A ∈ monics (ZMod 2) i, ∑ B ∈ monics (ZMod 2) j,
      ∑ a ∈ monicDivisorsK A, ∑ c ∈ monicDivisorsK B, joint a c) := by
  let Z (a : R) := (2:ℝ)⁻¹ ^ j *
    ∑ B ∈ monics (ZMod 2) j, ∑ c ∈ monicDivisorsK B, joint a c
  calc
    _ = ∑ r ∈ range (i+1), ∑ a ∈ monics (ZMod 2) r, (2:ℝ)⁻¹ ^ r * Z a := by
      refine sum_congr rfl fun r _ => ?_
      unfold pairKernel
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      obtain ⟨am,ad⟩ := mem_monic_layer.mp ha
      unfold Z
      rw [← divisor_average, mul_sum]
      apply sum_congr rfl
      intro s _
      rw [mul_sum]
      apply sum_congr rfl
      intro c hc
      obtain ⟨cm,cd⟩ := mem_monic_layer.mp hc
      rw [joint_normalize am cm, ad, cd]
    _ = _ := by
      rw [divisor_average]
      unfold Z
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun A _ => ?_
      rw [←mul_sum,sum_comm]

/-- The two signs tied to an intersection of prime supports. -/
private def W (p : R) : ℝ := if p ∣ h then 2^p.natDegree else 0

private theorem mu_prod {K : Type} [Field K] {A : Finset K[X]} (pa : ∀ p ∈ A, p.Monic ∧ Prime p) :
    (muK (∏ p ∈ A,p) : ℝ) = (-1:ℝ)^A.card := by
  have pm p hp := (pa p hp).1
  have hm : (∏ p ∈ A,p).Monic := monic_prod_of_monic A id pm
  have sf := squarefree_of_monic_prod_primes_K A pm (fun p hp => (pa p hp).2)
  have nd := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp sf
  have hcard : (normalizedFactors (∏ p ∈ A,p)).card = A.card := by
    rw [← Multiset.toFinset_card_of_nodup nd]
    exact congrArg Finset.card (irredSuppK_prod_monic_primes A pa)
  rw [muK,ite_eq_left sf,hcard]
  norm_num

private theorem gcd_prod {A B : Finset R}
    (pa : ∀ p ∈ A, p.Monic ∧ Prime p) (pb : ∀ p ∈ B, p.Monic ∧ Prime p) :
    gcd (∏ p ∈ A,p) (∏ p ∈ B,p) = ∏ p ∈ A ∩ B,p := by
  let a := ∏ p ∈ A,p
  let b := ∏ p ∈ B,p
  have am : a.Monic := monic_prod_of_monic A id (fun p hp => (pa p hp).1)
  have bm : b.Monic := monic_prod_of_monic B id (fun p hp => (pb p hp).1)
  have gn := ne_zero_of_dvd_ne_zero am.ne_zero (gcd_dvd_left a b)
  have gs : Squarefree (gcd a b) := (squarefree_of_monic_prod_primes_K A
    (fun p hp => (pa p hp).1) (fun p hp => (pa p hp).2)).squarefree_of_dvd (gcd_dvd_left a b)
  have G : irredSuppK (gcd a b) = A ∩ B := by
    have sa : irredSuppK a = A := irredSuppK_prod_monic_primes A pa
    have sb : irredSuppK b = B := irredSuppK_prod_monic_primes B pb
    ext p
    rw [mem_inter, ← sa, ← sb, mem_irredSuppK_iff gn,mem_irredSuppK_iff am.ne_zero,
      mem_irredSuppK_iff bm.ne_zero]
    exact ⟨fun ⟨pm,pi,pd⟩ => ⟨⟨pm,pi,pd.trans (gcd_dvd_left ..)⟩,
      ⟨pm,pi,pd.trans (gcd_dvd_right ..)⟩⟩,
      fun ⟨⟨pm,pi,pd⟩,⟨_,_,pe⟩⟩ => ⟨pm,pi,dvd_gcd pd pe⟩⟩
  have product {K : Type} [Field K] {D : K[X]} (dm : D.Monic) (ds : Squarefree D) :
      (∏ p ∈ irredSuppK D, p) = D := by
    have nd := (squarefree_iff_nodup_normalizedFactors dm.ne_zero).mp ds
    rw [irredSuppK, ← Multiset.toFinset_eq nd]
    simpa [Finset.prod] using prod_normalizedFactors_monic dm
  rw [← G]
  exact (product ((normalize_eq_self_iff_monic gn).mp (_root_.normalize_gcd _ _)) gs).symm

private theorem joint_prod {A B : Finset R}
    (pa : ∀ p ∈ A, p.Monic ∧ Prime p) (pb : ∀ p ∈ B, p.Monic ∧ Prime p) :
    joint (∏ p ∈ A,p) (∏ p ∈ B,p) =
      (-1:ℝ)^A.card * (-1:ℝ)^B.card * ∏ p ∈ A ∩ B, W p := by
  have m (p) (hp : p ∈ A ∩ B) := (pa p (mem_inter.mp hp).1).1
  have pr (p) (hp : p ∈ A ∩ B) := (pa p (mem_inter.mp hp).1).2
  rw [joint,gcd_prod pa pb,mu_prod pa,mu_prod pb,prod_monic_primes_dvd_iff_K m pr]
  split
  · next e =>
      rw [natDegree_prod_of_monic _ (fun p => p) m, ←prod_pow_eq_pow_sum]
      congr 1
      exact prod_congr rfl (fun p hp => (ite_eq_left (e p hp)).symm)
  · next e =>
      push Not at e
      obtain ⟨p,hp,nd⟩ := e
      rw [prod_eq_zero hp (show W p = 0 from ite_eq_right nd), mul_zero]

private def collapse (A B : Finset R) : ℝ :=
  ∑ U ∈ A.powerset, ∑ V ∈ B.powerset,
    (-1:ℝ)^U.card * (-1:ℝ)^V.card * ∏ p ∈ U ∩ V, W p

private theorem inner_collapse (U B : Finset R) :
    (∑ V ∈ B.powerset, (-1:ℝ)^U.card * (-1:ℝ)^V.card * ∏ p ∈ U ∩ V, W p) =
      (-1:ℝ)^U.card * ∏ p ∈ B, (1 + -(if p ∈ U then W p else 1)) := by
  rw [prod_one_add,mul_sum]
  apply sum_congr rfl
  intro V _
  rw [prod_neg,prod_ite_mem,inter_comm U V,mul_assoc]

private theorem collapse_zero {A B : Finset R} (bad : ¬ B ⊆ A) :
    collapse A B = 0 := by
  obtain ⟨p,pb,pa⟩ := Finset.not_subset.mp bad
  unfold collapse
  apply sum_eq_zero
  intro U hu
  have pu : p ∉ U := fun hp => pa (mem_powerset.mp hu hp)
  rw [inner_collapse, prod_eq_zero pb (by simp [pu]),mul_zero]

private theorem collapse_comm (A B : Finset R) : collapse A B = collapse B A := by
  unfold collapse
  rw [sum_comm]
  exact sum_congr rfl fun V _ => sum_congr rfl fun U _ => by rw [inter_comm U V,mul_comm
    ((-1:ℝ)^U.card) ((-1:ℝ)^V.card)]

private theorem collapse_eq (A B : Finset R) :
    collapse A B = if A = B then ∏ p ∈ A, (W p - 1) else 0 := by
  split
  · subst B
    unfold collapse
    rw [sum_eq_single_of_mem A (mem_powerset.mpr (Subset.refl _))]
    · rw [inner_collapse, ←prod_neg]
      apply prod_congr rfl
      intro p hp
      rw [ite_eq_left hp]
      ring
    · intro U hu hne
      have bad : ¬ A ⊆ U := fun h => hne (Subset.antisymm (mem_powerset.mp hu) h)
      obtain ⟨p,pa,pu⟩ := Finset.not_subset.mp bad
      rw [inner_collapse,prod_eq_zero pa (by simp [pu]),mul_zero]
  · next hne =>
      by_cases sub : B ⊆ A
      · rw [collapse_comm]
        exact collapse_zero (fun e => hne (Subset.antisymm e sub))
      · exact collapse_zero sub

section Generic

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeDegreeLTK

/-- Index squarefree monic divisors by subsets of the prime support. -/
theorem divisor_sqfree_powerset {F : K[X]} (hm : F.Monic) (v : K[X] → ℝ) :
    (∑ D ∈ (monicDivisorsK F).filter Squarefree, v D) =
      ∑ U ∈ (irredSuppK F).powerset, v (∏ p ∈ U,p) := by
  classical
  let T := irredSuppK F
  let prodP := fun U : Finset K[X] => ∏ p ∈ U,p
  have stats {U : Finset K[X]} (hu : U ⊆ T) :
      (prodP U).Monic ∧ Squarefree (prodP U) ∧ irredSuppK (prodP U)=U ∧ prodP U ∣ F := by
    have hm' (p) (hp:p∈U) := monic_of_mem_irredSuppK (hu hp)
    have hprime (p) (hp:p∈U) := prime_of_mem_irredSuppK (hu hp)
    exact ⟨monic_prod_of_monic U id hm', squarefree_of_monic_prod_primes_K U hm' hprime,
      irredSuppK_prod_monic_primes U (fun p h => ⟨hm' p h,hprime p h⟩),
      (prod_monic_primes_dvd_iff_K hm' hprime F).mpr (fun p h =>
        ((mem_irredSuppK_iff hm.ne_zero).mp (hu h)).2.2)⟩
  have setEq : (monicDivisorsK F).filter Squarefree = T.powerset.image prodP := by
    ext D
    constructor
    · intro hd
      obtain ⟨hd,hs⟩ := mem_filter.mp hd
      obtain ⟨hD,hDF⟩ := (mem_monicDivisorsK hm.ne_zero).mp hd
      have nd := (squarefree_iff_nodup_normalizedFactors hD.ne_zero).mp hs
      have H : prodP (irredSuppK D) = D := by
        unfold prodP
        unfold irredSuppK Finset.prod
        rw [Multiset.toFinset_val,Multiset.map_id',Multiset.dedup_eq_self.mpr nd]
        exact (prod_normalizedFactors_eq hD.ne_zero).trans hD.normalize_eq_self
      refine mem_image.mpr ⟨irredSuppK D,mem_powerset.mpr ?_, H⟩
      intro p hp
      obtain ⟨pm,pi,pd⟩ := (mem_irredSuppK_iff hD.ne_zero).mp hp
      exact (mem_irredSuppK_iff hm.ne_zero).mpr ⟨pm,pi,pd.trans hDF⟩
    · intro hi
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hi
      obtain ⟨hmU,hs,_,hD⟩ := stats (mem_powerset.mp hU)
      exact mem_filter.mpr ⟨(mem_monicDivisorsK hm.ne_zero).mpr ⟨hmU,hD⟩,hs⟩
  have inj : Set.InjOn prodP T.powerset := by
    intro U hU V hV eq
    exact (stats (mem_powerset.mp hU)).2.2.1.symm.trans
      ((congrArg irredSuppK eq).trans (stats (mem_powerset.mp hV)).2.2.1)
  rw [setEq,sum_image inj]

end Generic

theorem joint_divisor_collapse {A B : R} (am : A.Monic) (bm : B.Monic) :
    (∑ a ∈ monicDivisorsK A, ∑ c ∈ monicDivisorsK B, joint a c) =
      if irredSuppK A = irredSuppK B then
        ∏ p ∈ irredSuppK A, (if p ∣ h then (1:ℝ) else -1) else 0 := by
  calc
    _ = ∑ a ∈ (monicDivisorsK A).filter Squarefree,
          ∑ c ∈ (monicDivisorsK B).filter Squarefree, joint a c := by
      rw [sum_filter]
      refine sum_congr rfl fun a _ => ?_
      by_cases sa : Squarefree a
      · rw [ite_eq_left sa,sum_filter]
        refine sum_congr rfl fun c _ => ?_
        by_cases sc : Squarefree c
        · rw [ite_eq_left sc]
        · simp [joint,muK,sc]
      · simp [joint,muK,sa]
    _ = collapse (irredSuppK A) (irredSuppK B) := by
      rw [divisor_sqfree_powerset am]
      unfold collapse
      refine sum_congr rfl fun U hu => ?_
      rw [divisor_sqfree_powerset bm]
      apply sum_congr rfl
      intro V hv
      exact joint_prod (fun _ hp => ⟨monic_of_mem_irredSuppK (mem_powerset.mp hu hp),
        prime_of_mem_irredSuppK (mem_powerset.mp hu hp)⟩)
        (fun _ hp => ⟨monic_of_mem_irredSuppK (mem_powerset.mp hv hp),
        prime_of_mem_irredSuppK (mem_powerset.mp hv hp)⟩)
    _ = _ := by
      rw [collapse_eq]
      split
      · refine prod_congr rfl fun p hp => ?_
        by_cases d : p ∣ h
        · norm_num [W,d,Part58WallProduct.hit_degree (irreducible_of_mem_irredSuppK hp) d]
        · simp [W,d]
      · rfl

/-- The only surviving terms have identical prime support, and every local weight has norm one. -/
theorem pair_cum_support (i j : ℕ) :
    cum₂ pairKernel i j = (2:ℝ)⁻¹ ^ i * ((2:ℝ)⁻¹ ^ j *
      ∑ A ∈ monics (ZMod 2) i, ∑ B ∈ monics (ZMod 2) j,
      if irredSuppK A = irredSuppK B then
        ∏ p ∈ irredSuppK A, (if p ∣ h then (1:ℝ) else -1) else 0) := by
  rw [pair_cum_divisors]
  congr 2
  exact sum_congr rfl fun A hA => sum_congr rfl fun B hB =>
    joint_divisor_collapse (mem_monic_layer.mp hA).1 (mem_monic_layer.mp hB).1

end
end SuperPolyChar2.Part58Euler
