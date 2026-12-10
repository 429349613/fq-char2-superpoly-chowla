import SuperPolyChar2.Part46aBuchstab
import SuperPolyChar2.Part32c1DirSelectionAndMertens
import Char2Chowla.Part27b2ABinPackAndRankinFq

/-! # Finite Bonferroni approximation on the monic polynomial layers -/

namespace SuperPolyChar2.Part46i

open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part46a
open scoped Classical
attribute [local instance] fintypeMonicDegK

private theorem partial_binomial (v l : ℕ) :
    ∑ j ∈ range (l+1), (-1:ℝ)^j * (v+1).choose j = (-1:ℝ)^l * v.choose l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

private theorem count_remainder (v k : ℕ) :
    |(if v=0 then (1:ℝ) else 0) -
      ∑ j ∈ range k, (-1:ℝ)^j * v.choose j| ≤ v.choose k := by
  cases k with
  | zero => split <;> simp [*]
  | succ l =>
    cases v with
    | zero =>
      simp only [ite_true,Nat.choose_zero_succ, Nat.cast_zero]
      rw [sum_range_succ']
      simp
    | succ v =>
      simp only [Nat.succ_ne_zero, ite_false,zero_sub,abs_neg]
      rw [partial_binomial,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
        abs_of_nonneg (Nat.cast_nonneg _),Nat.choose_succ_succ,Nat.cast_add]
      exact le_add_of_nonneg_right (by positivity)

private theorem binom_lower (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (m : ℕ) :
    x^(m+1)+(m+1)*y*x^m ≤ (x+y)^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    rw [pow_succ (x+y) (m+1)]
    apply le_trans _ h
    push_cast
    rw [pow_succ x m]
    simp only [pow_succ]
    nlinarith only [show 0 ≤ ((m:ℝ)+1)*y^2*x^m by positivity]

/-- Factorial bound for the elementary symmetric sum of nonnegative weights. -/
theorem subset_moment {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0≤w i) (k : ℕ) :
    (k.factorial : ℝ) * (∑ U ∈ s.powersetCard k, ∏ x ∈ U, w x) ≤ (∑ i ∈ s, w i)^k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k => simp [powersetCard_eq_empty.mpr (by simp : (∅ : Finset ι).card < k+1)]
  | @insert x s hx ih =>
    cases k with
    | zero => simp [powersetCard_zero]
    | succ k =>
      have hxin {j} {U : Finset ι} (hU : U ∈ s.powersetCard j) :
          x ∉ U := fun h => hx ((mem_powersetCard.mp hU).1 h)
      have dis : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert x)) := by
        apply disjoint_left.mpr
        intro V h he
        obtain ⟨U, hu, eq⟩ := mem_image.mp he
        exact hxin h (eq ▸ mem_insert_self x U)
      rw [powersetCard_succ_insert hx, sum_union dis, sum_image]
      · have prod (U) (hU : U ∈ s.powersetCard k) :
            (∏ z ∈ insert x U,w z) = w x*(∏ z ∈ U,w z) := prod_insert (hxin hU)
        rw [sum_congr rfl prod, ← mul_sum, sum_insert hx, mul_add]
        have h1 := ih (k+1)
        have h2 := mul_le_mul_of_nonneg_left (ih k)
          (mul_nonneg (show 0≤(k:ℝ)+1 by positivity) (hw x))
        have hfac : ((k+1).factorial : ℝ) = ((k:ℝ)+1) * k.factorial := by
          rw [Nat.factorial_succ]; push_cast; ring
        calc
          _ ≤ (∑ i ∈ s,w i)^(k+1)+((k:ℝ)+1)*w x*(∑ i ∈ s,w i)^k := by
            apply add_le_add h1
            rw [hfac]; linarith only [h2]
          _ ≤ _ := by
            simpa only [add_comm (w x)] using
              binom_lower (∑ i ∈ s,w i) (w x) (sum_nonneg fun i _ => hw i) (hw x) k
      · intro U hU V hV eq
        have hh := congrArg (fun t : Finset ι => t.erase x) eq
        simpa only [erase_insert (hxin hU),erase_insert (hxin hV)] using hh

variable (K : Type*) [Field K] [Fintype K] [CharP K 2]

noncomputable def sievePrimes (z : ℕ) : Finset K[X] := smoothPrimesK K (z-1)

noncomputable def divisibilityMoment (z j : ℕ) (F : K[X]) : ℝ :=
  ∑ U ∈ (sievePrimes K z).powersetCard j,
    if (∏ p ∈ U,p) ∣ F then (1:ℝ) else 0

/-- Truncation before order k, with a real coefficient on each squarefree modulus. -/
noncomputable def roughWeight (z k : ℕ) (F : K[X]) : ℝ :=
  ∑ j ∈ range k, (-1:ℝ)^j * divisibilityMoment K z j F

omit [CharP K 2] in
private theorem moment_eq_choose (z j : ℕ) (F : K[X]) :
    divisibilityMoment K z j F = (((sievePrimes K z).filter (· ∣ F)).card.choose j : ℕ) := by
  classical
  unfold divisibilityMoment
  rw [Finset.sum_boole, ← card_powersetCard]
  apply congrArg (fun t : Finset (Finset K[X]) => (t.card:ℝ))
  ext U
  constructor
  · intro h
    obtain ⟨hU,hF⟩ := mem_filter.mp h
    obtain ⟨hU',hc⟩ := mem_powersetCard.mp hU
    refine mem_powersetCard.mpr ⟨fun p hp => mem_filter.mpr ⟨hU' hp,?_⟩,hc⟩
    exact (dvd_prod_of_mem id hp).trans hF
  · intro h
    obtain ⟨hu,hc⟩ := mem_powersetCard.mp h
    have hs {p} (hp : p∈U) := mem_smoothPrimesK_iff.mp (mem_filter.mp (hu hp)).1
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun p hp => (mem_filter.mp (hu hp)).1,hc⟩,
      (prod_monic_primes_dvd_iff_K (fun _ hp => (hs hp).1)
        (fun _ hp => (hs hp).2.1.prime) F).mpr fun _ hp => (mem_filter.mp (hu hp)).2⟩

omit [CharP K 2] in
/-- Pointwise absolute error charged to k distinct prime divisors.
The case k=0 corresponds to the empty truncation. -/
theorem rough_weight_error (z k : ℕ) {F : K[X]} (hF : F ≠ 0) :
    |(if Rough z F then (1:ℝ) else 0) - roughWeight K z k F| ≤ divisibilityMoment K z k F := by
  classical
  let S := (sievePrimes K z).filter (· ∣ F)
  have same : Rough z F ↔ S.card=0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    constructor
    · rintro hr p hp
      obtain ⟨hm,hi,hd⟩ := mem_smoothPrimesK_iff.mp (mem_filter.mp hp).1
      have hh := hr p ((Polynomial.mem_normalizedFactors_iff hF).mpr ⟨hi,hm,(mem_filter.mp hp).2⟩)
      have := hi.natDegree_pos
      omega
    · intro h p hp
      obtain ⟨hi,hm,hpF⟩ := (Polynomial.mem_normalizedFactors_iff hF).mp hp
      by_contra! hn
      exact h p (mem_filter.mpr ⟨mem_smoothPrimesK_iff.mpr ⟨hm,hi,by omega⟩,hpF⟩)
  simpa only [same,roughWeight,moment_eq_choose,S] using count_remainder S.card k

noncomputable def primeMass (z : ℕ) : ℝ :=
  ∑ p ∈ sievePrimes K z, ((qK K:ℝ)^p.natDegree)⁻¹

omit [CharP K 2] in
private theorem divisor_sum_le (n : ℕ) (D : K[X]) (hm : D.Monic) :
    (∑ F : MonicDegK K n, if D∣F.1 then (1:ℝ) else 0) ≤
      (qK K:ℝ)^n *((qK K:ℝ)^D.natDegree)⁻¹ := by
  classical
  rw [Finset.sum_boole]
  change ((dvdFinsetK K n D).card:ℝ) ≤ _
  rw [card_monicDegK_dvd n hm]
  by_cases h : D.natDegree≤n
  · rw [ite_eq_left h]
    have hq : 0 < (qK K:ℝ) := by exact_mod_cast Fintype.card_pos (α:=K)
    push_cast
    rw [show (qK K:ℝ)^n = (qK K:ℝ)^(n-D.natDegree)*(qK K:ℝ)^D.natDegree by
      rw [←pow_add,Nat.sub_add_cancel h]]
    exact le_of_eq (by field_simp)
  · rw [ite_eq_right h,Nat.cast_zero]
    positivity

omit [CharP K 2] in
/-- L¹ error with the actual monic counting measure, uniform in the degree
n even when some sieve moduli have degree greater than n. -/
theorem rough_weight_L1 (z k n : ℕ) :
    (∑ F : MonicDegK K n, |(if Rough z F.1 then (1:ℝ) else 0)-roughWeight K z k F.1|) ≤
      (qK K:ℝ)^n * (primeMass K z)^k / k.factorial := by
  classical
  let w (p : K[X]) := ((qK K:ℝ)^p.natDegree)⁻¹
  let S := sievePrimes K z
  have hs := subset_moment S w (fun p => by dsimp [w]; positivity) k
  have hex : (∑ U ∈ S.powersetCard k, ∏ p ∈ U,w p) ≤ (primeMass K z)^k/k.factorial :=
    (le_div_iff₀ (by positivity)).mpr (by simpa only [S,w,primeMass,mul_comm (k.factorial:ℝ)] using hs)
  calc
    _ ≤ ∑ F : MonicDegK K n, divisibilityMoment K z k F.1 :=
      sum_le_sum fun F _ => rough_weight_error K z k F.2.1.ne_zero
    _ = ∑ U ∈ S.powersetCard k, ∑ F : MonicDegK K n,
          if (∏ p ∈ U,p) ∣ F.1 then (1:ℝ) else 0 := sum_comm
    _ ≤ ∑ U ∈ S.powersetCard k, (qK K:ℝ)^n * ∏ p ∈ U,w p := by
      apply sum_le_sum
      intro U hu
      have hm (p) (hp : p∈U) := (mem_smoothPrimesK_iff.mp ((mem_powersetCard.mp hu).1 hp)).1
      have HB := divisor_sum_le K n _ (monic_prod_of_monic U id hm)
      have hd := natDegree_prod_of_monic U id hm
      rw [hd] at HB
      simpa only [id_eq,w,Finset.prod_inv_distrib,Finset.prod_pow_eq_pow_sum] using HB
    _ = _ := (mul_sum ..).symm
    _ ≤ (qK K:ℝ)^n * ((primeMass K z)^k / k.factorial) :=
      mul_le_mul_of_nonneg_left hex (by positivity)
    _ = _ := by ring

/-- Each support occurs once: its modulus is the squarefree product of
the distinct monic prime factors. -/
noncomputable def supports (z k : ℕ) : Finset (Finset K[X]) :=
  (sievePrimes K z).powerset.filter (fun U => U.card<k)

omit [CharP K 2] in
theorem rough_weight_eq_moduli (z k : ℕ) (F : K[X]) :
    roughWeight K z k F = ∑ U ∈ supports K z k,
      if (∏ p ∈ U,p) ∣ F then (-1:ℝ)^U.card else 0 := by
  classical
  let val (U : Finset K[X]) := if (∏ p ∈ U,p) ∣ F then (-1:ℝ)^U.card else 0
  have hm : ∀ U ∈ supports K z k, U.card ∈ range k := fun _ hu => mem_range.mpr (mem_filter.mp hu).2
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to hm val)
  unfold roughWeight
  apply sum_congr rfl
  intro j hj
  have he : ((supports K z k).filter (fun U => U.card=j))=(sievePrimes K z).powersetCard j := by
    ext U
    simp only [supports,mem_filter,mem_powerset,mem_powersetCard]
    have := mem_range.mp hj
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,by omega⟩,h.2⟩
  rw [he,divisibilityMoment,mul_sum]
  apply sum_congr rfl
  intro U hu
  have hcard := (mem_powersetCard.mp hu).2
  dsimp [val]
  split_ifs <;> simp [hcard]

omit [CharP K 2] in
theorem modulus_spec {z k : ℕ} {U : Finset K[X]} (hu : U ∈ supports K z k) :
    (∏ p ∈ U,p).Monic ∧ (∏ p ∈ U,p).natDegree ≤ (k-1)*(z-1) ∧
      irredSuppK (∏ p ∈ U,p) = U := by
  have hs := mem_powerset.mp (mem_filter.mp hu).1
  have hp (p) (h : p∈U) := mem_smoothPrimesK_iff.mp (hs h)
  have hm (p) (h : p∈U) := (hp p h).1
  refine ⟨monic_prod_of_monic U id hm, ?_,
    irredSuppK_prod_monic_primes U (fun p h => ⟨hm p h,(hp p h).2.1.prime⟩)⟩
  rw [natDegree_prod_of_monic U (fun p => p) hm]
  apply (sum_le_sum fun p h => (hp p h).2.2).trans
  rw [sum_const,nsmul_eq_mul]
  change U.card * (z-1) ≤ _
  have lim : U.card<k := (mem_filter.mp hu).2
  exact Nat.mul_le_mul_right _ (by omega)

omit [CharP K 2] in
theorem modulus_injective {z k : ℕ} :
    Set.InjOn (fun U : Finset K[X] => ∏ p ∈ U,p) (supports K z k : Set (Finset K[X])) := by
  intro U hu V hv he
  exact (modulus_spec K hu).2.2.symm.trans ((congrArg irredSuppK he).trans (modulus_spec K hv).2.2)

theorem prime_mass_le_log {z : ℕ} (hz : 0 < z) : primeMass K z ≤ 1+Real.log z := by
  classical
  have hp (p) (h : p ∈ sievePrimes K z) := mem_smoothPrimesK_iff.mp h
  have hm : ∀ p ∈ sievePrimes K z, p.natDegree ∈ Icc 1 z :=
    fun p h => mem_Icc.mpr ⟨(hp p h).2.1.natDegree_pos,(hp p h).2.2.trans (Nat.sub_le ..)⟩
  unfold primeMass
  rw [←sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ i ∈ Icc 1 z, 1/(i:ℝ) := by
      apply sum_le_sum
      intro i hi
      have hl := (mem_Icc.mp hi).1
      let T := (sievePrimes K z).filter (fun p => p.natDegree=i)
      have sub : T ⊆ monicIrredFinsetK K i := by
        intro p h
        obtain ⟨h₁,h₂⟩ := mem_filter.mp h
        exact mem_monicIrredFinsetK.mpr ⟨(hp p h₁).1,h₂,(hp p h₁).2.1⟩
      have he : (∑ p ∈ T, ((qK K:ℝ)^p.natDegree)⁻¹) = T.card / (qK K:ℝ)^i := by
        rw [sum_congr rfl (fun p h => by rw [(mem_filter.mp h).2]),sum_const,nsmul_eq_mul,div_eq_mul_inv]
      rw [he]
      apply (div_le_div_iff₀ (pow_pos (qK_cast_pos (K:=K)) _) (by exact_mod_cast hl)).mpr
      rw [one_mul,mul_comm]
      exact_mod_cast (Nat.mul_le_mul_left i (card_le_card sub)).trans (Iq_upper_bound (K:=K) hl)
    _ ≤ _ := by simpa only [Nat.cast_one,div_one,one_div_one,add_comm] using
                 (Part32c.sum_inv_Icc_le_log (a:=1) (b:=z) (by decide) hz)

/-- A short quantitative majorant that avoids any asymptotic form of
Stirling's formula: insert 2M into one term of the exponential series. -/
theorem small_prime_error_exp {z : ℕ} (hz : 0<z) (k : ℕ) :
    (primeMass K z)^k/k.factorial ≤ Real.exp 2 * (z:ℝ)^2 / 2^k := by
  have hp : 0≤primeMass K z := by unfold primeMass; positivity
  have hb := Real.pow_div_factorial_le_exp (2*primeMass K z) (by positivity) k
  have hm := prime_mass_le_log K hz
  have he : Real.exp (2 * (1+Real.log z)) = Real.exp 2 * (z:ℝ)^2 := by
    rw [mul_add,mul_one,Real.exp_add,two_mul,Real.exp_add,Real.exp_log (by exact_mod_cast hz)]
    ring
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (2*primeMass K z)^k / k.factorial := by rw [mul_pow]; ring
    _ ≤ _ := hb.trans ((Real.exp_le_exp.mpr (by linarith : 2*primeMass K z ≤ 2*(1+Real.log z))).trans_eq he)

omit [CharP K 2] in
/-- Moving the marked prime inside the modulus retains its multiplicity
if that same prime belongs to the small subset. -/
theorem marked_weight_eq_moduli (z k : ℕ) {P : K[X]} (hp : P.Monic) (F : K[X]) :
    (if P ∣ F then roughWeight K z k (F /ₘ P) else 0) =
      ∑ U ∈ supports K z k, if P*(∏ p ∈ U,p) ∣ F then (-1:ℝ)^U.card else 0 := by
  classical
  by_cases h : P ∣ F
  · obtain ⟨a,rfl⟩ := h
    rw [ite_eq_left (dvd_mul_right _ _),mul_divByMonic_cancel_left _ hp,rough_weight_eq_moduli]
    simp only [mul_dvd_mul_iff_left hp.ne_zero]
  · rw [ite_eq_right h]
    symm
    apply sum_eq_zero
    intro U _
    exact ite_eq_right fun hd => h ((dvd_mul_right _ _).trans hd)

omit [CharP K 2] in
private theorem marked_moment (z k : ℕ) {P F : K[X]} (hp : P.Monic) :
    (if P ∣ F then divisibilityMoment K z k (F /ₘ P) else 0) =
      ∑ U ∈ (sievePrimes K z).powersetCard k, if P*(∏ p ∈ U,p) ∣ F then (1:ℝ) else 0 := by
  classical
  by_cases h : P ∣ F
  · obtain ⟨a,rfl⟩ := h
    rw [ite_eq_left (dvd_mul_right _ _),mul_divByMonic_cancel_left _ hp]
    simp only [divisibilityMoment,mul_dvd_mul_iff_left hp.ne_zero]
  · rw [ite_eq_right h]
    symm
    apply sum_eq_zero
    intro U _
    exact ite_eq_right fun hd => h ((dvd_mul_right _ _).trans hd)

omit [CharP K 2] in
theorem one_mark_L1 (z k n : ℕ) {P : K[X]} (hP : P.Monic) :
    (∑ F : MonicDegK K n, if P∣F.1 then
       |(if Rough z (F.1 /ₘ P) then (1:ℝ) else 0)-roughWeight K z k (F.1 /ₘ P)| else 0) ≤
       ((qK K:ℝ)^n *((qK K:ℝ)^P.natDegree)⁻¹) * ((primeMass K z)^k/k.factorial) := by
  classical
  let S := sievePrimes K z
  let w (p : K[X]) := ((qK K:ℝ)^p.natDegree)⁻¹
  have H := subset_moment S w (fun i => by dsimp [w]; positivity) k
  have hb : (∑ U ∈ S.powersetCard k, ∏ p ∈ U,w p) ≤ (primeMass K z)^k/k.factorial :=
    (le_div_iff₀ (by positivity)).mpr (by simpa only [S,w,primeMass,mul_comm (k.factorial:ℝ)] using H)
  calc
    _ ≤ ∑ F : MonicDegK K n, if P ∣ F.1 then divisibilityMoment K z k (F.1 /ₘ P) else 0 := by
      apply sum_le_sum
      intro F _
      by_cases hd : P ∣ F.1
      · have hn : F.1 /ₘ P ≠ 0 := by
          obtain ⟨Q,hQ⟩ := hd
          rw [hQ,mul_divByMonic_cancel_left _ hP]
          exact fun h0 => F.2.1.ne_zero (by rw [hQ,h0,mul_zero])
        simpa only [hd,ite_true] using rough_weight_error K z k hn
      · simp [hd]
    _ = ∑ U ∈ S.powersetCard k, ∑ F : MonicDegK K n,
      if P*(∏ p ∈ U,p) ∣ F.1 then (1:ℝ) else 0 := by simp_rw [marked_moment K z k hP]; rw [sum_comm]
    _ ≤ ∑ U ∈ S.powersetCard k, ((qK K:ℝ)^n*((qK K:ℝ)^P.natDegree)⁻¹) *
        ∏ p ∈ U,w p := by
      apply sum_le_sum
      intro U hu
      have hm (p) (h : p∈U) := (mem_smoothPrimesK_iff.mp ((mem_powersetCard.mp hu).1 h)).1
      have hD := monic_prod_of_monic U (fun p => p) hm
      have h := divisor_sum_le K n _ (hP.mul hD)
      rwa [natDegree_mul hP.ne_zero hD.ne_zero,natDegree_prod_of_monic _ (fun p => p) hm,
        pow_add,mul_inv,←Finset.prod_pow_eq_pow_sum,←Finset.prod_inv_distrib,←mul_assoc] at h
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

/-- Marked errors summed over an arbitrary positive band of prime degrees.
The input is the actual quotient by the marked prime on each monic F. -/
theorem marked_rough_L1 (z k n lo hi : ℕ) (hlo : 0<lo) :
    (∑ e ∈ Icc lo hi, ∑ P ∈ monicIrredFinsetK K e, ∑ F : MonicDegK K n,
      if P ∣ F.1 then |(if Rough z (F.1 /ₘ P) then (1:ℝ) else 0)-roughWeight K z k (F.1 /ₘ P)| else 0)
    ≤ ((Icc lo hi).card:ℝ)/(lo:ℝ) * ((qK K:ℝ)^n * ((primeMass K z)^k/k.factorial)) := by
  classical
  let main := (qK K:ℝ)^n * ((primeMass K z)^k/k.factorial)
  have mp : 0 ≤ primeMass K z := by unfold primeMass; positivity
  have hmain : 0≤main := by dsimp [main]; positivity
  calc
    _ ≤ ∑ _e ∈ Icc lo hi, (1/(lo:ℝ))*main := by
      apply sum_le_sum
      intro e he
      have he0 := (mem_Icc.mp he).1
      calc
        _ ≤ ∑ _P ∈ monicIrredFinsetK K e, ((qK K:ℝ)^e)⁻¹*main := by
          apply sum_le_sum
          intro P hp
          obtain ⟨hm,hd,_⟩ := mem_monicIrredFinsetK.mp hp
          have h := one_mark_L1 K z k n hm
          rw [hd] at h
          dsimp only [main]; linarith only [h]
        _ = ((Iq K e:ℝ)/(qK K:ℝ)^e)*main := by simp [Iq,nsmul_eq_mul,div_eq_mul_inv,mul_assoc]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hmain
          apply (div_le_div_iff₀ (pow_pos (qK_cast_pos (K:=K)) _) (by exact_mod_cast hlo)).mpr
          rw [one_mul,mul_comm]
          exact_mod_cast (Nat.mul_le_mul_right (Iq K e) he0).trans (Iq_upper_bound (K:=K) (by omega))
    _ = _ := by simp [main,nsmul_eq_mul,div_eq_mul_inv,mul_assoc]

end SuperPolyChar2.Part46i
