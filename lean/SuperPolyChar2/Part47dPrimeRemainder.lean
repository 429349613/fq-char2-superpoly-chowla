import SuperPolyChar2.Part46fSignedReduction
import SuperPolyChar2.Part46bTriprimeCount

/-! # Finite error between the signed sieve and the prime sum

Rough products of exactly three irreducibles are covered by an ordered
triple count, including repeated factors. If twice the upper cutoff is
less than the degree, a semiprime cannot have two distinct eligible
factors. Its only contribution to the error is the explicit strip.
-/
namespace SuperPolyChar2.Part47d

open Finset Polynomial UniqueFactorizationMonoid Char2Chowla.Part27a1
open Char2Chowla.Part27b2A Part46a Part46b Part46d Part46f
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

private noncomputable def tripleLayer (K : Type*) [Field K] [Fintype K] (a b c : ℕ) :
    Finset K[X] :=
  (((monicIrredFinsetK K a ×ˢ monicIrredFinsetK K b) ×ˢ monicIrredFinsetK K c).image
    fun p => p.1.1*p.1.2*p.2)

/-- Every product of three monic irreducibles of degree at least `z` and
total degree `3*z+g`, counted only once as a polynomial. -/
noncomputable def tripleSupport (K : Type*) [Field K] [Fintype K] (z g : ℕ) : Finset K[X] :=
  (range (g+1)).biUnion fun i => (range (g-i+1)).biUnion fun j =>
    tripleLayer K (z+i) (z+j) (z+(g-i-j))

theorem triple_support_card [CharP K 2] (z g : ℕ) :
    (tripleSupport K z g).card ≤ orderedTriprimes K z g := by
  unfold tripleSupport orderedTriprimes
  apply card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
  apply card_biUnion_le.trans (sum_le_sum fun j _ => ?_)
  unfold tripleLayer
  exact card_image_le.trans_eq (by rw [card_product,card_product];rfl)

private theorem monic_mem {F : K[X]} {n : ℕ} (h : F ∈ monics K n) :
    F.Monic ∧ F.natDegree=n := by
  obtain ⟨P,_,rfl⟩ := mem_image.mp h
  exact P.2

omit [Fintype K] in
private theorem band_all {F : K[X]} {z y : ℕ}
    (hc : (normalizedFactors F).card ≤ (band z y F).card) :
    band z y F = (normalizedFactors F).toFinset :=
  eq_of_subset_of_card_le (filter_subset _ _) ((Multiset.toFinset_card_le _).trans hc)

theorem rough_three_mem {F : K[X]} {z g : ℕ} (hm : F.Monic)
    (dn : F.natDegree=3*z+g) (hr : Rough z F) (hc : (normalizedFactors F).card=3) :
    F ∈ tripleSupport K z g := by
  obtain ⟨P,Q,R,hh⟩ := Multiset.card_eq_three.mp hc
  have hp : P ∈ normalizedFactors F := by simp [hh]
  have hq : Q ∈ normalizedFactors F := by simp [hh]
  have hv : R ∈ normalizedFactors F := by simp [hh]
  obtain ⟨ip,mp,_⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hp
  obtain ⟨iq,mq,_⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hq
  obtain ⟨ir,mr,_⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hv
  have prodEq : P*Q*R=F := by
    simpa [hm.leadingCoeff,hh,mul_assoc] using leadingCoeff_mul_prod_normalizedFactors F
  have sumDeg : P.natDegree+Q.natDegree+R.natDegree=3*z+g := by
    rw [←mp.natDegree_mul mq,←(mp.mul mq).natDegree_mul mr,prodEq,dn]
  have pz := hr P hp
  have qz := hr Q hq
  have rz := hr R hv
  refine mem_biUnion.mpr ⟨P.natDegree-z,mem_range.mpr (by omega),
    mem_biUnion.mpr ⟨Q.natDegree-z,mem_range.mpr (by omega),?_⟩⟩
  exact mem_image.mpr ⟨((P,Q),R),mem_product.mpr
    ⟨mem_product.mpr ⟨mem_monicIrredFinsetK_iff.mpr ⟨mp,ip,by dsimp only;omega⟩,
      mem_monicIrredFinsetK_iff.mpr ⟨mq,iq,by dsimp only;omega⟩⟩,
      mem_monicIrredFinsetK_iff.mpr ⟨mr,ir,by dsimp only;omega⟩⟩,prodEq⟩

private theorem full_mem {F : K[X]} {n z y g : ℕ} (hn : n=3*z+g)
    (hf : F∈fullTriprimes K n z y) : F ∈ tripleSupport K z g := by
  obtain ⟨hm,ht⟩ := mem_filter.mp hf
  obtain ⟨mon,dn⟩ := monic_mem hm
  obtain ⟨hc,hd⟩ := ht
  have all := band_all (hc.trans hd.symm).le
  apply rough_three_mem mon (dn.trans hn) _ hc
  intro P hp
  have hP : P ∈ band z y F := all ▸ Multiset.mem_toFinset.mpr hp
  exact (mem_filter.mp hP).2.1

private theorem remainder_mem {F : K[X]} {n z y g : ℕ} (hn : n=3*z+g)
    (hsmall : n<4*z) (h2 : 2*y<n) (hf : F∈monics K n) (hpos : 0<remainder z y F) :
    F ∈ tripleSupport K z g := by
  obtain ⟨hm,dn⟩ := monic_mem hf
  unfold remainder at hpos
  split at hpos
  next hr =>
    have lower : (normalizedFactors F).card*z ≤ n := by
      have hmem : ∀ x ∈ (normalizedFactors F).map natDegree, z≤x := by
        intro x hx;obtain ⟨P,hP,rfl⟩ := Multiset.mem_map.mp hx;exact hr.1 P hP
      simpa only [Multiset.card_map,nsmul_eq_mul,Nat.cast_id,sum_natDegree_normalizedFactors,dn]
        using Multiset.card_nsmul_le_sum hmem
    have hc : (normalizedFactors F).card ≤ 3 := by
      by_contra! hh
      have := Nat.mul_le_mul_right z hh
      omega
    have subset : (band z y F).card ≤ (normalizedFactors F).card :=
      (card_filter_le _ _).trans (Multiset.toFinset_card_le _)
    have ne : (normalizedFactors F).card ≠ 2 := by
      intro htwo
      have all := band_all (F:=F) (z:=z) (y:=y) (by omega)
      obtain ⟨P,Q,hh⟩ := Multiset.card_eq_two.mp htwo
      have p : P ∈ band z y F := by rw [all,hh];simp
      have q : Q ∈ band z y F := by rw [all,hh];simp
      have pl := (mem_filter.mp p).2.2
      have ql := (mem_filter.mp q).2.2
      have sumDeg := sum_natDegree_normalizedFactors F
      simp [hh,dn] at sumDeg
      omega
    exact rough_three_mem hm (dn.trans hn) hr.1 (by omega)
  next => omega

/-- All terms not already accounted for by the finite strip are
bounded by the ordered triple count. Repeated irreducibles are allowed. -/
theorem prime_sieve_error [CharP K 2] (f : K[X]→ℤ) (hf : ∀ F, |f F|≤1) (h : K[X])
    {n z y g : ℕ} (hzy : z≤y) (hn : n=3*z+g) (h4 : n<4*z)
    (h2 : 2*y<n) (h3 : n<3*(y+1)) :
    |(∑ P ∈ monicIrredFinsetK K n, f (P+h)) - sieveSum f h n z y| ≤
      ((stripPolynomials K n y).card : ℤ) + 3*(orderedTriprimes K z g : ℤ) := by
  classical
  let U := tripleSupport K z g
  have subset : fullTriprimes K n z y ⊆ U := fun _ hF => full_mem hn hF
  have hc : (fullTriprimes K n z y).card ≤ orderedTriprimes K z g :=
    (card_le_card subset).trans (triple_support_card z g)
  have bounds (F) (hm : F∈monics K n) :
      (remainder z y F:ℤ) ≤ if F∈U then 1 else 0 := by
    split_ifs with mem
    · exact_mod_cast remainder_le_one (z:=z) (y:=y) ((monic_mem hm).2 ▸ h4)
    · have zero : remainder z y F=0 := by
        by_contra! nonzero
        exact mem (remainder_mem hn h4 h2 hm (Nat.pos_of_ne_zero nonzero))
      simp [zero]
  have hr : ∑ F ∈ monics K n, (remainder z y F:ℤ) ≤ orderedTriprimes K z g := by
    calc _ ≤ ∑ F ∈ monics K n, (if F∈U then (1:ℤ) else 0) := sum_le_sum bounds
         _ = (((monics K n).filter (·∈U)).card : ℤ) := by rw [sum_boole]
         _ ≤ _ := by
           exact_mod_cast (card_le_card (show (monics K n).filter (·∈U) ⊆ U from
             fun F hF => (mem_filter.mp hF).2)).trans (triple_support_card z g)
  let S := ∑ F ∈ fullTriprimes K n z y, f (F+h)
  have hS : |S| ≤ (orderedTriprimes K z g : ℤ) := by
    calc _ ≤ ∑ F ∈ fullTriprimes K n z y, |f (F+h)| := abs_sum_le_sum_abs ..
         _ ≤ ∑ _F ∈ fullTriprimes K n z y, (1:ℤ) := sum_le_sum fun F _ => hf _
         _ ≤ _ := by simpa using (Int.ofNat_le.mpr hc)
  let P := ∑ P ∈ monicIrredFinsetK K n, f (P+h)
  let A := sieveSum f h n z y
  have he := signed_reduction_error f hf h hzy (by omega) h3
  change |P-(A+2*S)| ≤ _ at he
  change |P-A|≤_
  calc |P-A| = |(P-(A+2*S))+2*S| := by congr 1;ring
       _ ≤ |P-(A+2*S)|+|2*S| := abs_add_le ..
       _ ≤ _ := by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℤ)≤2)]; linarith only [he,hr,hS]

/-- Explicit normalized endpoint for every bounded arithmetic function.
The integer strip width and the extra rounding unit in the triple term
are retained for use with degree-dependent cutoffs. -/
theorem prime_remainder_bound [CharP K 2] (f : K[X]→ℤ) (hf : ∀ F, |f F|≤1) (h : K[X])
    {n z y g : ℕ} (hz : 1≤z) (hzy : z≤y) (hdeg : n=3*z+g) (h4 : n<4*z)
    (h2 : 2*y<n) (h3 : n<3*(y+1)) :
    |((∑ P ∈ monicIrredFinsetK K n, f (P+h) : ℤ) : ℝ)|/(Iq K n:ℝ) ≤
      |(sieveSum f h n z y : ℝ)|/(Iq K n:ℝ) +
      18*((n/2-y:ℕ):ℝ)/(n:ℝ) + 384*(((g+1:ℕ):ℝ)/(n:ℝ))^2 := by
  have hn : 0<n := by omega
  have hI : 0<Iq K n := by
    have u := Iq_lower_bound (K:=K) hn
    by_contra! hz
    rw [show Iq K n=0 by omega,mul_zero,mul_zero] at u
    exact (not_le_of_gt (pow_pos (Fintype.card_pos (α:=K)) n)) u
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have ip : 0<(Iq K n:ℝ) := by exact_mod_cast hI
  have strip := strip_prime_ratio K hn y
  have st : 2 * n * ((n/2-y:ℕ):ℝ) / ((y+1:ℕ):ℝ)^2 ≤ 18*((n/2-y:ℕ):ℝ)/n := by
    apply (div_le_div_iff₀ (by positivity) np).mpr
    have n2 := Nat.pow_le_pow_left h3.le 2
    have n2r : (n:ℝ)^2 ≤ (3*((y+1:ℕ):ℝ))^2 := by exact_mod_cast n2
    nlinarith only [mul_le_mul_of_nonneg_right n2r (Nat.cast_nonneg (n/2-y): (0:ℝ)≤_)]
  have tr : (orderedTriprimes K z g:ℝ)/(Iq K n:ℝ) ≤ 128*(((g+1:ℕ):ℝ)/(n:ℝ))^2 := by
    have t := ordered_triprime_quadratic K hz hdeg h4.le
    rw [div_pow,←mul_div_assoc, div_le_div_iff₀ ip (sq_pos_of_pos np)]
    nlinarith only [show (n:ℝ)^2*(orderedTriprimes K z g:ℝ) ≤
      128*((g+1:ℕ):ℝ)^2*(Iq K n:ℝ) by exact_mod_cast t]
  let P := ∑ P ∈ monicIrredFinsetK K n, f (P+h)
  let A := sieveSum f h n z y
  have he : |P-A|≤((stripPolynomials K n y).card:ℤ)+3*(orderedTriprimes K z g:ℤ) :=
    prime_sieve_error f hf h hzy hdeg h4 h2 h3
  have hp : |P| ≤ |A|+((stripPolynomials K n y).card:ℤ)+3*(orderedTriprimes K z g:ℤ) := by
    have add := abs_add_le (P-A) A
    rw [sub_add_cancel] at add
    linarith only [add,he]
  have raw : |(P:ℝ)| ≤ |(A:ℝ)|+((stripPolynomials K n y).card:ℝ)+3*(orderedTriprimes K z g:ℝ) :=
    by exact_mod_cast hp
  have div := div_le_div_of_nonneg_right raw ip.le
  rw [add_div,add_div,mul_div_assoc] at div
  change |(P:ℝ)| / _ ≤ |(A:ℝ)| / _ + _ + _
  linarith only [div,strip.trans st,tr]

end SuperPolyChar2.Part47d
