import SuperPolyChar2.Part47dPrimeRemainder

/-! # Real weighted finite Buchstab transition

The two private support-localization arguments are adapted from
in-repository Part47dPrimeRemainder; the exported bound retains the
actual majorant sums rather than replacing them with cardinalities.
-/
namespace SuperPolyChar2.Part54CWeightedTransition

open Finset Polynomial UniqueFactorizationMonoid Char2Chowla.Part27a1
open Char2Chowla.Part27b2A Part46a Part46d Part46f Part47d
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

private theorem monic_mem {F : K[X]} {n : ℕ} (h : F ∈ monics K n) :
    F.Monic ∧ F.natDegree=n := by
  obtain ⟨P,_,rfl⟩ := mem_image.mp h
  exact P.2

omit [Fintype K] in
private theorem band_all {F : K[X]} {z y : ℕ}
    (hc : (normalizedFactors F).card ≤ (band z y F).card) :
    band z y F = (normalizedFactors F).toFinset :=
  eq_of_subset_of_card_le (filter_subset _ _) ((Multiset.toFinset_card_le _).trans hc)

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


noncomputable def sieveSumReal (f : K[X] → ℝ) (h : K[X]) (n z y : ℕ) : ℝ :=
  ∑ F ∈ monics K n, (weight z y F : ℝ) * f (F+h)

noncomputable def tripleCoeff (z y : ℕ) (F : K[X]) : ℝ :=
  (if FullTriple z y F then 2 else 0) + (remainder z y F : ℝ)

theorem signed_reduction_real (f : K[X] → ℝ) (h : K[X]) {n z y : ℕ}
    (hz : z≤y) (hy : y<n) (h3 : n<3*(y+1)) :
    (∑ F ∈ monicIrredFinsetK K n, f (F+h)) =
      sieveSumReal f h n z y - (∑ F ∈ stripPolynomials K n y, f (F+h)) +
      ∑ F ∈ monics K n, tripleCoeff z y F * f (F+h) := by
  have irred : (monics K n).filter Irreducible = monicIrredFinsetK K n := rfl
  have strip : (monics K n).filter (Strip y) = stripPolynomials K n y := by
    ext F
    simp only [mem_filter, mem_stripPolynomials, ←and_assoc]
    exact and_congr_left' ⟨monic_mem, fun H => by
      obtain ⟨m,d⟩ := H
      exact mem_image.mpr ⟨⟨F,m,d⟩,mem_univ _,rfl⟩⟩
  rw [←irred, ←strip, sieveSumReal, sum_filter, sum_filter, ←sum_sub_distrib, ←sum_add_distrib]
  apply sum_congr rfl
  intro F hF
  have hd := (monic_mem hF).2
  have W := buchstab_pointwise hz (hd ▸ hy) (hd ▸ h3)
  have W' := congrArg (fun x : ℤ => (x : ℝ)) W
  unfold tripleCoeff
  split_ifs at W' ⊢ <;> push_cast at W' <;> rw [W'] <;> ring

theorem tripleCoeff_le {n z y g : ℕ} (hn : n=3*z+g) (h4 : n<4*z) (h2 : 2*y<n)
    {F : K[X]} (hf : F ∈ monics K n) :
    tripleCoeff z y F ≤ if F ∈ tripleSupport K z g then 2 else 0 := by
  by_cases hfull : FullTriple z y F
  · have hmem := full_mem hn (mem_filter.mpr ⟨hf,hfull⟩ : F ∈ fullTriprimes K n z y)
    simp [tripleCoeff, remainder, hfull, hmem]
  · by_cases hmem : F ∈ tripleSupport K z g
    · have r := remainder_le_one (z:=z) (y:=y) ((monic_mem hf).2 ▸ h4)
      simp only [tripleCoeff, ite_eq_right hfull, zero_add, ite_eq_left hmem]
      exact_mod_cast r.trans (by decide : (1:ℕ)≤2)
    · have r : remainder z y F = 0 := by
        by_contra hne
        exact hmem (remainder_mem hn h4 h2 hf (Nat.pos_of_ne_zero hne))
      simp [tripleCoeff, hfull, hmem, r]

/-- Real signed Buchstab transition with the pointwise majorant left in
the actual supports. The full-triple and remainder rows are disjoint,
so the factor is 2, not the sum of their separate maxima 2+1. -/
theorem weighted_transition_le (f H : K[X] → ℝ) (h : K[X])
    (dom : ∀ F, |f F|≤H F) {n z y g : ℕ}
    (hz : z≤y) (hn : n=3*z+g) (h4 : n<4*z) (h2 : 2*y<n) (h3 : n<3*(y+1)) :
    |(∑ F ∈ monicIrredFinsetK K n, f (F+h)) - sieveSumReal f h n z y| ≤
      (∑ F ∈ stripPolynomials K n y, H (F+h)) +
      2*(∑ F ∈ tripleSupport K z g, H (F+h)) := by
  have nonneg (F : K[X]) : 0≤H F := (abs_nonneg _).trans (dom F)
  have hs : |∑ F ∈ stripPolynomials K n y, f (F+h)| ≤
      ∑ F ∈ stripPolynomials K n y, H (F+h) :=
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun F _ => dom (F+h))
  have ht : |∑ F ∈ monics K n, tripleCoeff z y F * f (F+h)| ≤
      2*(∑ F ∈ tripleSupport K z g, H (F+h)) := by
    let U := tripleSupport K z g
    calc
      _ ≤ ∑ F ∈ monics K n, |tripleCoeff z y F * f (F+h)| := abs_sum_le_sum_abs ..
      _ ≤ ∑ F ∈ monics K n, (if F∈U then 2*H (F+h) else 0) := by
        apply sum_le_sum
        intro F hF
        have tc0 : 0 ≤ tripleCoeff z y F := by unfold tripleCoeff; split <;> positivity
        rw [abs_mul, abs_of_nonneg tc0]
        have b := (mul_le_mul_of_nonneg_left (dom (F+h)) tc0).trans
          (mul_le_mul_of_nonneg_right (tripleCoeff_le hn h4 h2 hF) (nonneg (F+h)))
        by_cases hU : F ∈ U <;> simpa only [U, hU, ite_true, ite_false, zero_mul] using b
      _ ≤ _ := by
        rw [←sum_filter, mul_sum]
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun F hF => (mem_filter.mp hF).2
        · intro F _ _
          exact mul_nonneg (by norm_num) (nonneg (F+h))
  rw [signed_reduction_real f h hz (by omega) h3]
  let S := ∑ F ∈ stripPolynomials K n y, f (F+h)
  let R := ∑ F ∈ monics K n, tripleCoeff z y F * f (F+h)
  change |sieveSumReal f h n z y - S + R - sieveSumReal f h n z y| ≤ _
  rw [show sieveSumReal f h n z y - S + R - sieveSumReal f h n z y = R-S by ring]
  exact (abs_sub R S).trans (by linarith only [hs,ht])

end SuperPolyChar2.Part54CWeightedTransition

#print axioms SuperPolyChar2.Part54CWeightedTransition.signed_reduction_real
#print axioms SuperPolyChar2.Part54CWeightedTransition.tripleCoeff_le
#print axioms SuperPolyChar2.Part54CWeightedTransition.weighted_transition_le
