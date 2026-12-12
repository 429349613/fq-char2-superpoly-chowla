import SuperPolyChar2.Part47jCharacterWeights

/-! # Complementary monic divisors in the high direct sum

The cutoff is strict on the direct sum, inclusive on the low sum and
strict at both ends of the middle layer. The high unrestricted sum is
not restricted to admissible divisors. This distinction is essential
when the polynomial has two marked factors.
-/

namespace SuperPolyChar2.Part57ComplementPairing

open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1
open Part36b1b Part46a
open scoped Classical

variable {K : Type*} [Field K] {F : K[X]} {z y R : ℕ}

/-- All irreducible factors have degree at most the outer top cutoff. -/
def Smooth (y : ℕ) (F : K[X]) : Prop :=
  ∀ p ∈ normalizedFactors F, p.natDegree ≤ y

/-- The squarefree condition is supplied by the Möbius factor. -/
def Admissible (z y : ℕ) (d : K[X]) : Prop :=
  Smooth y d ∧ (band z y d).card ≤ 1

private theorem smooth_dvd {d : K[X]} (hm : F.Monic) (hs : Smooth y F)
    (hd : d ∣ F) : Smooth y d := by
  intro p hp
  apply hs
  obtain ⟨u,hu⟩ := hd
  have hn := hm.ne_zero
  rw [hu, mul_ne_zero_iff] at hn
  rw [hu, normalizedFactors_mul hn.1 hn.2, Multiset.mem_add]
  exact Or.inl hp

private theorem band_bound (d : K[X]) (z y : ℕ) :
    (band z y d).card * z ≤ d.natDegree := by
  let s := normalizedFactors d
  let f := fun p : K[X] => z ≤ p.natDegree ∧ p.natDegree ≤ y
  let t := s.filter f
  have ht : t.toFinset = band z y d := by
    ext p
    simp [t,s,f,band]
  have lower : ∀ j ∈ t.map natDegree, z ≤ j := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hj
    exact (Multiset.mem_filter.mp hp).2.1
  have h1 : t.card * z ≤ (t.map natDegree).sum := by
    simpa only [Multiset.card_map, nsmul_eq_mul, Nat.cast_id] using
      Multiset.card_nsmul_le_sum lower
  have h2 : (t.map natDegree).sum ≤ (s.map natDegree).sum := by
    have h : t + s.filter (fun p => ¬f p) = s := Multiset.filter_add_not _ _
    conv_rhs => rw [←h, Multiset.map_add, Multiset.sum_add]
    exact Nat.le_add_right _ _
  rw [←ht, ←sum_natDegree_normalizedFactors d]
  exact (Nat.mul_le_mul_right z (Multiset.toFinset_card_le t)).trans (h1.trans h2)

variable [Fintype K]

/-- Complete admissible divisor sum. -/
noncomputable def total (z y : ℕ) (F : K[X]) : ℤ :=
  ∑ d ∈ monicDivisorsK F, if Admissible z y d then muK d else 0

/-- Actual high direct sum, not a primitive-character sum. -/
noncomputable def direct (z y R : ℕ) (F : K[X]) : ℤ :=
  ∑ d ∈ monicDivisorsK F, if R < d.natDegree ∧ Admissible z y d then muK d else 0

noncomputable def low (R : ℕ) (F : K[X]) : ℤ :=
  ∑ d ∈ monicDivisorsK F, if d.natDegree ≤ R then muK d else 0

noncomputable def middle (R : ℕ) (F : K[X]) : ℤ :=
  ∑ d ∈ monicDivisorsK F, if R < d.natDegree ∧ d.natDegree < F.natDegree - R then muK d else 0

noncomputable def high (R : ℕ) (F : K[X]) : ℤ :=
  ∑ d ∈ monicDivisorsK F, if F.natDegree - R ≤ d.natDegree then muK d else 0

theorem direct_add_low (hm : F.Monic) (hs : Smooth y F) (hz : R < 2*z) :
    direct z y R F + low R F = total z y F := by
  unfold direct low total
  rw [←sum_add_distrib]
  refine sum_congr rfl ?_
  intro d hd
  by_cases h : d.natDegree ≤ R
  · have ha : Admissible z y d := by
      refine ⟨smooth_dvd hm hs ((mem_monicDivisorsK hm.ne_zero).mp hd).2, ?_⟩
      by_contra! hh
      have h2 := (Nat.mul_le_mul_right z (show 2 ≤ (band z y d).card from hh)).trans
        (band_bound d z y)
      omega
    simp [ha,h,Nat.not_lt_of_le h]
  · simp [h, Nat.lt_of_not_ge h]

theorem layer_sum (hm : F.Monic) (hR : 2*R < F.natDegree) :
    low R F + middle R F + high R F = 0 := by
  have hn : F ≠ 1 := by
    intro h
    simp [h] at hR
  unfold low middle high
  rw [←sum_add_distrib, ←sum_add_distrib]
  calc
    _ = ∑ d ∈ monicDivisorsK F, muK d := by
      refine sum_congr rfl ?_
      intro d _
      split_ifs <;> omega
    _ = 0 := by rw [Part47j.monic_divisor_mobius hm, ite_eq_right hn]

private theorem complement_spec (hm : F.Monic) {d : K[X]} (hd : d ∈ monicDivisorsK F) :
    F / d ∈ monicDivisorsK F ∧ F / (F / d) = d ∧
      d.natDegree + (F / d).natDegree = F.natDegree := by
  obtain ⟨dm,u,hu⟩ := (mem_monicDivisorsK hm.ne_zero).mp hd
  have um := dm.of_mul_monic_left (hu ▸ hm)
  rw [hu,mul_div_cancel_left₀ _ dm.ne_zero]
  exact ⟨(mem_monicDivisorsK (dm.mul um).ne_zero).mpr ⟨um,dvd_mul_left _ _⟩,
    by rw [mul_comm, mul_div_cancel_left₀ _ um.ne_zero], (dm.natDegree_mul um).symm⟩

/-- Reflection is on all monic divisors, including inadmissible high divisors. -/
theorem high_eq_sign_low (hm : F.Monic) (hf : Squarefree F) (R : ℕ) :
    high R F = (-1 : ℤ)^(normalizedFactors F).card * low R F := by
  unfold high low
  rw [mul_sum]
  have hmem (d) (hd : d ∈ monicDivisorsK F) := (complement_spec hm hd).1
  have hinv (d) (hd : d ∈ monicDivisorsK F) := (complement_spec hm hd).2.1
  refine sum_nbij' (fun d => F/d) (fun d => F/d) hmem hmem hinv hinv ?_
  intro d hd
  have hdeg := (complement_spec hm hd).2.2
  have hiff : F.natDegree - R ≤ d.natDegree ↔ (F/d).natDegree ≤ R := by omega
  simp only [hiff]
  split_ifs
  · obtain ⟨dm,u,hu⟩ := (mem_monicDivisorsK hm.ne_zero).mp hd
    have um := dm.of_mul_monic_left (hu ▸ hm)
    have sd := Squarefree.squarefree_of_dvd (show d ∣ F from ⟨u,hu⟩) hf
    have su := Squarefree.squarefree_of_dvd (show u ∣ F by rw [hu]; exact dvd_mul_left _ _) hf
    rw [hu, mul_div_cancel_left₀ _ dm.ne_zero, normalizedFactors_mul dm.ne_zero um.ne_zero,
      Multiset.card_add, pow_add, muK, ite_eq_left sd, muK, ite_eq_left su, mul_assoc, ←mul_pow]
    simp
  · simp

/-- The doubled formula avoids any rounding convention for integer halves. -/
theorem direct_identity (hm : F.Monic) (hs : Smooth y F) (hz : R < 2*z)
    (hR : 2*R < F.natDegree) :
    2 * direct z y R F = 2 * total z y F + middle R F + (high R F - low R F) := by
  have h1 := direct_add_low hm hs hz
  have h2 := layer_sum hm hR
  omega

theorem odd_identity (hm : F.Monic) (hf : Squarefree F) (hs : Smooth y F)
    (hz : R < 2*z) (hR : 2*R < F.natDegree) (ho : Odd (normalizedFactors F).card) :
    middle R F = 0 ∧
    2 * direct z y R F = 2 * total z y F + (high R F - low R F) := by
  have h := high_eq_sign_low hm hf R
  rw [ho.neg_one_pow, neg_one_mul] at h
  have h1 := direct_identity hm hs hz hR
  have h2 := layer_sum hm hR
  omega

/-- Toggling one unmarked prime kills the full admissible sum. -/
theorem total_zero_of_small (hm : F.Monic) (hf : Squarefree F) (hs : Smooth y F)
    {p : K[X]} (hp : p ∈ normalizedFactors F) (ht : p.natDegree < z) :
    total z y F = 0 := by
  obtain ⟨hi,pm,pF⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hp
  let w (d : K[X]) := if Admissible z y d then muK d else 0
  let S := monicDivisorsK F
  let P := fun d : K[X] => p ∣ d
  have forward (d) (hd : d ∈ S.filter (fun d => ¬P d)) :
      p*d ∈ S.filter P := by
    obtain ⟨hd,hp0⟩ := mem_filter.mp hd
    obtain ⟨dm,u,hu⟩ := (mem_monicDivisorsK hm.ne_zero).mp hd
    have pu := (hi.prime.dvd_mul.mp (hu ▸ pF : p ∣ d*u)).resolve_left hp0
    refine mem_filter.mpr ⟨(mem_monicDivisorsK hm.ne_zero).mpr ⟨pm.mul dm,?_⟩,dvd_mul_right _ _⟩
    rw [hu,mul_comm p d]
    exact mul_dvd_mul_left _ pu
  have reverse (d) (hd : d ∈ S.filter P) : d / p ∈ S.filter (fun d => ¬P d) := by
    obtain ⟨hd,⟨u,hu⟩⟩ := mem_filter.mp hd
    obtain ⟨dm,dF⟩ := (mem_monicDivisorsK hm.ne_zero).mp hd
    rw [hu] at dm dF
    rw [hu,mul_div_cancel_left₀ _ pm.ne_zero]
    refine mem_filter.mpr ⟨(mem_monicDivisorsK hm.ne_zero).mpr
      ⟨pm.of_mul_monic_left dm, (dvd_mul_left _ _).trans dF⟩,?_⟩
    intro pu
    exact hi.not_isUnit (hf p ((mul_dvd_mul_left p pu).trans dF))
  have cancel : (∑ d ∈ S.filter (fun d => ¬P d), w d) = -∑ d ∈ S.filter P, w d := by
    rw [←sum_neg_distrib]
    refine sum_nbij' (fun d => p*d) (fun d => d/p) forward reverse
      (fun d _ => mul_div_cancel_left₀ d pm.ne_zero) ?_ ?_
    · intro d hd
      obtain ⟨u,hu⟩ := (mem_filter.mp hd).2
      rw [hu,mul_div_cancel_left₀ _ pm.ne_zero]
    intro d hd
    obtain ⟨dm,dF⟩ := (mem_monicDivisorsK hm.ne_zero).mp (mem_filter.mp hd).1
    have pdF := ((mem_monicDivisorsK hm.ne_zero).mp (mem_filter.mp (forward d hd)).1).2
    have sb := smooth_dvd hm hs pdF
    have sa := smooth_dvd hm hs dF
    have eb : band z y (p*d) = band z y d := by
      ext a
      simp only [band, mem_filter, Multiset.mem_toFinset, normalizedFactors_mul pm.ne_zero dm.ne_zero,
        normalizedFactors_irreducible hi, pm.normalize_eq_self, Multiset.mem_add, Multiset.mem_singleton]
      by_cases ha : a=p
      · subst a
        simp [Nat.not_le_of_lt ht]
      · simp [ha]
    have ea : Admissible z y (p*d) ↔ Admissible z y d := by simp [Admissible,sa,sb,eb]
    have em : muK (p*d) = -muK d := by
      rw [muK,ite_eq_left (Squarefree.squarefree_of_dvd pdF hf),muK,
        ite_eq_left (Squarefree.squarefree_of_dvd dF hf),normalizedFactors_mul pm.ne_zero dm.ne_zero,
        normalizedFactors_irreducible hi,Multiset.card_add,Multiset.card_singleton,pow_add]
      ring
    simp only [w,ea,em]
    split_ifs <;> simp
  have split := sum_filter_add_sum_filter_not S P w
  rw [cancel,add_neg_cancel] at split
  exact split.symm

omit [Fintype K] in
private theorem small_of_even (hs : Smooth y F) (hy : 2*y < F.natDegree)
    (hn : F.natDegree < 4*z) (he : Even (normalizedFactors F).card) :
    ∃ p ∈ normalizedFactors F, p.natDegree < z := by
  have upper : ∀ j ∈ (normalizedFactors F).map natDegree, j ≤ y := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hj
    exact hs p hp
  have hU : F.natDegree ≤ (normalizedFactors F).card * y := by
    simpa only [Multiset.card_map,nsmul_eq_mul,Nat.cast_id,sum_natDegree_normalizedFactors]
      using Multiset.sum_le_card_nsmul _ y upper
  have hc : 4 ≤ (normalizedFactors F).card := by
    rw [Nat.even_iff] at he
    by_contra! hx
    have h := hU.trans (Nat.mul_le_mul_right y (show (normalizedFactors F).card ≤ 2 by omega))
    omega
  by_contra! bad
  have lower : ∀ j ∈ (normalizedFactors F).map natDegree, z ≤ j := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hj
    exact bad p hp
  have hL : (normalizedFactors F).card * z ≤ F.natDegree := by
    simpa only [Multiset.card_map,nsmul_eq_mul,Nat.cast_id,sum_natDegree_normalizedFactors]
      using Multiset.card_nsmul_le_sum lower
  exact (Nat.not_le_of_lt hn) ((Nat.mul_le_mul_right z hc).trans hL)

/-- On the even squarefree smooth sector the high direct sum is exactly
half the signed mass of the middle layer. -/
theorem even_identity (hm : F.Monic) (hf : Squarefree F) (hs : Smooth y F)
    (hy : 2*y < F.natDegree) (hn : F.natDegree < 4*z)
    (hR : 2*R < F.natDegree) (he : Even (normalizedFactors F).card) :
    2 * direct z y R F = middle R F := by
  obtain ⟨p,hp,ht⟩ := small_of_even hs hy hn he
  have ht0 := total_zero_of_small hm hf hs hp ht
  have h := high_eq_sign_low hm hf R
  rw [he.neg_one_pow, one_mul] at h
  have h1 := direct_identity hm hs (show R < 2*z by omega) hR
  omega

private theorem small_side (hm : F.Monic) {d : K[X]} (hd : d ∈ monicDivisorsK F)
    (hd1 : y < d.natDegree) (hd2 : y < (F/d).natDegree) :
    ∃ v : K[X], v.Monic ∧ v ∣ F ∧ v.natDegree ∈ Ioc y (F.natDegree/2) := by
  have hc := complement_spec hm hd
  by_cases h : d.natDegree ≤ F.natDegree/2
  · obtain ⟨dm,df⟩ := (mem_monicDivisorsK hm.ne_zero).mp hd
    exact ⟨d,dm,df,mem_Ioc.mpr ⟨hd1,h⟩⟩
  · obtain ⟨um,uf⟩ := (mem_monicDivisorsK hm.ne_zero).mp hc.1
    have := hc.2.2
    exact ⟨F/d,um,uf,mem_Ioc.mpr ⟨hd2,by omega⟩⟩

/-- No smoothness hypothesis: if the even direct sum is nonzero, a monic
divisor occurs in the one-sided shell, including the exact midpoint. -/
theorem even_shell (hm : F.Monic) (hf : Squarefree F)
    (hy : y ≤ R) (hn : F.natDegree < 4*z) (hR : 2*R < F.natDegree)
    (he : Even (normalizedFactors F).card) (hb : direct z y R F ≠ 0) :
    ∃ v : K[X], v.Monic ∧ v ∣ F ∧ v.natDegree ∈ Ioc y (F.natDegree/2) := by
  by_cases hs : Smooth y F
  · have h := even_identity hm hf hs (by omega) hn hR he
    have h0 : middle R F ≠ 0 := by omega
    obtain ⟨d,hd,hw⟩ := exists_ne_zero_of_sum_ne_zero h0
    split_ifs at hw with hdg
    · have := (complement_spec hm hd).2.2
      exact small_side hm hd (by omega) (by omega)
    · contradiction
  · unfold Smooth at hs
    push Not at hs
    obtain ⟨p,hp,hpy⟩ := hs
    obtain ⟨pi,pm,pF⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hp
    obtain ⟨d,hd,hw⟩ := exists_ne_zero_of_sum_ne_zero hb
    split_ifs at hw with hdg
    · obtain ⟨dm,u,hu⟩ := (mem_monicDivisorsK hm.ne_zero).mp hd
      have um := dm.of_mul_monic_left (hu ▸ hm)
      have np : ¬p ∣ d := fun h => (Nat.not_le_of_lt hpy) (hdg.2.1 p
        ((Polynomial.mem_normalizedFactors_iff dm.ne_zero).mpr ⟨pi,pm,h⟩))
      have pu := (pi.prime.dvd_mul.mp (hu ▸ pF : p ∣ d*u)).resolve_left np
      refine small_side hm hd (hy.trans_lt hdg.1) ?_
      rw [hu,mul_div_cancel_left₀ _ dm.ne_zero]
      exact hpy.trans_le (natDegree_le_of_dvd pu um.ne_zero)
    · contradiction

end SuperPolyChar2.Part57ComplementPairing
