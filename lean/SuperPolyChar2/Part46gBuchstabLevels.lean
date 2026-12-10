import SuperPolyChar2.Part46cTieBound
import SuperPolyChar2.Part46fSignedReduction

/-! # Strict least-factor removal in each of the two Buchstab weights -/

namespace SuperPolyChar2.Part46g

open Polynomial UniqueFactorizationMonoid Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part46a SuperPolyChar2.Part46c SuperPolyChar2.Part46f
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]

noncomputable def roughIndicator (z : ℕ) (F : K[X]) : ℤ := if Rough z F then 1 else 0

/-- Exactly the degree-d prime divisors whose removal leaves no factor of
degree at most d. A square of the least factor is treated as a tie. -/
noncomputable def strictPrimes (d : ℕ) (F : K[X]) : Finset K[X] :=
  (monicIrredFinsetK K d).filter (fun P => P ∣ F ∧ Rough (d+1) (F/P))

omit [Fintype K] in
private theorem monic_quotient {F P : K[X]} (hm : F.Monic) (hp : P.Monic) (hd : P ∣ F) :
    (F/P).Monic ∧ P*(F/P)=F := by
  obtain ⟨G,rfl⟩ := hd
  rw [mul_div_cancel_left₀ G hp.ne_zero]
  exact ⟨hp.of_mul_monic_left hm,rfl⟩

private theorem irreducible_factor_of_gap {F : K[X]} {d : ℕ} (hm : F.Monic)
    (hr : Rough d F) (hnr : ¬ Rough (d+1) F) :
    ∃ P ∈ monicIrredFinsetK K d, P ∣ F := by
  unfold Rough at hnr
  push Not at hnr
  obtain ⟨P,hP,hlt⟩ := hnr
  obtain ⟨hi,hmon,hd⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hP
  exact ⟨P,mem_monicIrredFinsetK_iff.mpr ⟨hmon,hi,by have := hr P hP; omega⟩,hd⟩

omit [Fintype K] in
private theorem rough_mul_iff {P G : K[X]} (hp : P ≠ 0) (hg : G ≠ 0) (d : ℕ) :
    Rough d (P*G) ↔ Rough d P ∧ Rough d G := by
  simp only [Rough, normalizedFactors_mul hp hg, Multiset.mem_add]
  aesop

private theorem degree_prime_rough {d : ℕ} {P : K[X]} (hP : P ∈ monicIrredFinsetK K d) :
    Rough d P := by
  obtain ⟨hm,hi,hd⟩ := mem_monicIrredFinsetK_iff.mp hP
  simp [Rough,normalizedFactors_irreducible hi,hm.normalize_eq_self,hd]

private theorem excludes {F P : K[X]} {d : ℕ} (hm : F.Monic) (hr : Rough (d+1) F)
    (hp : P ∈ monicIrredFinsetK K d) : ¬ P ∣ F := by
  intro hd
  obtain ⟨hmon,hi,hdeg⟩ := mem_monicIrredFinsetK_iff.mp hp
  have h := hr P ((Polynomial.mem_normalizedFactors_iff hm.ne_zero).mpr ⟨hi,hmon,hd⟩)
  omega

private theorem strict_unique {F P : K[X]} {d : ℕ} (hm : F.Monic)
    (hp : P ∈ strictPrimes d F) :
    (∀ Q ∈ monicIrredFinsetK K d, Q ∣ F → Q=P) ∧ Rough d F ∧ ¬ Rough (d+1) F := by
  obtain ⟨hP,hd,hr⟩ := mem_filter.mp hp
  obtain ⟨hmon,hi,_⟩ := mem_monicIrredFinsetK_iff.mp hP
  obtain ⟨hG,hEq⟩ := monic_quotient hm hmon hd
  refine ⟨?_,?_,fun hn => excludes hm hn hP hd⟩
  · intro Q hQ hQd
    obtain ⟨hQm,hQi,_⟩ := mem_monicIrredFinsetK_iff.mp hQ
    rw [←hEq] at hQd
    rcases hQi.prime.dvd_mul.mp hQd with hQP | hQG
    · exact monic_prime_dvd_prime_eq hQm hmon hQi.prime hi.prime hQP
    · exact (excludes hG hr hQ hQG).elim
  · rw [← hEq]
    exact (rough_mul_iff hmon.ne_zero hG.ne_zero d).mpr
      ⟨degree_prime_rough hP, fun Q hQ => Nat.le_trans (Nat.le_succ _) (hr Q hQ)⟩

/-- The one-degree loss is either one unique least prime or a least-degree
tie. This equality also holds at degree zero and for the polynomial one. -/
theorem rough_step {F : K[X]} (hm : F.Monic) (d : ℕ) :
    roughIndicator d F - roughIndicator (d+1) F =
      ((strictPrimes d F).card : ℤ) + (if F ∈ leastPairLayer K F.natDegree d then 1 else 0) := by
  classical
  by_cases hstrict : (strictPrimes d F).Nonempty
  · obtain ⟨P,hP⟩ := hstrict
    obtain ⟨hu,hr,hn⟩ := strict_unique hm hP
    have he : strictPrimes d F = {P} := by
      ext Q
      simp only [mem_singleton]
      exact ⟨fun hQ => hu Q (mem_filter.mp hQ).1 (mem_filter.mp hQ).2.1, fun h => h ▸ hP⟩
    have hno : F ∉ leastPairLayer K F.natDegree d := by
      intro hh
      obtain ⟨_,Q,hQ,R,hR,G,hF⟩ := (mem_leastPairLayer_iff K hm rfl).mp hh
      have hdQ : Q ∣ F := ⟨R*G,by rw [hF];ring⟩
      have hdR : R ∣ F := ⟨Q*G,by rw [hF];ring⟩
      rw [hu Q hQ hdQ,hu R hR hdR] at hF
      have hPrime := (mem_filter.mp hP).1
      obtain ⟨hPm,_,_⟩ := mem_monicIrredFinsetK_iff.mp hPrime
      have hd : P ∣ F/P := ⟨G,by rw [hF,mul_assoc,mul_div_cancel_left₀ _ hPm.ne_zero]⟩
      exact excludes (monic_quotient hm hPm (mem_filter.mp hP).2.1).1 (mem_filter.mp hP).2.2 hPrime hd
    simp [roughIndicator,hr,hn,he,hno]
  · have he := not_nonempty_iff_eq_empty.mp hstrict
    by_cases hr : Rough d F
    · by_cases hn : Rough (d+1) F
      · have hno : F ∉ leastPairLayer K F.natDegree d := by
          intro hx
          obtain ⟨_,P,hP,Q,_,w,hw⟩ := (mem_leastPairLayer_iff K hm rfl).mp hx
          exact excludes hm hn hP ⟨Q*w,by rw [hw];ring⟩
        simp [roughIndicator,hr,hn,he,hno]
      · obtain ⟨P,hP,hd⟩ := irreducible_factor_of_gap hm hr hn
        obtain ⟨hPm,_,_⟩ := mem_monicIrredFinsetK_iff.mp hP
        obtain ⟨hG,hEq⟩ := monic_quotient hm hPm hd
        have hrough : Rough d (F/P) := ((rough_mul_iff hPm.ne_zero hG.ne_zero d).mp (by rwa [hEq])).2
        have hnr : ¬Rough (d+1) (F/P) := fun hh => hstrict ⟨P,mem_filter.mpr ⟨hP,hd,hh⟩⟩
        obtain ⟨Q,hQ,W,hW⟩ := irreducible_factor_of_gap hG hrough hnr
        have hyes : F ∈ leastPairLayer K F.natDegree d :=
          (mem_leastPairLayer_iff K hm rfl).mpr ⟨hr,P,hP,Q,hQ,W,
            hEq.symm.trans (by rw [hW];ring)⟩
        simp [roughIndicator,hr,hn,he,hyes]
    · have hn : ¬Rough (d+1) F := fun hh => hr (fun P hp => (Nat.le_succ _).trans (hh P hp))
      have hno : F ∉ leastPairLayer K F.natDegree d := fun hx =>
        hr ((mem_leastPairLayer_iff K hm rfl).mp hx).1
      simp [roughIndicator,hr,hn,he,hno]

private theorem tie_degree_unique {F : K[X]} (hm : F.Monic) {n d e : ℕ} (hdF : F.natDegree=n)
    (hd : F ∈ leastPairLayer K n d) (he : F ∈ leastPairLayer K n e) : d=e := by
  obtain ⟨hr,P,hP,Q,_,W,hW⟩ := (mem_leastPairLayer_iff K hm hdF).mp hd
  obtain ⟨hr',P',hP',Q',_,W',hW'⟩ := (mem_leastPairLayer_iff K hm hdF).mp he
  have lower {a b : ℕ} (hrough : Rough a F) {p : K[X]} (hp : p ∈ monicIrredFinsetK K b)
      (dvd : p ∣ F) : a≤b := by
    obtain ⟨hpm,hpi,hpd⟩ := mem_monicIrredFinsetK_iff.mp hp
    rw [←hpd]
    exact hrough p ((Polynomial.mem_normalizedFactors_iff hm.ne_zero).mpr ⟨hpi,hpm,dvd⟩)
  exact le_antisymm (lower hr hP' ⟨Q'*W',by rw [hW'];ring⟩)
    (lower hr' hP ⟨Q*W,by rw [hW];ring⟩)

noncomputable def tieIndicator (K : Type*) [Field K] [Fintype K] (n z0 z : ℕ) (F : K[X]) : ℤ :=
  if F ∈ firstTie K n z0 (z-z0) then 1 else 0

/-- Moving the lower cutoff across a range of degrees counts each input tie
once. Each remaining term is the removal of a prime of a specified degree. -/
theorem rough_levels {F : K[X]} (hm : F.Monic) {n z0 z : ℕ} (hd : F.natDegree=n) (hz : z0≤z) :
    roughIndicator z F = roughIndicator z0 F -
      (∑ d ∈ Ico z0 z, ((strictPrimes d F).card : ℤ)) - tieIndicator K n z0 z F := by
  classical
  have ht : (∑ d ∈ Ico z0 z, (if F∈leastPairLayer K n d then 1 else 0 : ℤ)) =
      tieIndicator K n z0 z F := by
    by_cases h : F∈firstTie K n z0 (z-z0)
    · obtain ⟨i,hi,hf⟩ := mem_biUnion.mp h
      have hi' := mem_range.mp hi
      have hit : z0+i ∈ Ico z0 z := mem_Ico.mpr ⟨by omega,by omega⟩
      rw [sum_eq_single_of_mem (z0+i) hit, ite_eq_left hf, tieIndicator,ite_eq_left h]
      intro d _ hne
      exact ite_eq_right (fun h' => hne (tie_degree_unique hm hd h' hf))
    · have hx (d) (hd' : d ∈ Ico z0 z) : F∉leastPairLayer K n d := by
        obtain ⟨h1,h2⟩ := mem_Ico.mp hd'
        intro hf
        apply h (mem_biUnion.mpr ⟨d-z0,mem_range.mpr (by omega),by simpa [Nat.add_sub_of_le h1] using hf⟩)
      simp [tieIndicator,h, sum_eq_zero (fun d hd' => ite_eq_right (hx d hd'))]
  have H : ∑ d ∈ Ico z0 z, (roughIndicator d F - roughIndicator (d+1) F) =
      (∑ d ∈ Ico z0 z, ((strictPrimes d F).card : ℤ)) + tieIndicator K n z0 z F := by
    rw [←ht,←sum_add_distrib]
    exact sum_congr rfl fun d _ => by simpa only [←hd] using rough_step hm d
  have htelescope := sum_Ico_sub (fun i => -(roughIndicator i F)) hz
  simp only [neg_sub_neg] at htelescope
  rw [htelescope] at H
  omega

end SuperPolyChar2.Part46g
