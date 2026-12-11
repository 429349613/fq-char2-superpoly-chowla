import SuperPolyChar2.Part51InfinityDegree
import SuperPolyChar2.Part51APFibres

/-!
# Frontier 10A: Good-fibre arithmetic

The freeze modulus and pivot selection depend on the actual factorization of the
reduced odd coordinate.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SuperPolyChar2.Part51GoodParameters

open Polynomial Finset
open scoped Classical
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A

variable {K : Type*} [Field K]

/-- The modulus fixing the repeated and shared prime contributions. -/
noncomputable def freezeModulus (A M g D : K[X]) : K[X] :=
  normalize (X^2 * (A*M)^2 * (sqfullPartK D)^2 * (gcd g D)^2)

theorem freezeModulus_monic {A M g D : K[X]} (hAM : A*M ≠ 0) (hD : D ≠ 0) :
    (freezeModulus A M g D).Monic := by
  unfold freezeModulus
  apply monic_normalize
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero)
    (pow_ne_zero _ hAM)) (pow_ne_zero _ (sqfullPartK_monic D).ne_zero))
    (pow_ne_zero _ (fun h => hD (by simpa [h] using gcd_dvd_right g D)))

theorem freezeModulus_degree_le {A M g D : K[X]} (hAM : A*M ≠ 0)
    (hg : g ∣ A*M) :
    (freezeModulus A M g D).natDegree ≤
      2 + 4*(A*M).natDegree + 2*(sqfullPartK D).natDegree := by
  have hg0 : g ≠ 0 := fun h => hAM (by simpa [h] using hg)
  have H := natDegree_le_of_dvd (gcd_dvd_left g D) hg0
  have H' := natDegree_le_of_dvd hg hAM
  unfold freezeModulus
  rw [natDegree_normalize]
  calc
    _ ≤ (X^2 * (A*M)^2 * (sqfullPartK D)^2).natDegree + ((gcd g D)^2).natDegree :=
      natDegree_mul_le
    _ ≤ ((X:K[X])^2 * (A*M)^2).natDegree + ((sqfullPartK D)^2).natDegree +
          ((gcd g D)^2).natDegree := by gcongr; exact natDegree_mul_le
    _ ≤ ((X:K[X])^2).natDegree + ((A*M)^2).natDegree +
          ((sqfullPartK D)^2).natDegree + ((gcd g D)^2).natDegree := by
      gcongr; exact natDegree_mul_le
    _ ≤ _ := by simp only [natDegree_pow, natDegree_X]; omega

theorem largest_prime_exists {D : K[X]} {L : ℕ}
    (hlarge : ∃ P ∈ irredSuppK D, L < P.natDegree) :
    ∃ P ∈ irredSuppK D, L < P.natDegree ∧
      ∀ p ∈ irredSuppK D, p.natDegree ≤ P.natDegree := by
  obtain ⟨p,hp,hpl⟩ := hlarge
  obtain ⟨P,hP,hmax⟩ := Finset.exists_max_image (irredSuppK D) natDegree ⟨p,hp⟩
  exact ⟨P,hP,hpl.trans_le (hmax p hp),hmax⟩

theorem repeated_pow_dvd_sqfull {D P : K[X]} (hP : P ∈ irredSuppK D)
    (he : 2 ≤ multK D P) : P ^ multK D P ∣ sqfullPartK D := by
  unfold sqfullPartK
  exact Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨hP,he⟩)

theorem pivot_simple {D P : K[X]} (hP : P ∈ irredSuppK D)
    (hlarge : (sqfullPartK D).natDegree < P.natDegree) :
    multK D P = 1 := by
  have hp := multK_pos_of_mem_irredSuppK hP
  by_contra! he
  have h := repeated_pow_dvd_sqfull hP (by omega)
  have hd := natDegree_le_of_dvd h (sqfullPartK_monic D).ne_zero
  rw [natDegree_pow] at hd
  nlinarith

theorem pivot_not_dvd_sqfull {D P : K[X]} (hlarge : (sqfullPartK D).natDegree < P.natDegree) :
    ¬ P ∣ sqfullPartK D :=
  fun h => (not_le_of_gt hlarge) (natDegree_le_of_dvd h (sqfullPartK_monic D).ne_zero)

theorem pivot_not_dvd_freezeModulus {A M g D P : K[X]} (hAM : A*M ≠ 0)
    (hg : g ∣ A*M) (hP : Prime P)
    (hX : 1 < P.natDegree) (hA : (A*M).natDegree < P.natDegree)
    (hS : (sqfullPartK D).natDegree < P.natDegree) : ¬ P ∣ freezeModulus A M g D := by
  unfold freezeModulus
  rw [dvd_normalize_iff]
  intro h
  rcases hP.dvd_mul.mp h with h | h
  · rcases hP.dvd_mul.mp h with h | h
    · rcases hP.dvd_mul.mp h with h | h
      · exact (not_le_of_gt hX) (by simpa using natDegree_le_of_dvd (hP.dvd_of_dvd_pow h) X_ne_zero)
      · exact (not_le_of_gt hA) (natDegree_le_of_dvd (hP.dvd_of_dvd_pow h) hAM)
    · exact pivot_not_dvd_sqfull hS (hP.dvd_of_dvd_pow h)
  · exact (not_le_of_gt hA) (natDegree_le_of_dvd (((hP.dvd_of_dvd_pow h).trans
      (gcd_dvd_left g D)).trans hg) hAM)

/-- Slack measured at the smallest allowed sub-box uses the actual frozen
    modulus, whose degree costs at most the squarefull and linear budgets. -/
theorem pivot_slack {A M g D P : K[X]} {m L H : ℕ} (hAM : A*M ≠ 0)
    (hg : g ∣ A*M) (hH : (sqfullPartK D).natDegree ≤ H)
    (hband : P.natDegree + L + (2 + 4*(A*M).natDegree + 2*H) ≤ m) :
    P.natDegree + L ≤ m - (freezeModulus A M g D).natDegree := by
  have hr := freezeModulus_degree_le (D := D) hAM hg
  omega

theorem remaining_prime_degree_sum_le {D P : K[X]} (hD : D.Monic)
    (hP : P ∈ irredSuppK D) :
    (∑ p ∈ (irredSuppK D).erase P, p.natDegree) + P.natDegree ≤ D.natDegree := by
  classical
  have hd := congrArg natDegree (monic_eq_prod_irredSuppK hD)
  rw [natDegree_prod_of_monic _ _ (fun p hp => (monic_of_mem_irredSuppK hp).pow _)] at hd
  rw [Finset.sum_erase_add _ _ hP]
  rw [hd]
  apply sum_le_sum
  intro p hp
  rw [natDegree_pow]
  have hm := multK_pos_of_mem_irredSuppK hp
  simpa using Nat.mul_le_mul_right p.natDegree hm

/-- Any subset of the non-pivot prime factors fits into two bins under the
    three-halves capacity budget. In particular this applies after removing
    all frozen primes. -/
theorem two_bins_remaining {D P : K[X]} (hD : D.Monic)
    (hP : P ∈ irredSuppK D)
    (hmax : ∀ p ∈ irredSuppK D, p.natDegree ≤ P.natDegree)
    {s : Finset K[X]} (hs : s ⊆ (irredSuppK D).erase P)
    (cap : ℕ) (hcap : P.natDegree ≤ cap)
    (hbudget : 2*(D.natDegree-P.natDegree) ≤ 3*cap) :
    ∃ a b : Finset K[X], Disjoint a b ∧ a ∪ b = s ∧
        (∑ p ∈ a, p.natDegree) ≤ cap ∧ (∑ p ∈ b, p.natDegree) ≤ cap := by
  have hpos (p : K[X]) (hp : p ∈ s) : 0 < p.natDegree :=
    (irreducible_of_mem_irredSuppK (mem_of_mem_erase (hs hp))).natDegree_pos
  have hpc (p : K[X]) (hp : p ∈ s) : p.natDegree ≤ cap :=
    (hmax p (mem_of_mem_erase (hs hp))).trans hcap
  have hsum : 2 * (∑ p ∈ s, p.natDegree) ≤ 3*cap := by
    have hb := remaining_prime_degree_sum_le hD hP
    have hw : (∑ p ∈ s, p.natDegree) ≤ ∑ p ∈ (irredSuppK D).erase P, p.natDegree :=
      sum_le_sum_of_subset hs
    omega
  obtain ⟨a,b,had,hab,ha,hb⟩ := Part51VdC.two_bins_of_three_halves_budget s natDegree cap hpos hpc hsum
  refine ⟨a,b,had,?_,ha,hb⟩
  convert hab

theorem multK_mul_of_nonzero {g D P : K[X]} (hg : g ≠ 0) (hD : D ≠ 0) :
    multK (g*D) P = multK g P + multK D P := by
  unfold multK
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hg hD,Multiset.count_add]

/-- Every prime shared with the fixed coordinate, or repeated in the reduced
    coordinate, is frozen to twice its full multiplicity in the original
    coordinate. The simple shared case uses exactly the extra gcd factor. -/
theorem frozen_prime_power {A M g D P : K[X]} (hAM : A*M ≠ 0)
    (hg : g ∣ A*M) (hD : D ≠ 0) (hPm : P.Monic) (hP : Prime P)
    (hf : P ∣ g ∨ 2 ≤ multK D P) :
    P ^ (2 * multK (g*D) P) ∣ freezeModulus A M g D := by
  have hg0 : g ≠ 0 := fun h => hAM (by simpa [h] using hg)
  have hG := ((pow_dvd_iff_multK_le hPm hP hg0 _).2 (le_refl _)).trans hg
  have hDpow := (pow_dvd_iff_multK_le hPm hP hD _).2 (le_refl _)
  have hpart : P ^ multK D P ∣ sqfullPartK D * gcd g D := by
    by_cases he : 2 ≤ multK D P
    · have h1 : P ∣ D := (dvd_iff_multK_pos hPm hP hD).2 (by omega)
      have hps := (mem_irredSuppK_iff hD).2 ⟨hPm,hP.irreducible,h1⟩
      exact (repeated_pow_dvd_sqfull hps he).trans (dvd_mul_right _ _)
    · by_cases h0 : multK D P = 0
      · simp [h0]
      · have h1 : multK D P = 1 := by omega
        rw [h1,pow_one] at hDpow ⊢
        exact (dvd_gcd (hf.resolve_right he) hDpow).trans (dvd_mul_left _ _)
  rw [multK_mul_of_nonzero hg0 hD, mul_add, pow_add]
  unfold freezeModulus
  rw [dvd_normalize_iff]
  have h := mul_dvd_mul (pow_dvd_pow_of_dvd hG 2) (pow_dvd_pow_of_dvd hpart 2)
  rw [mul_pow, ←pow_mul, ←pow_mul, mul_comm (multK g P) 2, mul_comm (multK D P) 2] at h
  exact h.trans (by
    convert dvd_mul_left ((A*M)^2 * ((sqfullPartK D)^2 * (gcd g D)^2)) ((X:K[X])^2) using 1 <;> ring)

theorem irredSuppK_normalize_eq {D : K[X]} (hD : D ≠ 0) :
    irredSuppK (normalize D) = irredSuppK D := by
  ext P
  rw [mem_irredSuppK_iff (monic_normalize hD).ne_zero, mem_irredSuppK_iff hD,
    dvd_normalize_iff]

theorem oddModulus_eq_normalize {D : K[X]} (hD : D ≠ 0) :
    Part50SwanBridge.oddModulus D = normalize D := by
  rw [Part50SwanBridge.oddModulus,normalize_apply,coe_normUnit_of_ne_zero hD,mul_comm]

theorem multK_normalize_eq {D P : K[X]} (hD : D ≠ 0) (hPm : P.Monic)
    (hP : Prime P) : multK (normalize D) P = multK D P := by
  have h1 := (pow_dvd_iff_multK_le hPm hP (monic_normalize hD).ne_zero
    (multK (normalize D) P)).2 (le_refl _)
  have h2 := (pow_dvd_iff_multK_le hPm hP hD (multK D P)).2 (le_refl _)
  exact le_antisymm ((pow_dvd_iff_multK_le hPm hP hD _).1 (dvd_normalize_iff.1 h1))
    ((pow_dvd_iff_multK_le hPm hP (monic_normalize hD).ne_zero _).1 (dvd_normalize_iff.2 h2))

/-- No prime outside the freeze modulus can come from the fixed gcd or
    have higher multiplicity. -/
theorem unfrozen_prime_simple {A M g D P : K[X]} (hAM : A*M ≠ 0)
    (hg : g ∣ A*M) (hD : D ≠ 0) (hPs : P ∈ irredSuppK (g*D))
    (hfree : ¬ P ∣ freezeModulus A M g D) :
    P ∈ irredSuppK D ∧ multK (g*D) P = 1 := by
  have hg0 : g ≠ 0 := fun h => hAM (by simpa [h] using hg)
  have hPm := monic_of_mem_irredSuppK hPs
  have hP := prime_of_mem_irredSuppK hPs
  have hpos := multK_pos_of_mem_irredSuppK hPs
  have hbad : ¬ (P ∣ g ∨ 2 ≤ multK D P) := by
    intro h
    have hf := frozen_prime_power hAM hg hD hPm hP h
    have hs : P^1 ∣ P^(2*multK (g*D) P) := pow_dvd_pow _ (by omega)
    rw [pow_one] at hs
    exact hfree (hs.trans hf)
  push Not at hbad
  have hmg : multK g P = 0 := by
    have hh : ¬ 0 < multK g P := fun h => hbad.1 ((dvd_iff_multK_pos hPm hP hg0).2 h)
    omega
  have hmd : multK (g*D) P = multK D P := by rw [multK_mul_of_nonzero hg0 hD,hmg,zero_add]
  have hdiv : P ∣ D := (dvd_iff_multK_pos hPm hP hD).2 (by omega)
  exact ⟨(mem_irredSuppK_iff hD).2 ⟨hPm,hP.irreducible,hdiv⟩,by omega⟩

/-- A prime dividing the freeze modulus is fixed at its full local depth,
    including simple primes frozen only by the linear or origin factors. -/
theorem freezeModulus_full_prime_power {A M g D P : K[X]} (hAM : A*M ≠ 0)
    (hg : g ∣ A*M) (hD : D ≠ 0) (hPs : P ∈ irredSuppK (g*D))
    (hfree : P ∣ freezeModulus A M g D) :
    P ^ (2*multK (g*D) P) ∣ freezeModulus A M g D := by
  have hg0 : g ≠ 0 := fun h => hAM (by simpa [h] using hg)
  have hPm := monic_of_mem_irredSuppK hPs
  have hP := prime_of_mem_irredSuppK hPs
  have hpos := multK_pos_of_mem_irredSuppK hPs
  by_cases hbad : P ∣ g ∨ 2 ≤ multK D P
  · exact frozen_prime_power hAM hg hD hPm hP hbad
  · push Not at hbad
    have hmg : multK g P = 0 := by
      have hh : ¬ 0 < multK g P := fun h => hbad.1 ((dvd_iff_multK_pos hPm hP hg0).2 h)
      omega
    have hm : multK (g*D) P = 1 := by
      rw [multK_mul_of_nonzero hg0 hD,hmg,zero_add] at hpos ⊢
      omega
    rw [hm,mul_one]
    have hr : freezeModulus A M g D =
        normalize ((X*(A*M)*sqfullPartK D*gcd g D)^2) := by
      unfold freezeModulus
      apply congrArg (normalize : K[X] → K[X])
      simp only [mul_pow]
    have hb : P ∣ (X*(A*M)*sqfullPartK D*gcd g D)^2 :=
      dvd_normalize_iff.1 (hr ▸ hfree)
    exact hr.symm ▸ (dvd_normalize_iff.2 (pow_dvd_pow_of_dvd (hP.dvd_of_dvd_pow hb) 2))

theorem two_bins_remaining_nonzero {D P : K[X]} (hD : D ≠ 0)
    (hP : P ∈ irredSuppK D)
    (hmax : ∀ p ∈ irredSuppK D, p.natDegree ≤ P.natDegree)
    {s : Finset K[X]} (hs : s ⊆ (irredSuppK D).erase P)
    (cap : ℕ) (hcap : P.natDegree ≤ cap)
    (hbudget : 2*(D.natDegree-P.natDegree) ≤ 3*cap) :
    ∃ a b : Finset K[X], Disjoint a b ∧ a ∪ b = s ∧
        (∑ p ∈ a, p.natDegree) ≤ cap ∧ (∑ p ∈ b, p.natDegree) ≤ cap := by
  have H := irredSuppK_normalize_eq hD
  apply two_bins_remaining (monic_normalize hD) (by simpa only [H] using hP)
    (by simpa only [H] using hmax) (by simpa only [H] using hs) cap hcap
  simpa only [natDegree_normalize] using hbudget

/-- Select the actual largest reduced prime and pack every other unfrozen
    factor into two bins, with the smallest sub-box retaining slack L. -/
theorem exists_actual_pivot_bins {A M g D c : K[X]} {m L H : ℕ}
    (hAM : A*M ≠ 0) (hc : c ≠ 0) (hg : g ∣ A*M) (hD : D ≠ 0)
    (hlarge : ∃ P ∈ irredSuppK D, L < P.natDegree)
    (hsmall : ∀ P ∈ irredSuppK D,
      P.natDegree + L + (2+4*(A*M).natDegree+2*H) ≤ m)
    (hL : max (max 1 (A*M).natDegree) (max c.natDegree H) ≤ L)
    (hH : (sqfullPartK D).natDegree ≤ H)
    (hbudget : 2*D.natDegree ≤ 3*(m-L-(2+4*(A*M).natDegree+2*H))) :
    let R := freezeModulus A M g D
    let C := normalize (g*D)
    let cap := m - R.natDegree - L
    ∃ P ∈ irredSuppK C, L < P.natDegree ∧ P.natDegree ≤ cap ∧ multK C P = 1 ∧
      (¬ P ∣ R) ∧ (¬ P ∣ A*M) ∧ (¬ P ∣ c) ∧
      ∃ a b : Finset K[X], Disjoint a b ∧
        a ∪ b = ((irredSuppK C).erase P).filter (fun p => ¬ p ∣ R) ∧
        (∑ p ∈ a, p.natDegree) ≤ cap ∧ (∑ p ∈ b, p.natDegree) ≤ cap := by
  classical
  dsimp only
  let R := freezeModulus A M g D
  let C := normalize (g*D)
  let cap := m - R.natDegree - L
  have hg0 : g ≠ 0 := fun h => hAM (by simpa [h] using hg)
  have hgd := mul_ne_zero hg0 hD
  obtain ⟨P,hP,hPl,hmax⟩ := largest_prime_exists hlarge
  have hPdata := (mem_irredSuppK_iff hD).1 hP
  have hPprime := prime_of_mem_irredSuppK hP
  have h1 := le_max_left 1 (A*M).natDegree |>.trans (le_max_left _ _) |>.trans hL
  have hA := le_max_right 1 (A*M).natDegree |>.trans (le_max_left _ _) |>.trans hL
  have hC := le_max_left c.natDegree H |>.trans (le_max_right _ _) |>.trans hL
  have hH' := le_max_right c.natDegree H |>.trans (le_max_right _ _) |>.trans hL
  have hf := pivot_not_dvd_freezeModulus hAM hg hPprime
    (h1.trans_lt hPl) (hA.trans_lt hPl) ((hH.trans hH').trans_lt hPl)
  have hPA : ¬ P ∣ A*M := fun h => (not_le_of_gt (hA.trans_lt hPl)) (natDegree_le_of_dvd h hAM)
  have hPc : ¬ P ∣ c := fun h => (not_le_of_gt (hC.trans_lt hPl)) (natDegree_le_of_dvd h hc)
  have hPgd : P ∈ irredSuppK (g*D) := (mem_irredSuppK_iff hgd).2
    ⟨hPdata.1,hPdata.2.1,dvd_mul_of_dvd_right hPdata.2.2 _⟩
  have hPC : P ∈ irredSuppK C := by simpa only [C,irredSuppK_normalize_eq hgd] using hPgd
  have hM : multK C P = 1 := by
    change multK (normalize (g*D)) P = 1
    rw [multK_normalize_eq hgd hPdata.1 hPprime]
    exact (unfrozen_prime_simple hAM hg hD hPgd hf).2
  have hcap : P.natDegree ≤ cap := by
    have h := pivot_slack hAM hg hH (hsmall P hP)
    dsimp [cap,R]
    omega
  let s := ((irredSuppK C).erase P).filter (fun p => ¬ p ∣ R)
  have hs : s ⊆ (irredSuppK D).erase P := by
    intro p hp
    have ⟨hp₁,hp₂⟩ := mem_filter.mp hp
    have ⟨hp₃,hp₄⟩ := mem_erase.mp hp₁
    have hp₅ : p ∈ irredSuppK (g*D) := by simpa only [C,irredSuppK_normalize_eq hgd] using hp₄
    exact mem_erase.mpr ⟨hp₃,(unfrozen_prime_simple hAM hg hD hp₅ hp₂).1⟩
  have hspace : 2*(D.natDegree-P.natDegree) ≤ 3*cap := by
    have hr := freezeModulus_degree_le (D := D) hAM hg
    dsimp [cap,R]
    omega
  refine ⟨P,hPC,hPl,hcap,hM,hf,hPA,hPc,?_⟩
  obtain ⟨a,b,hab,hu,ha,hb⟩ := two_bins_remaining_nonzero hD hP hmax hs cap hcap hspace
  refine ⟨a,b,hab,?_,ha,hb⟩
  convert hu

section TopGap

open Part51 SuperPolyChar2.Part36a

variable [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
private theorem degree_sum_le_of_each {ι : Type*} (s : Finset ι) (f : ι → K[X])
    {m : ℕ} (hs : ∀ i ∈ s, (f i).natDegree ≤ m) :
    (∑ i ∈ s, f i).natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [finsetSum_coeff]
  exact Finset.sum_eq_zero (fun i hi => coeff_eq_zero_of_natDegree_lt ((hs i hi).trans_lt hk))

omit [Fintype K] [CharP K 2] in
private theorem natDegree_linearized_term_le (F c : K[X]) (j : ℕ) :
    (c * frobIter j F).natDegree ≤ c.natDegree + 2^j * F.natDegree := by
  rw [frobIter_eq_pow]
  exact natDegree_mul_le.trans (Nat.add_le_add_left natDegree_pow_le _)

omit [Fintype K] in
private theorem sum_sq_eq_sq_sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) :
    ∑ i ∈ s, f i ^ 2 = (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih, CharTwo.add_sq]

private theorem split0_linearized_eq {d : ℕ} (A B F : K[X]) (c : Fin d → K[X]) :
    split0K (linearized 1 A B c F) =
      (∑ j, c j * frobIter (j : ℕ) F) + split0K (A*F+B) := by
  rw [linearized, one_mul, add_assoc, sum_sq_eq_sq_sum, split0K_add, split0_sq]

/-- The last Frobenius term fixes the actual driver degree when the
    lower coefficients satisfy the displayed numerical degree margins. -/
theorem leading_split0_linearized {d : ℕ} (A B F : K[X]) (c : Fin (d+1) → K[X])
    (hF : F ≠ 0) (hc : c (Fin.last d) ≠ 0)
    (hlower : ∀ j : Fin (d+1), j ≠ Fin.last d →
      (c j).natDegree + 2^(j : ℕ)*F.natDegree <
        (c (Fin.last d)).natDegree + 2^d*F.natDegree)
    (hlin : (split0K (A*F+B)).natDegree <
        (c (Fin.last d)).natDegree + 2^d*F.natDegree) :
    (split0K (linearized 1 A B c F)).natDegree =
        (c (Fin.last d)).natDegree + 2^d*F.natDegree := by
  classical
  let f (j : Fin (d+1)) := c j * frobIter (j : ℕ) F
  let j₀ := Fin.last d
  let m := (c j₀).natDegree + 2^d*F.natDegree
  have hfm : (f j₀).natDegree = m := by
    unfold f m
    rw [frobIter_eq_pow, natDegree_mul hc (pow_ne_zero _ hF), natDegree_pow]
    rfl
  have hm : 0 < m := Nat.zero_le _ |>.trans_lt hlin
  rw [split0_linearized_eq]
  change ((∑ j, f j) + split0K (A*F+B)).natDegree = m
  rw [← Finset.sum_erase_add _ f (mem_univ j₀)]
  rw [show (∑ j ∈ univ.erase j₀, f j) + f j₀ + split0K (A*F+B) =
    ((∑ j ∈ univ.erase j₀, f j) + split0K (A*F+B)) + f j₀ by abel]
  rw [natDegree_add_eq_right_of_natDegree_lt, hfm]
  rw [hfm]
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  rw [max_lt_iff]
  refine ⟨(degree_sum_le_of_each _ _ ?_).trans_lt (Nat.sub_lt hm (by decide : 0 < 1)),hlin⟩
  intro j hj
  have hj' : j ≠ j₀ := (mem_erase.mp hj).1
  exact Nat.le_sub_one_of_lt ((natDegree_linearized_term_le F (c j) j).trans_lt (hlower j hj'))

omit [Fintype K] [CharP K 2] in
/-- A short displacement in the original input supplies a gap of at least
    the same depth in each nonlinear term of the actual affine driver. -/
theorem degree_evenDriver_step {d : ℕ} (S Q W : K[X]) (c : Fin d → K[X])
    {n m L : ℕ} (hshort : (Q*W^2).natDegree + L ≤ n)
    (hcoeff : ∀ j : Fin d, (c j).natDegree + 2^(j : ℕ)*n ≤ m)
    (hlin : S.natDegree + Q.natDegree + W.natDegree + L ≤ m) :
    (((∑ j, c j * frobIter (j : ℕ) (Q*W^2)) + S*Q*W).natDegree + L ≤ m) := by
  have hm : L ≤ m := by omega
  have hterm (j : Fin d) :
      (c j * frobIter (j : ℕ) (Q*W^2)).natDegree ≤ m-L := by
    have h₁ := natDegree_linearized_term_le (Q*W^2) (c j) j
    have hp : 1 ≤ (2 : ℕ)^(j : ℕ) := Nat.one_le_of_lt (pow_pos (by decide) _)
    have h₂ := Nat.mul_le_mul_left (2^(j : ℕ)) hshort
    have h₃ := Nat.mul_le_mul_right L hp
    rw [Nat.mul_add] at h₂
    simp only [one_mul] at h₃
    have h₄ := hcoeff j
    omega
  have hs := degree_sum_le_of_each univ _ (fun j _ => hterm j)
  have ha : (S*Q*W).natDegree ≤ m-L :=
    (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)).trans (by omega)
  have hg := (natDegree_add_le _ _).trans (max_le hs ha)
  omega

private theorem split0_degree_twice_le (F : K[X]) :
    2*(split0K F).natDegree ≤ F.natDegree := by
  by_cases hE : split0K F = 0
  · simp [hE]
  by_cases hD : split1K F = 0
  · have h := congrArg natDegree (frobenius_split_exists_K F)
    simp only [hD,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,natDegree_pow] at h
    omega
  have hF := congrArg natDegree (frobenius_split_exists_K F)
  have hEdeg : ((split0K F)^2).natDegree = 2*(split0K F).natDegree := natDegree_pow _ _
  have hDdeg : (X*(split1K F)^2).natDegree = 1 + 2*(split1K F).natDegree := by
    rw [natDegree_mul X_ne_zero (pow_ne_zero _ hD),natDegree_X,natDegree_pow]
  have hneq : ((split0K F)^2).natDegree ≠ (X*(split1K F)^2).natDegree := by omega
  rcases lt_or_gt_of_ne hneq with h | h
  · rw [natDegree_add_eq_right_of_natDegree_lt h,hDdeg] at hF
    omega
  · rw [natDegree_add_eq_left_of_natDegree_lt h,hEdeg] at hF
    omega

/-- A concrete eventual threshold for the top degree argument. The top
    Frobenius index is numbered from zero. -/
theorem leading_split0_linearized_of_threshold {d : ℕ} (A B F : K[X])
    (c : Fin (d+1) → K[X]) (hc : c (Fin.last d) ≠ 0)
    (hA : A.natDegree < F.natDegree) (hB : B.natDegree < 2*F.natDegree)
    (hC : ∀ j, (c j).natDegree < F.natDegree) :
    (split0K (linearized 1 A B c F)).natDegree =
      (c (Fin.last d)).natDegree + 2^d*F.natDegree := by
  have hn : 0 < F.natDegree := Nat.zero_le _ |>.trans_lt hA
  apply leading_split0_linearized A B F c (fun he => by simp [he] at hn) hc
  · intro j hj
    have hjd : (j : ℕ) < d := by
      have hj' : (j : ℕ) ≤ d := by have := j.isLt; omega
      by_contra! h
      apply hj
      apply Fin.ext
      change (j : ℕ) = d
      omega
    have hp : 2^(j : ℕ) < (2 : ℕ)^d := (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))) hjd
    have ht := Nat.mul_le_mul_right F.natDegree hp
    rw [Nat.succ_eq_add_one,Nat.add_mul,one_mul] at ht
    have h := hC j
    omega
  · have hm : (A*F+B).natDegree < 2*F.natDegree := by
      apply lt_of_le_of_lt (natDegree_add_le _ _)
      rw [max_lt_iff]
      refine ⟨natDegree_mul_le.trans_lt ?_,hB⟩
      omega
    have h := split0_degree_twice_le (A*F+B)
    have hp : 1 ≤ (2:ℕ)^d := Nat.one_le_of_lt (pow_pos (by decide) _)
    have ht := Nat.mul_le_mul_right F.natDegree hp
    simp only [one_mul] at ht
    omega

omit [Fintype K] [CharP K 2] in
/-- The full gap is multiplied by the largest Frobenius power, rather than
    merely surviving as a gap of the original short-box depth. -/
theorem degree_evenDriver_step_frobenius {d : ℕ} (S Q W : K[X]) (c : Fin (d+1) → K[X])
    {n L : ℕ} (hshort : (Q*W^2).natDegree + L ≤ n)
    (hcoeff : ∀ j, (c j).natDegree ≤ n-L)
    (hlin : S.natDegree + Q.natDegree + W.natDegree ≤ 2^d*(n-L)) :
    (((∑ j, c j * frobIter (j : ℕ) (Q*W^2)) + S*Q*W).natDegree + 2^d*L ≤
      (c (Fin.last d)).natDegree + 2^d*n) := by
  have hs : (Q*W^2).natDegree ≤ n-L := by omega
  have hterm (j : Fin (d+1)) :
      (c j * frobIter (j : ℕ) (Q*W^2)).natDegree ≤ (c (Fin.last d)).natDegree + 2^d*(n-L) := by
    have ha := natDegree_linearized_term_le (Q*W^2) (c j) j
    have hmul := Nat.mul_le_mul_left (2^(j : ℕ)) hs
    by_cases hj : j = Fin.last d
    · subst j
      change ((2:ℕ)^d * (Q*W^2).natDegree) ≤ 2^d*(n-L) at hmul
      change (c (Fin.last d) * frobIter d (Q*W^2)).natDegree ≤ _
      change (c (Fin.last d) * frobIter d (Q*W^2)).natDegree ≤
        (c (Fin.last d)).natDegree + 2^d*(Q*W^2).natDegree at ha
      omega
    · have hjd : (j : ℕ) < d := by
        have hj' : (j : ℕ) ≤ d := by have := j.isLt; omega
        by_contra! h
        apply hj
        apply Fin.ext
        change (j : ℕ) = d
        omega
      have hp : 2^(j : ℕ) < (2 : ℕ)^d := (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))) hjd
      have ht := Nat.mul_le_mul_right (n-L) hp
      rw [Nat.succ_eq_add_one,Nat.add_mul,one_mul] at ht
      have hc := hcoeff j
      omega
  have ha : (S*Q*W).natDegree ≤ (c (Fin.last d)).natDegree + 2^d*(n-L) :=
    (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)).trans (by omega)
  have hg := (natDegree_add_le _ _).trans
    (max_le (degree_sum_le_of_each univ _ (fun j _ => hterm j)) ha)
  have hsum : n-L+L=n := by omega
  have hmul : 2^d*(n-L) + 2^d*L = 2^d*n := by rw [← Nat.mul_add, hsum]
  omega

omit [Fintype K] [CharP K 2] in
/-- A box of length t has room for the full 2L gap in its input displacement
    if cutting its top L coefficients and fixing its remainder leave a
    polynomial of degree strictly less than t-L. -/
theorem input_shift_degree_gap (Q W : K[X]) {n t L : ℕ}
    (hbox : Q.natDegree + 2*t ≤ n+1)
    (hW : W.natDegree + L < t) :
    (Q*W^2).natDegree + 2*L ≤ n := by
  have hd : (Q*W^2).natDegree ≤ Q.natDegree + 2*W.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add_left natDegree_pow_le _)
  omega

/-- The even driver on the actual short-box parametrization retains a gap
    of 2^(d+1) L in its top coefficients, with d the zero-based top index. -/
theorem actual_evenDriver_top_gap {V : Type*} [AddCommGroup V]
    (ι : V →+ K[X]) (S Q B F U R : K[X]) {d n t L : ℕ}
    (c : Fin (d+1) → K[X]) (hc : c (Fin.last d) ≠ 0)
    (hanchor : (F+Q*U^2).natDegree = n)
    (hA : (S^2*Q).natDegree < n) (hB : B.natDegree < 2*n)
    (hC : ∀ j, (c j).natDegree < n)
    (hCs : ∀ j, (c j).natDegree ≤ n-2*L)
    (hbox : Q.natDegree + 2*t ≤ n+1)
    (hW : ∀ h, (R*ι h).natDegree + L < t)
    (hlin : ∀ h, S.natDegree+Q.natDegree+(R*ι h).natDegree ≤ 2^d*(n-2*L)) :
    (Part51VdC.evenDriver ι S Q B F U R c 0).natDegree =
      (c (Fin.last d)).natDegree + 2^d*n ∧
    ∀ h, (Part51VdC.evenDriver ι S Q B F U R c h -
        Part51VdC.evenDriver ι S Q B F U R c 0).natDegree + 2^(d+1)*L ≤
          (Part51VdC.evenDriver ι S Q B F U R c 0).natDegree := by
  have he : Part51VdC.evenDriver ι S Q B F U R c 0 =
      split0K (linearized 1 (S^2*Q) B c (F+Q*U^2)) := by
    simp [Part51VdC.evenDriver]
  have hd : (Part51VdC.evenDriver ι S Q B F U R c 0).natDegree =
      (c (Fin.last d)).natDegree + 2^d*n := by
    rw [he]
    have htop := leading_split0_linearized_of_threshold (S^2*Q) B (F+Q*U^2) c hc
      (by rwa [hanchor]) (by rwa [hanchor]) (fun j => by rw [hanchor]; exact hC j)
    rw [hanchor] at htop
    exact htop
  refine ⟨hd,?_⟩
  intro h
  have hh := Part51VdC.evenDriver_shift_formula ι S Q B F U R c 0 h
  rw [zero_add,add_assoc] at hh
  rw [hh,add_sub_cancel_left,hd]
  have hi := input_shift_degree_gap Q (R*ι h) hbox (hW h)
  have hm := degree_evenDriver_step_frobenius S Q (R*ι h) c hi hCs (hlin h)
  rw [show (2:ℕ)^(d+1)*L = 2^d*(2*L) by rw [pow_succ (2:ℕ),Nat.mul_assoc]]
  exact hm

/-- In the even-dominated case the leading coefficient degree does not cost
    a constant in the infinity degree ratio: it is covered by deg D. -/
theorem infinity_ratio_le {d n L a b e : ℕ}
    (he : a + 2^d*n = b+e+1) (hab : a ≤ b+1) :
    (2*e-1)/(2^(d+1)*L) ≤ n/L := by
  have he' : e ≤ 2^d*n := by omega
  have hp : 0 < (2:ℕ)^(d+1) := pow_pos (by decide) _
  calc
    _ ≤ (2^(d+1)*n)/(2^(d+1)*L) := by
      apply Nat.div_le_div_right
      rw [pow_succ (2:ℕ) d]
      have hh := Nat.mul_le_mul_left 2 he'
      calc
        _ ≤ 2 * (2^d*n) := by omega
        _ = _ := by ring
    _ = _ := Nat.mul_div_mul_left _ _ hp

/-- The number of cube vertices has an absolute fourth-power-of-two overhead
    once there are at most two bins and the infinity ratio is at most n/L. -/
theorem vdC_vertex_budget {ratio n L t : ℕ}
    (hr : ratio ≤ n/L) (ht : t ≤ 2) (hsize : 4 ≤ n/L) :
    (2:ℕ) ^ (max (3*t) (ratio.log2+4)) ≤ 16*(n/L) := by
  have hp : Monotone (fun k : ℕ => (2:ℕ)^k) :=
    (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).monotone
  have hbins : (2:ℕ)^(3*t) ≤ 16*(n/L) := by
    calc
      _ ≤ (2:ℕ)^6 := hp (by omega)
      _ ≤ _ := by norm_num; omega
  have hinf : (2:ℕ)^(ratio.log2+4) ≤ 16*(n/L) := by
    have hl : ratio.log2 ≤ (n/L).log2 := by
      rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
      exact Nat.log_mono_right hr
    have hb : (2:ℕ)^((n/L).log2) ≤ n/L := by
      rw [Nat.log2_eq_log_two]
      exact Nat.pow_log_le_self 2 (by omega)
    calc
      _ ≤ (2:ℕ)^((n/L).log2+4) := hp (by omega)
      _ = 16*(2:ℕ)^((n/L).log2) := by rw [pow_add,mul_comm]; norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ hb
  rcases le_total (3*t) (ratio.log2+4) with h | h
  · simpa only [max_eq_right h] using hinf
  · simpa only [max_eq_left h] using hbins

end TopGap

end SuperPolyChar2.Part51GoodParameters
