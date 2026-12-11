import SuperPolyChar2.Part51GoodParameters

/-!
# Frontier 10A: the actual finite bins of a good fibre

The two direction moduli are products of the actual assigned primes. The
third set consists of the frozen factors, which are fixed at their full
local depth.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SuperPolyChar2.Part51BinSetup

open Polynomial Finset
open scoped Classical
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B Char2Chowla.Part27a3A Char2Chowla.Part27b2A
open Part50SwanBridge Part51GoodParameters

variable {K : Type*} [Field K]

/-- Each direction modulus is the product of its assigned primes. -/
noncomputable def primeProduct (s : Finset K[X]) : K[X] := ∏ P ∈ s, P

theorem primeProduct_monic {D : K[X]} {s : Finset K[X]}
    (hs : s ⊆ irredSuppK D) : (primeProduct s).Monic :=
  monic_prod_of_monic _ _ (fun _ hp => monic_of_mem_irredSuppK (hs hp))

theorem primeProduct_degree {D : K[X]} {s : Finset K[X]}
    (hs : s ⊆ irredSuppK D) :
    (primeProduct s).natDegree = ∑ P ∈ s, P.natDegree :=
  natDegree_prod_of_monic _ _ (fun _ hp => monic_of_mem_irredSuppK (hs hp))

theorem dvd_primeProduct_of_mem {s : Finset K[X]} {P : K[X]} (hP : P ∈ s) :
    P ∣ primeProduct s := dvd_prod_of_mem id hP

theorem not_dvd_primeProduct {D P : K[X]} {s : Finset K[X]}
    (hD : s ⊆ irredSuppK D) (hP : P ∈ irredSuppK D) (hs : P ∉ s) :
    ¬ P ∣ primeProduct s := by
  intro hp
  have hmem : P ∈ irredSuppK (primeProduct s) :=
    (mem_irredSuppK_iff (primeProduct_monic hD).ne_zero).2
      ⟨monic_of_mem_irredSuppK hP,irreducible_of_mem_irredSuppK hP,hp⟩
  have he : irredSuppK (primeProduct s) = s :=
    irredSuppK_prod_monic_primes s (fun q h => ⟨monic_of_mem_irredSuppK (hD h),
      prime_of_mem_irredSuppK (hD h)⟩)
  exact hs (he ▸ hmem)

/-- Verify all of the finite-bin premises of the anchored arithmetic bound,
    retaining the original odd coordinate and its normalized conductor. -/
structure BinSetup (D R P : K[X]) (m ell : ℕ) where
  s0 : Finset K[X]
  s1 : Finset K[X]
  s2 : Finset K[X]
  subset0 : s0 ⊆ irredSuppK (oddModulus D)
  subset1 : s1 ⊆ irredSuppK (oddModulus D)
  subset2 : s2 ⊆ irredSuppK (oddModulus D)
  simple1 : ∀ p ∈ s1, multK (oddModulus D) p = 1
  simple2 : ∀ p ∈ s2, multK (oddModulus D) p = 1
  frozen : ∀ p ∈ s0, (crtFactor2K (oddModulus D) p)^2 ∣ R
  disjoint12 : Disjoint s1 s2
  disjoint120 : Disjoint (s1 ∪ s2) s0
  pivotNotMem : P ∉ (s1 ∪ s2) ∪ s0
  cover : irredSuppK (oddModulus D) = insert P ((s1 ∪ s2) ∪ s0)
  width1 : ell ≤ m - (primeProduct s1).natDegree
  width2 : ell ≤ m - (primeProduct s2).natDegree
  pivotMem : P ∈ irredSuppK (oddModulus D)
  pivotSimple : multK (oddModulus D) P = 1
  pivotLarge : ell ≤ P.natDegree
  pivotWidth : P.natDegree+ell ≤ m
  pivotUnfrozen : ¬ P ∣ R

namespace BinSetup

variable {D R P : K[X]} {m ell : ℕ}

noncomputable def M1 (x : BinSetup D R P m ell) : K[X] := primeProduct x.s1
noncomputable def M2 (x : BinSetup D R P m ell) : K[X] := primeProduct x.s2

theorem M1_monic (x : BinSetup D R P m ell) : x.M1.Monic := primeProduct_monic x.subset1
theorem M2_monic (x : BinSetup D R P m ell) : x.M2.Monic := primeProduct_monic x.subset2
theorem M1_degree (x : BinSetup D R P m ell) : x.M1.natDegree = ∑ q ∈ x.s1, q.natDegree :=
  primeProduct_degree x.subset1
theorem M2_degree (x : BinSetup D R P m ell) : x.M2.natDegree = ∑ q ∈ x.s2, q.natDegree :=
  primeProduct_degree x.subset2
theorem M1_dvd (x : BinSetup D R P m ell) {q : K[X]} (hq : q ∈ x.s1) : q ∣ x.M1 :=
  dvd_primeProduct_of_mem hq
theorem M2_dvd (x : BinSetup D R P m ell) {q : K[X]} (hq : q ∈ x.s2) : q ∣ x.M2 :=
  dvd_primeProduct_of_mem hq

theorem pivot_monic (x : BinSetup D R P m ell) : P.Monic :=
  monic_of_mem_irredSuppK x.pivotMem

theorem pivot_irreducible (x : BinSetup D R P m ell) : Irreducible P :=
  irreducible_of_mem_irredSuppK x.pivotMem

theorem pivot_sqfreePart (x : BinSetup D R P m ell) :
    P ∈ irredSuppK (sqfreePartK (oddModulus D)) :=
  mem_irredSuppK_sqfreePartK.2 ⟨x.pivotMem,x.pivotSimple⟩

theorem M1_pivot_coprime (x : BinSetup D R P m ell) : IsCoprime x.M1 P :=
  (x.pivot_irreducible.coprime_iff_not_dvd.2
    (not_dvd_primeProduct x.subset1 x.pivotMem
      (fun h => x.pivotNotMem (mem_union_left _ (mem_union_left _ h))))).symm

theorem M2_pivot_coprime (x : BinSetup D R P m ell) : IsCoprime x.M2 P :=
  (x.pivot_irreducible.coprime_iff_not_dvd.2
    (not_dvd_primeProduct x.subset2 x.pivotMem
      (fun h => x.pivotNotMem (mem_union_left _ (mem_union_right _ h))))).symm

theorem M1_pivot_not_dvd (x : BinSetup D R P m ell) : ¬ P ∣ x.M1 :=
  x.pivot_irreducible.coprime_iff_not_dvd.1 x.M1_pivot_coprime.symm

theorem M2_pivot_not_dvd (x : BinSetup D R P m ell) : ¬ P ∣ x.M2 :=
  x.pivot_irreducible.coprime_iff_not_dvd.1 x.M2_pivot_coprime.symm

theorem M1_degree_slack (x : BinSetup D R P m ell) (hell : 0 < ell) :
    x.M1.natDegree + ell ≤ m := by
  have h := x.width1
  change ell ≤ m - x.M1.natDegree at h
  omega

theorem M2_degree_slack (x : BinSetup D R P m ell) (hell : 0 < ell) :
    x.M2.natDegree + ell ≤ m := by
  have h := x.width2
  change ell ≤ m - x.M2.natDegree at h
  omega

theorem pivot_scaled_inputs (x : BinSetup D R P m ell)
    {A M S Q c : K[X]} (hD : D ≠ 0) (hAM : A*M = S^2*Q)
    (hPAM : ¬ P ∣ A*M) (hPc : ¬ P ∣ c) :
    (¬P ∣ (Polynomial.C D.leadingCoeff⁻¹*S)*Q*R) ∧
    (¬P ∣ Q) ∧ (¬P ∣ Polynomial.C D.leadingCoeff⁻¹*c) := by
  have hp := x.pivot_irreducible.prime
  have hU : IsUnit (Polynomial.C D.leadingCoeff⁻¹ : K[X]) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hD)))
  have hps : ¬P ∣ S := fun hd => hPAM (hAM.symm ▸
    (dvd_mul_of_dvd_left (hd.trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))) Q))
  have hpq : ¬P ∣ Q := fun hd => hPAM (hAM.symm ▸ dvd_mul_of_dvd_right hd (S^2))
  have hpu : ¬P ∣ Polynomial.C D.leadingCoeff⁻¹ :=
    fun h => hp.not_isUnit (isUnit_of_dvd_unit h hU)
  have hm : ¬P ∣ (Polynomial.C D.leadingCoeff⁻¹*S)*Q*R := by
    simp only [hp.dvd_mul,not_or]
    exact ⟨⟨⟨hpu,hps⟩,hpq⟩,x.pivotUnfrozen⟩
  exact ⟨hm,hpq,fun h => (hp.dvd_mul.mp h).elim hpu hPc⟩

variable [Fintype K] [CharP K 2]



theorem pivot_dLocal_ne_zero (x : BinSetup D R P m ell) [Fact (Irreducible P)]
    (hD : D ≠ 0) : dLocalK P (oddModulus D) ≠ 0 := by
  have hM := (oddModulus_monic hD).ne_zero
  have hp := (mem_irredSuppK_iff hM).1 x.pivotMem
  apply dLocalK_ne_zero hp.2.2
  intro h
  have h₂ := (pow_dvd_iff_multK_le x.pivot_monic x.pivot_irreducible.prime hM 2).1 h
  rw [x.pivotSimple] at h₂
  omega

/-- Pull back divisibility by a bin modulus to the additive directions. -/
def binDirections {V : Type*} [AddCommGroup V] (L : V →+ K[X])
    (M : K[X]) : AddSubgroup V where
  carrier := {z | M ∣ L z}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => by simpa only [Set.mem_ofPred_eq,map_add] using dvd_add hx hy
  neg_mem' := fun {x} hx => by simpa only [Set.mem_ofPred_eq,map_neg] using dvd_neg.mpr hx

omit [Fintype K] [CharP K 2] in
theorem M1_direction_dvd {V : Type*} [AddCommGroup V] (x : BinSetup D R P m ell)
    (L : V →+ K[X]) (z : binDirections L x.M1) (p : K[X]) (hp : p ∈ x.s1) :
    p ∣ L z.val := (x.M1_dvd hp).trans z.property

omit [Fintype K] [CharP K 2] in
theorem M2_direction_dvd {V : Type*} [AddCommGroup V] (x : BinSetup D R P m ell)
    (L : V →+ K[X]) (z : binDirections L x.M2) (p : K[X]) (hp : p ∈ x.s2) :
    p ∣ L z.val := (x.M2_dvd hp).trans z.property

/-- Actual first VdC bin, with the local mask and arithmetic phase. -/
noncomputable def actualBin1 {V : Type*} [AddCommGroup V] (x : BinSetup D R P m ell)
    (L : V →+ K[X]) (S Q B F U : K[X]) {d : ℕ} (c : Fin d → K[X]) :
    Part41a.Bin V :=
  Part51VdC.actualLinearizedBin L (binDirections L x.M1) S Q B F U R c x.s1
    (fun p => ∏ q ∈ (irredSuppK (oddModulus D)).erase p, crtFactor2K (oddModulus D) q)
    (fun _ hp => ⟨monic_of_mem_irredSuppK (x.subset1 hp),irreducible_of_mem_irredSuppK (x.subset1 hp)⟩)
    (x.M1_direction_dvd L)

/-- Actual second VdC bin. -/
noncomputable def actualBin2 {V : Type*} [AddCommGroup V] (x : BinSetup D R P m ell)
    (L : V →+ K[X]) (S Q B F U : K[X]) {d : ℕ} (c : Fin d → K[X]) :
    Part41a.Bin V :=
  Part51VdC.actualLinearizedBin L (binDirections L x.M2) S Q B F U R c x.s2
    (fun p => ∏ q ∈ (irredSuppK (oddModulus D)).erase p, crtFactor2K (oddModulus D) q)
    (fun _ hp => ⟨monic_of_mem_irredSuppK (x.subset2 hp),irreducible_of_mem_irredSuppK (x.subset2 hp)⟩)
    (x.M2_direction_dvd L)

end BinSetup

/-- Turn the partition of the largest-prime construction into actual
    direction moduli. The cutoff is 2ell so one ell can be spent shortening
    the live sub-box and one remains for the pivot and the direction widths. -/
theorem exists_bin_setup {A M g D c : K[X]} {mBase mLive ell H : ℕ}
    (hAM : A*M ≠ 0) (hc : c ≠ 0) (hg : g ∣ A*M) (hD : D ≠ 0)
    (hlarge : ∃ P ∈ irredSuppK D, 2*ell < P.natDegree)
    (hsmall : ∀ P ∈ irredSuppK D,
      P.natDegree + 2*ell + (2+4*(A*M).natDegree+2*H) ≤ mBase)
    (hL : max (max 1 (A*M).natDegree) (max c.natDegree H) ≤ 2*ell)
    (hH : (sqfullPartK D).natDegree ≤ H)
    (hbudget : 2*D.natDegree ≤ 3*(mBase-2*ell-(2+4*(A*M).natDegree+2*H)))
    (hLive : mBase ≤ mLive + (freezeModulus A M g D).natDegree + ell) :
    ∃ P : K[X], Nonempty (BinSetup (g*D) (freezeModulus A M g D) P mLive ell) ∧
      (¬ P ∣ A*M) ∧ (¬ P ∣ c) := by
  let R := freezeModulus A M g D
  let C := oddModulus (g*D)
  let cap := mBase-R.natDegree-2*ell
  have hg0 : g ≠ 0 := fun h => hAM (by simpa [h] using hg)
  have hgd := mul_ne_zero hg0 hD
  obtain ⟨P,hP,hPl,hPcap,hPs,hPf,hPA,hPc,a,b,hab,hu,hacap,hbcap⟩ :=
    exists_actual_pivot_bins hAM hc hg hD hlarge hsmall hL hH hbudget
  have he : C = normalize (g*D) := oddModulus_eq_normalize hgd
  change P ∈ irredSuppK (normalize (g*D)) at hP
  rw [← he] at hP hPs hu
  change P.natDegree ≤ cap at hPcap
  have hpc : 0 < P.natDegree := (irreducible_of_mem_irredSuppK hP).natDegree_pos
  have hsum : cap+ell ≤ mLive := by dsimp [cap,R] at *; omega
  let s0 := (irredSuppK C).filter (fun p => p ∣ R)
  have hs0 : s0 ⊆ irredSuppK C := fun _ h => (mem_filter.mp h).1
  have hsab (p : K[X]) (hp : p ∈ a ∪ b) : p ≠ P ∧ p ∈ irredSuppK C ∧ ¬ p ∣ R := by
    rw [hu] at hp
    have H1 := mem_filter.mp hp
    exact ⟨(mem_erase.mp H1.1).1,(mem_erase.mp H1.1).2,H1.2⟩
  have hs1 : a ⊆ irredSuppK C := fun p h => (hsab p (mem_union_left _ h)).2.1
  have hs2 : b ⊆ irredSuppK C := fun p h => (hsab p (mem_union_right _ h)).2.1
  have hsimple (p : K[X]) (hp : p ∈ a ∪ b) : multK C p = 1 := by
    have h := hsab p hp
    have hp' : p ∈ irredSuppK (g*D) := by
      simpa only [he,irredSuppK_normalize_eq hgd] using h.2.1
    rw [he,multK_normalize_eq hgd (monic_of_mem_irredSuppK hp') (prime_of_mem_irredSuppK hp')]
    exact (unfrozen_prime_simple hAM hg hD hp' h.2.2).2
  have hfreeze (p : K[X]) (hp : p ∈ s0) : (crtFactor2K C p)^2 ∣ R := by
    have hp' : p ∈ irredSuppK (g*D) := by
      have hh := hs0 hp
      simpa only [he,irredSuppK_normalize_eq hgd] using hh
    unfold crtFactor2K
    rw [he,multK_normalize_eq hgd (monic_of_mem_irredSuppK hp') (prime_of_mem_irredSuppK hp'),
      ← pow_mul,mul_comm (multK (g*D) p) 2]
    exact freezeModulus_full_prime_power hAM hg hD hp' (mem_filter.mp hp).2
  have hdis : Disjoint (a ∪ b) s0 := by
    rw [Finset.disjoint_left]
    intro p hp h0
    exact (hsab p hp).2.2 (mem_filter.mp h0).2
  have hpn : P ∉ (a ∪ b) ∪ s0 := by
    intro hp
    rcases mem_union.mp hp with hp | hp
    · exact (hsab P hp).1 rfl
    · exact hPf (mem_filter.mp hp).2
  have hcover : irredSuppK C = insert P ((a ∪ b) ∪ s0) := by
    ext p
    constructor
    · intro hp
      by_cases hEq : p = P
      · subst p; exact mem_insert_self _ _
      by_cases hPr : p ∣ R
      · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hp,hPr⟩))
      · apply mem_insert_of_mem (mem_union_left _ ?_)
        rw [hu]
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hEq,hp⟩,hPr⟩
    · intro hp
      rcases mem_insert.mp hp with hEq | hp
      · subst p; exact hP
      rcases mem_union.mp hp with hp | hp
      · exact (hsab p hp).2.1
      · exact hs0 hp
  have hw1 : ell ≤ mLive - (primeProduct a).natDegree := by
    rw [primeProduct_degree hs1]; omega
  have hw2 : ell ≤ mLive - (primeProduct b).natDegree := by
    rw [primeProduct_degree hs2]; omega
  refine ⟨P,⟨⟨s0,a,b,hs0,hs1,hs2,(fun p h => hsimple p (mem_union_left _ h)),
    (fun p h => hsimple p (mem_union_right _ h)),hfreeze,hab,hdis,hpn,hcover,
    hw1,hw2,hP,hPs,by omega,by omega,hPf⟩⟩,hPA,hPc⟩

end SuperPolyChar2.Part51BinSetup
