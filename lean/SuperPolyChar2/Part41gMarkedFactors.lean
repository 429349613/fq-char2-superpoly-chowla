import SuperPolyChar2.Part41aInvariant
import SuperPolyChar2.Part41dMarkedBins
import SuperPolyChar2.Part41eFrozenRows

/-! # A marked target and the actual simple factors of a Möbius product -/
namespace SuperPolyChar2.Part41g

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b2A
open SuperPolyChar2.Part41a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The factors in a given row except for its selected marker. -/
noncomputable def unmarked (D P : K[X]) := (irredSuppK (sqfreePartK D)).erase P

private noncomputable def rowEntry (D P c U : K[X]) (j : ↥(unmarked D P)) : PrimeFactor K where
  prime := j.1
  conductor := D
  shifts := {0}
  slope := c
  offset := U
  irreducible := irreducible_of_mem_irredSuppK (Finset.mem_of_mem_erase j.2)

noncomputable def rowBin (m : ℕ) (D P c U : K[X]) : Bin (degreeLT K m) :=
  polynomialBin m (∏ p ∈ unmarked D P, p) univ (rowEntry D P c U)
    (fun j _ => Finset.dvd_prod_of_mem id j.2)

/-- Each row retains its own local factor even when another row has the same
simple prime. A common divisor between two bins causes no duplication within a row. -/
theorem rowBin_value (m : ℕ) (D P c U : K[X]) (x : degreeLT K m) :
    (rowBin m D P c U).mask x * (rowBin m D P c U).phase x =
    ∏ p ∈ unmarked D P, (chiMultiPK D {0} p (splitPairK (U+c*x.1)) : ℝ) := by
  classical
  unfold rowBin
  rw [polynomialBin_factorization]
  exact (Finset.prod_subtype (unmarked D P) (fun _ => Iff.rfl)
    (fun p : K[X] => (chiMultiPK D {0} p (splitPairK (U+c*x.1)) : ℝ))).symm

variable {k : ℕ} (i₀ : Fin k) (D P U : Fin k → K[X]) (c : K[X])
    (hirr : ∀ i, Irreducible (P i))

private noncomputable def markerEntry (i : Fin k) : PrimeFactor K :=
  ⟨P i, D i, {0}, c, U i, hirr i⟩

noncomputable def otherMarkerBin (m : ℕ) : Bin (degreeLT K m) :=
  polynomialBin m (∏ i ∈ univ.erase i₀, P i) (univ.erase i₀) (markerEntry D P U c hirr)
    (fun _ hi => Finset.dvd_prod_of_mem P hi)

private theorem withBins_list_value {G : Type*} [AddCommGroup G] (bs : List (Bin G)) (f : G → ℝ) (x : G) :
    withBins bs f x = (bs.map (fun b => b.mask x * b.phase x)).prod * f x := by
  induction bs with
  | nil => simp [withBins]
  | cons b bs ih => simp only [withBins,List.map_cons,List.prod_cons,ih]; ring

noncomputable def markedBins (m : ℕ) : List (Bin (degreeLT K m)) :=
  (List.finRange k).map (fun i => rowBin m (D i) (P i) c (U i)) ++
    [otherMarkerBin i₀ D P U c hirr m]

@[simp] theorem markedBins_length (m : ℕ) :
    (markedBins i₀ D P U c hirr m).length = k+1 := by simp [markedBins]

/-- Separation of the distinguished marker preserves the complete product of
simple local factors on every point of the polynomial box. -/
theorem markedBins_value (m : ℕ)
    (hmark : ∀ i, P i ∈ irredSuppK (sqfreePartK (D i))) (x : degreeLT K m) :
    withBins (markedBins i₀ D P U c hirr m)
      (fun y => (chiMultiPK (D i₀) {0} (P i₀) (splitPairK (U i₀+c*y.1)) : ℝ)) x =
    ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)),
      (chiMultiPK (D i) {0} p (splitPairK (U i+c*x.1)) : ℝ) := by
  classical
  let f := fun (i : Fin k) (p : K[X]) => (chiMultiPK (D i) {0} p (splitPairK (U i+c*x.1)) : ℝ)
  have hm : (otherMarkerBin i₀ D P U c hirr m).mask x *
      (otherMarkerBin i₀ D P U c hirr m).phase x = ∏ i ∈ univ.erase i₀, f i (P i) := by
    exact polynomialBin_factorization m _ (univ.erase i₀) (markerEntry D P U c hirr)
      (fun _ hi => Finset.dvd_prod_of_mem P hi) x
  rw [withBins_list_value]
  simp only [markedBins,List.map_append,List.map_map,List.map_cons,List.map_nil,List.prod_append,
    List.prod_cons,List.prod_nil,mul_one,Function.comp_def,rowBin_value,hm,← Fin.prod_univ_def]
  change ((∏ i, ∏ p ∈ unmarked (D i) (P i), f i p) *
    (∏ i ∈ univ.erase i₀, f i (P i))) * f i₀ (P i₀) = _
  rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i₀), ←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_erase_mul _ _ (hmark i)

/-- One row uses just its nonmarker bin. -/
theorem oneBin_value (m : ℕ) (D P c U : K[X]) (hmark : P ∈ irredSuppK (sqfreePartK D))
    (x : degreeLT K m) :
    withBins [rowBin m D P c U]
      (fun y => (chiMultiPK D {0} P (splitPairK (U+c*y.1)) : ℝ)) x =
      ∏ p ∈ irredSuppK (sqfreePartK D), (chiMultiPK D {0} p (splitPairK (U+c*x.1)) : ℝ) := by
  simp only [withBins]
  rw [←mul_assoc,rowBin_value]
  exact Finset.prod_erase_mul _ _ hmark

omit [Fintype K] [CharP K 2] in
/-- A row modulus has degree at most deg(D)-T, and the distinguished prime
does not divide it when all other simple factors are distinct from that prime. -/
theorem row_modulus_spec {D P Q : K[X]} (hmon : D.Monic)
    (hP : P ∈ irredSuppK (sqfreePartK D)) (hQm : Q.Monic) (hQi : Irreducible Q)
    (hexcl : Q ∉ unmarked D P) :
    let B := ∏ p ∈ unmarked D P, p
    B.Monic ∧ B.natDegree+P.natDegree ≤ D.natDegree ∧ IsCoprime B Q := by
  classical
  let S := sqfreePartK D
  have hSm := sqfreePartK_monic D
  have hm (p) (hp : p ∈ unmarked D P) := monic_of_mem_irredSuppK (Finset.mem_of_mem_erase hp)
  refine ⟨Polynomial.monic_prod_of_monic _ _ hm, ?_, ?_⟩
  · rw [Polynomial.natDegree_prod_of_monic _ _ hm]
    apply (Part41d.row_bin_budget hSm.ne_zero hP).trans
    exact Polynomial.natDegree_le_of_dvd
      (show S ∣ D from ⟨sqfullPartK D, monic_eq_sqfreePartK_mul_sqfullPartK hmon⟩) hmon.ne_zero
  · apply IsCoprime.prod_left
    intro p hp
    have hirr := irreducible_of_mem_irredSuppK (Finset.mem_of_mem_erase hp)
    apply hirr.coprime_iff_not_dvd.mpr
    intro h
    exact hexcl ((monic_prime_dvd_prime_eq (hm p hp) hQm
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hQi) h) ▸ hp)

omit [Fintype K] [CharP K 2] in
theorem other_modulus_spec {k T : ℕ} (i₀ : Fin k) (P : Fin k → K[X])
    (hmon : ∀ i, (P i).Monic) (hprime : ∀ i, Irreducible (P i))
    (hdist : Function.Injective P) (hd : ∀ i, (P i).natDegree=T) :
    let B := ∏ i ∈ univ.erase i₀, P i
    B.Monic ∧ B.natDegree = (k-1)*T ∧ IsCoprime B (P i₀) := by
  classical
  refine ⟨Polynomial.monic_prod_of_monic _ _ (fun i _ => hmon i), ?_, ?_⟩
  · rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => hmon i)]
    simp [hd, Finset.card_erase_of_mem]
  · apply IsCoprime.prod_left
    intro i hi
    apply (hprime i).coprime_iff_not_dvd.mpr
    intro h
    exact (Finset.ne_of_mem_erase hi) (hdist (monic_prime_dvd_prime_eq
      (hmon i) (hmon i₀) (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hprime i))
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hprime i₀)) h))


end SuperPolyChar2.Part41g
