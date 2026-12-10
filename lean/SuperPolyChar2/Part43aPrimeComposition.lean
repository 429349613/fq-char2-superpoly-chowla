import Char2Chowla.Part27a1FrobSplitAndMobiusFq
import Char2Chowla.Part18b2OddDegFiveNinthsComplete
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Minpoly.Finite

/-! # Frobenius traces and factors after Artin–Schreier substitution -/

namespace SuperPolyChar2.Part43a

open Polynomial Char2Chowla.Part27a1
open scoped Classical

local notation "𝔽" => ZMod 2
local notation "A" => Polynomial 𝔽

private theorem quadratic_trace {E : Type*} [Field E] [Fintype E] [CharP E 2] (a : E) :
    Irreducible (X^2 + X - C a : E[X]) ↔ trK a ≠ 0 := by
  let p : E[X] := X^2 + X - C a
  have hd : p.natDegree = 2 := by
    unfold p
    compute_degree!
  have hn : p ≠ 0 := by intro h; simp [h] at hd
  change Irreducible p ↔ ¬trK a = 0
  rw [Char2Chowla.Part18b2.artin_schreier_surj_ker_tr trK trK_sq trK_ne_zero a]
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    roots_eq_zero_iff_not_isRoot hn]
  simp [p, IsRoot, sub_eq_zero]

/-- The subleading coefficient detects irreducibility after Artin–Schreier substitution. -/
theorem prime_comp_iff_nextCoeff {Q : A} (hm : Q.Monic) (hi : Irreducible Q) :
    Irreducible (Q.comp (X^2 + X)) ↔ Q.nextCoeff ≠ 0 := by
  let : Fact (Irreducible Q) := ⟨hi⟩
  let :=  (AdjoinRoot.powerBasis hi.ne_zero).finite
  let : CharP (AdjoinRoot Q) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 Q hi
  let : Fintype (AdjoinRoot Q) := Fintype.ofFinite _
  have ht : trK (AdjoinRoot.root Q) = Q.nextCoeff := by
    have h := (AdjoinRoot.powerBasis hi.ne_zero).trace_gen_eq_nextCoeff_minpoly
    rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic hm, AdjoinRoot.powerBasis_gen,
      CharTwo.neg_eq] at h
    convert! h using 1
    unfold trK
    rw [show ZMod.algebra (AdjoinRoot Q) 2 = (inferInstance : Algebra 𝔽 (AdjoinRoot Q))
      from Subsingleton.elim _ _]
    rfl
  rw [irreducible_comp_iff, and_iff_right hi, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, quadratic_trace, ht]

/-- Every irreducible factor above a prime has degree at least the degree of that prime. -/
theorem prime_degree_le_comp_factor {Q P : A} (hm : Q.Monic) (hi : Irreducible Q)
    (hp : Irreducible P) (hd : P ∣ Q.comp (X^2+X)) : Q.natDegree ≤ P.natDegree := by
  let : Fact (Irreducible P) := ⟨hp⟩
  let := (AdjoinRoot.powerBasis hp.ne_zero).finite
  let a : AdjoinRoot P := aeval (AdjoinRoot.root P) (X^2+X : A)
  have hz : aeval a Q = 0 := by
    change aeval (aeval (AdjoinRoot.root P) (X^2+X : A)) Q = 0
    rw [← aeval_comp, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hd
  rw [minpoly.eq_of_irreducible_of_monic hi hz hm]
  exact (minpoly.natDegree_le a).trans_eq (AdjoinRoot.powerBasis hp.ne_zero).finrank

/-- At a trace-zero prime, the substitution has exactly two irreducible factors. -/
theorem prime_comp_factor_count_two {Q : A} (hm : Q.Monic) (hi : Irreducible Q)
    (htr : Q.nextCoeff = 0) :
    (UniqueFactorizationMonoid.normalizedFactors (Q.comp (X^2+X))).card = 2 := by
  classical
  let L : A := X^2 + X
  let F := Q.comp L
  let S := UniqueFactorizationMonoid.normalizedFactors F
  have hL : L.natDegree = 2 := by unfold L; compute_degree!
  have hLm : L.Monic := (monic_X.pow 2).add_of_left (by simp)
  have hFm : F.Monic := hm.comp hLm (by omega)
  have hFdeg : F.natDegree = Q.natDegree * 2 := by simp [F, natDegree_comp, hL]
  have hpos := Polynomial.natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)
  have hlo : S.card * Q.natDegree ≤ F.natDegree := by
    have hh : ∀ x ∈ S.map natDegree, Q.natDegree ≤ x := by
      intro x hx
      obtain ⟨P,hP,rfl⟩ := Multiset.mem_map.mp hx
      exact prime_degree_le_comp_factor hm hi
        (UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP)
        (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
    have hbound := Multiset.card_nsmul_le_sum hh
    rw [Multiset.card_map, nsmul_eq_mul] at hbound
    have hsum : (S.map natDegree).sum = F.natDegree := sum_natDegree_normalizedFactors F
    exact hbound.trans_eq hsum
  have hne : S.card ≠ 0 := by
    intro h
    rw [h, zero_mul] at hlo
    have hz := Multiset.card_eq_zero.mp h
    have hs : (S.map natDegree).sum = F.natDegree := sum_natDegree_normalizedFactors F
    simp [hz] at hs
    omega
  have hno : S.card ≠ 1 := by
    intro h
    obtain ⟨P,hP⟩ := Multiset.card_eq_one.mp h
    have hp : P ∈ S := by simp [hP]
    have hir := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hp
    have hf : Associated S.prod F := UniqueFactorizationMonoid.prod_normalizedFactors hFm.ne_zero
    simp [hP] at hf
    have hbad : ¬Irreducible F := by
      change ¬Irreducible (Q.comp (X^2+X))
      simp [prime_comp_iff_nextCoeff hm hi, htr]
    exact hbad (hf.irreducible_iff.mp hir)
  change S.card = 2
  have hle : S.card ≤ 2 := by
    exact Nat.le_of_mul_le_mul_right (by simpa [hFdeg, Nat.mul_comm Q.natDegree 2] using hlo) hpos
  omega

end SuperPolyChar2.Part43a
