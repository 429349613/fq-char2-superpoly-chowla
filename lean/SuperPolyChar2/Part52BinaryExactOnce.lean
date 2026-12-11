import SuperPolyChar2.Part46l4FourierAP
import SuperPolyChar2.Part48eTotientCofactors
import Mathlib.Tactic.FinCases
import Mathlib.Data.ZMod.Basic

/-! # The fixed square-modulus class for exact valuation one -/
namespace SuperPolyChar2.Part52BinaryExactOnce

open Polynomial Filter
open scoped Classical Topology
abbrev F := ZMod 2

private theorem eq_one_of_ne_zero {x : F} (hx : x≠0) : x=1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl

/-- At a binary linear place, the shifted polynomial has exact valuation
one precisely in the indicated class modulo the square of that place. -/
theorem exact_once_iff (P h : F[X]) (a : F) :
    let L := X-C a
    (L∣P+h ∧ ¬ L^2∣P+h) ↔ L^2∣P-(-h+L) := by
  dsimp only
  let L : F[X] := X-C a
  have lm : L.Monic := monic_X_sub_C a
  change (L∣P+h ∧ ¬ L^2∣P+h) ↔ L^2∣P-(-h+L)
  have E : P-(-h+L)=P+h-L := by ring
  rw [E]
  constructor
  · rintro ⟨⟨Q,hQ⟩, nonsq⟩
    have hL : ¬ L∣Q := by
      intro d
      apply nonsq
      rw [hQ,pow_two]
      exact mul_dvd_mul_left L d
    have q0 : Q.eval a ≠ 0 := fun e => hL (dvd_iff_isRoot.mpr e)
    have q1 := eq_one_of_ne_zero q0
    have qd : L ∣ Q-1 := by
      apply dvd_iff_isRoot.mpr
      simp [IsRoot,q1]
    rw [hQ,←mul_sub_one,pow_two]
    exact mul_dvd_mul_left L qd
  · intro hd
    have d : L ∣ P+h := by
      have hh := dvd_add ((dvd_pow_self L (by decide : 2≠0)).trans hd) (dvd_refl L)
      rwa [sub_add_cancel] at hh
    refine ⟨d,fun bad => ?_⟩
    have Lbad : L^2∣L := by
      have H := dvd_sub bad hd
      rwa [sub_sub_cancel] at H
    have bound := natDegree_le_of_dvd Lbad lm.ne_zero
    rw [lm.natDegree_pow] at bound
    have ln : L.natDegree=1 := natDegree_X_sub_C a
    omega

/-- The exact-once class is reduced when the shift is nonzero at
the forced binary place. -/
theorem exact_once_reduced (h : F[X]) (a : F) (ha : h.eval a=1) :
    IsCoprime (-h+(X-C a)) ((X-C a)^2) := by
  have lin : Irreducible (X-C a : F[X]) := irreducible_X_sub_C a
  have hnot : ¬ (X-C a)∣-h+(X-C a) := by
    intro hd
    have H : (-h+(X-C a)).eval a=0 := dvd_iff_isRoot.mp hd
    simp [ha] at H
  exact ((lin.coprime_iff_not_dvd.mpr hnot).symm).pow_right

/-- Exact valuation one already has a positive density on the prime
layer before any growing roughness condition is imposed. -/
theorem exact_once_prime_density (h : F[X]) (a : F) (ha : h.eval a=1) :
    Tendsto (fun n => Part46k.primeMass F n (fun P =>
      (X-C a)∣P+h ∧ ¬ (X-C a)^2∣P+h)) atTop
      (𝓝 ((Nat.card (AdjoinRoot ((X-C a)^2 : F[X]))ˣ:ℝ)⁻¹)) := by
  have H := Part46l4.reduced_prime_class ((monic_X_sub_C a).pow 2) (exact_once_reduced h a ha)
  simpa only [show ∀ P : F[X], ((X-C a)∣P+h ∧ ¬ (X-C a)^2∣P+h) ↔
      (X-C a)^2∣P-(-h+(X-C a)) from fun P => exact_once_iff P h a] using H

private theorem crt_differences {R : Type*} [CommRing R] (M N A B u v : R)
    (e : M*u+N*v=1) :
    (M*u*B+N*v*A)-A=M*(u*(B-A)) ∧
    (M*u*B+N*v*A)-B=N*(v*(A-B)) := by
  constructor
  · linear_combination A*e
  · linear_combination B*e

set_option maxHeartbeats 800000 in
/-- Independent exact-once constraints at two distinct binary linear
places combine into one reduced class. This does not yet impose a
growing roughness cutoff. -/
theorem two_place_class (h : F[X]) (a b : F) (ab : a≠b)
    (ha : h.eval a=1) (hb : h.eval b=1) :
    ∃ r : F[X], IsCoprime r ((X-C a)^2*(X-C b)^2) ∧
      ∀ P : F[X],
        (((X-C a)∣P+h ∧ ¬ (X-C a)^2∣P+h) ∧
         ((X-C b)∣P+h ∧ ¬ (X-C b)^2∣P+h)) ↔
        (X-C a)^2*(X-C b)^2∣P-r := by
  let M : F[X] := (X-C a)^2
  let N : F[X] := (X-C b)^2
  let A : F[X] := -h+(X-C a)
  let B : F[X] := -h+(X-C b)
  have cop : IsCoprime M N := by
    have H : IsCoprime (X-C a : F[X]) (X-C b) := by
      apply (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr
      intro hd
      have e : (X-C b : F[X]).eval a=0 := dvd_iff_isRoot.mp hd
      exact ab (sub_eq_zero.mp (by simpa only [eval_sub,eval_X,eval_C] using e))
    exact H.pow_left.pow_right
  have cop' := cop
  obtain ⟨u,v,e⟩ := cop'
  let r := M*u*B + N*v*A
  have E : M*u+N*v=1 := by simpa only [mul_comm M u,mul_comm N v] using e
  have erM : r-A=M*(u*(B-A)) := (crt_differences M N A B u v E).1
  have erN : r-B=N*(v*(A-B)) := (crt_differences M N A B u v E).2
  have dM : M∣r-A := ⟨_,erM⟩
  have dN : N∣r-B := ⟨_,erN⟩
  have shift (C T : F[X]) (hr : T∣r-C) (P : F[X]) : (T∣P-C) ↔ (T∣P-r) := by
    constructor
    · intro H
      rw [show P-r=(P-C)-(r-C) by abel]
      exact dvd_sub H hr
    · intro H
      rw [show P-C=(P-r)+(r-C) by abel]
      exact dvd_add H hr
  have cop_of_dvd_sub {C T : F[X]} (hc : IsCoprime C T) (hd : T∣r-C) :
      IsCoprime r T := by
    obtain ⟨k,hk⟩ := hd
    have er : r=C+T*k := (sub_eq_iff_eq_add.mp hk).trans (add_comm _ _)
    rw [er]
    exact hc.add_mul_left_left k
  refine ⟨r,IsCoprime.mul_right
    (cop_of_dvd_sub (exact_once_reduced h a ha) dM)
    (cop_of_dvd_sub (exact_once_reduced h b hb) dN),?_⟩
  intro P
  have ha' := exact_once_iff P h a
  have hb' := exact_once_iff P h b
  dsimp only at ha' hb'
  rw [ha',hb']
  change (M∣P-A) ∧ (N∣P-B) ↔ M*N∣P-r
  rw [shift A M dM P,shift B N dN P]
  exact ⟨fun H => cop.mul_dvd H.1 H.2,
    fun H => ⟨(dvd_mul_right _ _).trans H,(dvd_mul_left _ _).trans H⟩⟩

theorem two_place_prime_density (h : F[X]) (a b : F) (ab : a≠b)
    (ha : h.eval a=1) (hb : h.eval b=1) :
    Tendsto (fun n => Part46k.primeMass F n (fun P =>
      (((X-C a)∣P+h ∧ ¬ (X-C a)^2∣P+h) ∧
       ((X-C b)∣P+h ∧ ¬ (X-C b)^2∣P+h)))) atTop
      (𝓝 ((Nat.card (AdjoinRoot ((X-C a)^2*(X-C b)^2 : F[X]))ˣ:ℝ)⁻¹)) := by
  obtain ⟨r,hr,e⟩ := two_place_class h a b ab ha hb
  simpa only [e] using Part46l4.reduced_prime_class
    (((monic_X_sub_C a).pow 2).mul ((monic_X_sub_C b).pow 2)) hr

theorem one_place_totient (a : F) :
    Part47e.residueUnitCount ((X-C a)^2 : F[X]) = 2 := by
  rw [Part48e.totient_prime_power (monic_X_sub_C a) (irreducible_X_sub_C a) (by decide : 0<2),
    natDegree_X_sub_C]
  change (Fintype.card (ZMod 2))^(2*1)-(Fintype.card (ZMod 2))^(2*1-1)=2
  rw [ZMod.card]
  decide

theorem two_place_totient (a b : F) (ab : a≠b) :
    Part47e.residueUnitCount ((X-C a)^2*(X-C b)^2 : F[X]) = 4 := by
  have H : IsCoprime (X-C a : F[X]) (X-C b) := by
    apply (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr
    intro hd
    have e : (X-C b : F[X]).eval a=0 := dvd_iff_isRoot.mp hd
    exact ab (sub_eq_zero.mp (by simpa only [eval_sub,eval_X,eval_C] using e))
  have hh : IsCoprime ((X-C a)^2 : F[X]) ((X-C b)^2) := H.pow_left.pow_right
  rw [Part46l5.residue_unit_mul ((monic_X_sub_C a).pow 2)
    ((monic_X_sub_C b).pow 2) hh,one_place_totient,one_place_totient]

end SuperPolyChar2.Part52BinaryExactOnce
#print axioms SuperPolyChar2.Part52BinaryExactOnce.exact_once_prime_density

#print axioms SuperPolyChar2.Part52BinaryExactOnce.two_place_class

#print axioms SuperPolyChar2.Part52BinaryExactOnce.two_place_prime_density

#print axioms SuperPolyChar2.Part52BinaryExactOnce.two_place_totient
