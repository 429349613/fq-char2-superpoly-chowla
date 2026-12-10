import SuperPolyChar2.Part47eArithmeticInputs
import SuperPolyChar2.Part33aSelberg1DApModQ

/-! # Unit counts for products of squares of distinct prime moduli -/

namespace SuperPolyChar2.Part46l5

open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part33a Part47e
open scoped Classical
variable {K : Type*} [Field K]

/-- An invertible residue is exactly a polynomial admitting a Bézout
identity with the modulus, including the unit-modulus case. -/
theorem unit_mk_iff (M a : K[X]) : IsUnit (AdjoinRoot.mk M a) ↔ IsCoprime a M := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨b,rfl⟩ := AdjoinRoot.mk_surjective u
    have eq : AdjoinRoot.mk M (a*b) = AdjoinRoot.mk M 1 := by simpa using hu
    obtain ⟨z,hz⟩ := AdjoinRoot.mk_eq_mk.mp eq
    exact ⟨b,-z, by linear_combination hz⟩
  · rintro ⟨b,z,hz⟩
    refine ⟨AdjoinRoot.mk M b,?_⟩
    have eq := congrArg (AdjoinRoot.mk M) hz
    simpa [mul_comm] using eq

private theorem same_mk {M : K[X]} (a : K[X]) :
    AdjoinRoot.mk M (a %ₘ M) = AdjoinRoot.mk M a :=
  AdjoinRoot.mk_eq_mk.mpr (by simpa only [←neg_sub a (a%ₘM),dvd_neg] using dvd_sub_modByMonic_K a M)

private noncomputable def representatives {M : K[X]} (hm : M.Monic) :
    degreeLT K M.natDegree ≃ AdjoinRoot M := Equiv.ofBijective (fun a => AdjoinRoot.mk M a.1) (by
  constructor
  · intro a b he
    apply Subtype.ext
    simpa only [AdjoinRoot.modByMonicHom_mk,modByMonic_eq_self_of_mem_degreeLTK hm a.2,
      modByMonic_eq_self_of_mem_degreeLTK hm b.2] using congrArg (AdjoinRoot.modByMonicHom hm) he
  · intro z
    obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective z
    exact ⟨⟨a%ₘM, modByMonic_mem_degreeLTK hm a⟩, same_mk a⟩)

private noncomputable def unitsSubtype (R : Type*) [Monoid R] : Rˣ ≃ {x : R // IsUnit x} where
  toFun u := ⟨u,u.isUnit⟩
  invFun x := x.2.unit
  left_inv u := Units.ext u.isUnit.unit_spec
  right_inv x := Subtype.ext x.2.unit_spec

variable [Fintype K]
attribute [local instance] fintypeDegreeLTK

theorem residue_unit_count_eq_card_units {M : K[X]} (hm : M.Monic) :
    residueUnitCount M = Nat.card (AdjoinRoot M)ˣ := by
  classical
  let e := Equiv.subtypeEquiv (representatives hm)
    (fun a : degreeLT K M.natDegree => (unit_mk_iff M a.1).symm)
  rw [residueUnitCount,←Fintype.card_subtype,←Nat.card_eq_fintype_card]
  exact Nat.card_congr (e.trans (unitsSubtype (AdjoinRoot M)).symm)

theorem residue_unit_mul {A B : K[X]} (ha : A.Monic) (hb : B.Monic) (hab : IsCoprime A B) :
    residueUnitCount (A*B) = residueUnitCount A * residueUnitCount B := by
  classical
  let c := crtEquivDegreeLTK ha hb hab
  have congr (a m : K[X]) : IsCoprime a m ↔ IsCoprime (a%ₘm) m := by
    rw [←unit_mk_iff, ←unit_mk_iff, same_mk]
  have iff' (u : degreeLT K (A*B).natDegree) :
      IsCoprime u.1 (A*B) ↔ IsCoprime (c u).1.1 A ∧ IsCoprime (c u).2.1 B :=
    IsCoprime.mul_right_iff.trans (and_congr (congr _ _) (congr _ _))
  let equiv := (Equiv.subtypeEquiv c iff').trans
    (Equiv.subtypeProdEquivProd (p:=fun x : degreeLT K A.natDegree => IsCoprime x.1 A)
      (q:=fun y : degreeLT K B.natDegree => IsCoprime y.1 B))
  have H := Fintype.card_congr equiv
  simpa only [Fintype.card_prod, Fintype.card_subtype, residueUnitCount] using H

theorem residue_unit_prime_square {P : K[X]} (hm : P.Monic) (hi : Irreducible P) :
    residueUnitCount (P^2) = qK K^P.natDegree * (qK K^P.natDegree-1) := by
  classical
  let d := P.natDegree
  let N := (P^2).natDegree
  have dn : N=2*d := by dsimp [N,d];rw [natDegree_pow]
  have cop (a : degreeLT K N) : IsCoprime a.1 (P^2) ↔ ¬P∣a.1 := by
    rw [IsCoprime.pow_right_iff (by decide : 0<2),isCoprime_comm]
    exact hi.coprime_iff_not_dvd
  have split := Finset.card_filter_add_card_filter_not (s:=univ) (fun a : degreeLT K N => P∣a.1)
  have powcount := card_degreeLTK_ap_dvd (K:=K) (N:=N) (Q:=1) (C:=0) hm isCoprime_one_left
    (by omega : d≤N)
  simp only [one_mul,add_zero] at powcount
  rw [show N-P.natDegree=d by change N-d=d; omega] at powcount
  have pp : (univ.filter (fun a : degreeLT K N => IsCoprime a.1 (P^2))) =
      univ.filter (fun a => ¬P∣a.1) := by ext a; simp only [mem_filter,mem_univ,true_and,cop]
  change (univ.filter (fun a : degreeLT K N => IsCoprime a.1 (P^2))).card = _
  rw [pp]
  have total : (univ : Finset (degreeLT K N)).card = qK K^d*qK K^d := by
    rw [card_univ,card_degreeLTK,dn,two_mul,pow_add]
  rw [powcount,total] at split
  rw [Nat.mul_sub_one]; change _ = qK K ^ d*qK K ^ d-qK K^d; omega

/-- Multiplicativity and the one-prime count for the reduced residue system
used by the arithmetic progression estimates. -/
theorem residue_unit_count_squares (S : Finset K[X])
    (pr : ∀ p∈S, p.Monic ∧ Irreducible p) :
    residueUnitCount (∏ p∈S, p^2) =
      ∏ p∈S, (qK K^p.natDegree)*(qK K^p.natDegree-1) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty,residueUnitCount]
    rw [Finset.filter_true_of_mem (fun _ _ => isCoprime_one_right),card_univ,card_degreeLTK,natDegree_one,pow_zero]
  | @insert p S hnot ih =>
    have hP := pr p (mem_insert_self ..)
    have hS : ∀ q∈S, q.Monic ∧ Irreducible q := fun q hq => pr q (mem_insert_of_mem hq)
    have cop : IsCoprime (p^2) (∏ q∈S,q^2) := IsCoprime.prod_right (fun q hq =>
      IsCoprime.pow_right (IsCoprime.pow_left (hP.2.coprime_iff_not_dvd.mpr (by
        intro hdv
        have he := monic_prime_dvd_prime_eq hP.1 (hS q hq).1 hP.2.prime (hS q hq).2.prime hdv
        exact hnot (he ▸ hq)))))
    rw [prod_insert hnot, prod_insert hnot, residue_unit_mul (hP.1.pow 2)
      (monic_prod_of_monic _ _ (fun q hq => (hS q hq).1.pow 2)) cop,
      residue_unit_prime_square hP.1 hP.2, ih hS]

theorem adjoin_units_card_squares (S : Finset K[X]) (pr : ∀ p∈S,p.Monic ∧ Irreducible p) :
    Nat.card (AdjoinRoot (∏ p∈S,p^2))ˣ =
      ∏ p∈S, (qK K^p.natDegree)*(qK K^p.natDegree-1) := by
  rw [←residue_unit_count_eq_card_units (monic_prod_of_monic S _ (fun p hp => (pr p hp).1.pow 2))]
  exact residue_unit_count_squares S pr

end SuperPolyChar2.Part46l5
