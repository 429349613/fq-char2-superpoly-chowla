import SuperPolyChar2.Part46kSquarefreePrimeDensity
import SuperPolyChar2.Part46l5ResidueCounts
import SuperPolyChar2.Part46l4KornblumCharacter
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Fourier inversion for prime polynomials in a fixed reduced residue class -/

namespace SuperPolyChar2.Part46l4

open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part47c
open scoped Classical Topology
variable {K : Type*} [Field K]

/-- The canonical residue is a unit precisely on the reduced residue classes. -/
theorem unit_mk_iff (m f : K[X]) : IsUnit (AdjoinRoot.mk m f) ↔ IsCoprime f m := by
  constructor
  · intro hu
    obtain ⟨x,hx⟩ := isUnit_iff_dvd_one.mp hu
    obtain ⟨b,hb⟩ := AdjoinRoot.mk_surjective x
    have hm : AdjoinRoot.mk m (f*b) = AdjoinRoot.mk m 1 := by
      rw [map_mul,hb,map_one,hx]
    obtain ⟨v,hv⟩ := AdjoinRoot.mk_eq_mk.mp hm
    exact ⟨b,-v,by linear_combination hv⟩
  · rintro ⟨b,v,hv⟩
    have he := congrArg (AdjoinRoot.mk m) hv
    simp only [map_add,map_mul,AdjoinRoot.mk_self,mul_zero,add_zero,map_one] at he
    exact isUnit_iff_dvd_one.mpr ⟨AdjoinRoot.mk m b,by rw [mul_comm];exact he.symm⟩

/-- A finite character of the quotient ring gives a polynomial character of
the kind used by the Euler product, with its zero extension on nonunits. -/
noncomputable def liftCharacter (m : K[X]) [Fintype (AdjoinRoot m)]
    (χ : MulChar (AdjoinRoot m) ℂ) : PolynomialCharacter m where
  value := χ.toMonoidHom.comp (AdjoinRoot.mk m).toMonoidHom
  periodic f g hd := congrArg χ (AdjoinRoot.mk_eq_mk.mpr hd)
  norm_eq f := by
    classical
    change ‖χ (AdjoinRoot.mk m f)‖ = _
    by_cases hu : IsCoprime f m
    · rw [ite_eq_left hu]
      obtain ⟨u,h⟩ := (unit_mk_iff m f).mpr hu
      rw [← h]
      exact Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u)
    · rw [ite_eq_right hu,χ.map_nonunit ((unit_mk_iff m f).not.mpr hu),norm_zero]

theorem lifted_nonprincipal {m : K[X]} [Fintype (AdjoinRoot m)]
    {χ : MulChar (AdjoinRoot m) ℂ} (hχ : χ≠1) : ¬(liftCharacter m χ).IsPrincipal := by
  intro H
  apply hχ (MulChar.eq_one_iff.mpr ?_)
  intro u
  obtain ⟨f,hf⟩ := AdjoinRoot.mk_surjective (u : AdjoinRoot m)
  rw [← hf]
  exact H f ((unit_mk_iff m f).mp (hf ▸ u.isUnit))

theorem orthogonal {R : Type*} [CommMonoid R] [Fintype R] [Fintype (MulChar R ℂ)]
    (a : R) : (∑ χ : MulChar R ℂ, χ a) = if a=1 then (Nat.card Rˣ : ℂ) else 0 := by
  classical
  let : NeZero (Monoid.exponent Rˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  by_cases ha : a=1
  · subst a
    simp only [ite_true,map_one,sum_const,card_univ,nsmul_eq_mul,mul_one,←Nat.card_eq_fintype_card]
    exact_mod_cast MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity R ℂ
  · rw [ite_eq_right ha]
    obtain ⟨χ,hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity R ℂ ha
    refine eq_zero_of_mul_eq_self_left hχ ?_
    simp only [mul_sum, ←MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun _ => rfl

variable [Fintype K] [CharP K 2]

/-- Finite coordinate model of the actual quotient ring for a monic modulus. -/
@[instance_reducible] noncomputable def residueFintype {m : K[X]} (hm : m.Monic) : Fintype (AdjoinRoot m) :=
  Fintype.ofEquiv (Fin m.natDegree → K) (AdjoinRoot.powerBasisAux' hm).equivFun.toEquiv.symm

private theorem principal_average {m : K[X]} (hm : m.Monic)
    [Fintype (AdjoinRoot m)] :
    ∀ᶠ n : ℕ in atTop, (∑ P ∈ monicIrredFinsetK K n,
      (1 : MulChar (AdjoinRoot m) ℂ) (AdjoinRoot.mk m P))/(Iq K n:ℂ) = 1 := by
  classical
  filter_upwards [eventually_ge_atTop (m.natDegree+1)] with n hn
  have he (P) (hp : P ∈ monicIrredFinsetK K n) :
      (1 : MulChar (AdjoinRoot m) ℂ) (AdjoinRoot.mk m P) = 1 := by
    obtain ⟨_,hir,hd⟩ := mem_monicIrredFinsetK_iff.mp hp
    have hc := hir.coprime_iff_not_dvd.mpr (fun dvd => by
      have := natDegree_le_of_dvd dvd hm.ne_zero;omega)
    exact MulChar.one_apply ((unit_mk_iff m P).mpr hc)
  rw [sum_congr rfl he]
  have pos := Iq_lower_bound (K:=K) (show 1≤n by omega)
  have hq : 0 < qK K ^ n := pow_pos (Fintype.card_pos (α:=K)) n
  have hi : Iq K n ≠ 0 := by intro hz; rw [hz,mul_zero,mul_zero] at pos;exact (by omega : False)
  simp only [sum_const,nsmul_eq_mul,mul_one]
  change ((Iq K n:ℕ):ℂ)/(Iq K n:ℂ)=1
  exact div_self (by exact_mod_cast hi)

omit [Fintype K] [CharP K 2] in
/-- The exact Dirichlet character expansion of a single reduced residue
class. The denominator is the cardinality of the actual quotient unit group. -/
theorem class_fourier {m a : K[X]} [Fintype (AdjoinRoot m)]
    [Fintype (MulChar (AdjoinRoot m) ℂ)] (ha : IsCoprime a m) (p : K[X]) :
    let u := ((unit_mk_iff m a).mpr ha).unit
    ∑ χ : MulChar (AdjoinRoot m) ℂ, χ (↑(u⁻¹) : AdjoinRoot m) * χ (AdjoinRoot.mk m p) =
      if m ∣ p-a then (Nat.card (AdjoinRoot m)ˣ : ℂ) else 0 := by
  classical
  intro u
  have hua : (u : AdjoinRoot m) = AdjoinRoot.mk m a := ((unit_mk_iff m a).mpr ha).unit_spec
  have iff : (↑(u⁻¹) : AdjoinRoot m)*AdjoinRoot.mk m p = 1 ↔ m∣p-a := by
    rw [← AdjoinRoot.mk_eq_mk, ← hua]
    constructor
    · intro h
      have h' := congrArg (fun x : AdjoinRoot m => (u : AdjoinRoot m)*x) h
      simpa [←mul_assoc] using h'
    · rintro h
      rw [h];simp
  simp_rw [← map_mul]
  rw [orthogonal,propext iff]

/-- Elementary fixed-modulus prime polynomial theorem for any reduced
class; every finite character average is supplied by the actual prime sum. -/
theorem reduced_prime_class {m a : K[X]} (hm : m.Monic) (ha : IsCoprime a m) :
    Tendsto (fun n => Part46k.primeMass K n (fun p => m ∣ p-a)) atTop
      (𝓝 ((Nat.card (AdjoinRoot m)ˣ : ℝ)⁻¹)) := by
  classical
  let :=  residueFintype hm
  let :=  Fintype.ofFinite (MulChar (AdjoinRoot m) ℂ)
  let u := ((unit_mk_iff m a).mpr ha).unit
  let w (χ : MulChar (AdjoinRoot m) ℂ) := χ (↑(u⁻¹) : AdjoinRoot m)
  let E (χ : MulChar (AdjoinRoot m) ℂ) (n : ℕ) :=
    (∑ P ∈ monicIrredFinsetK K n, χ (AdjoinRoot.mk m P))/(Iq K n:ℂ)
  let N := Nat.card (AdjoinRoot m)ˣ
  have hN : (N:ℂ)≠0 := by exact_mod_cast (Nat.card_pos (α:=(AdjoinRoot m)ˣ)).ne'
  have H (χ : MulChar (AdjoinRoot m) ℂ) :
      Tendsto (fun n => w χ * E χ n) atTop (𝓝 (if χ=1 then 1 else 0)) := by
    by_cases hχ : χ=1
    · subst χ
      rw [ite_eq_left rfl]
      have hw : w 1=1 := MulChar.one_apply (u⁻¹).isUnit
      apply tendsto_const_nhds.congr' ((principal_average hm).mono ?_)
      intro n h
      rw [hw,one_mul];exact h.symm
    · rw [ite_eq_right hχ]
      have hc := Part46l.nonprincipal_prime_mean hm (liftCharacter m χ) (lifted_nonprincipal hχ)
      have he : Tendsto (E χ) atTop (𝓝 0) := hc
      simpa only [mul_zero] using he.const_mul (w χ)
  have Hsum : Tendsto (fun n => ∑ χ, w χ * E χ n) atTop (𝓝 1) := by
    simpa using tendsto_finsetSum univ (fun χ _ => H χ)
  have exactSum (n : ℕ) : (∑ χ, w χ * E χ n) =
      (N:ℂ)*((Part46k.primeMass K n (fun p => m ∣ p-a) : ℝ):ℂ) := by
    unfold E
    simp only [←mul_div_assoc,mul_sum,← sum_div]
    rw [sum_comm]
    have hterm (P : K[X]) :
        (∑ χ, w χ * χ (AdjoinRoot.mk m P)) = if m∣P-a then (N:ℂ) else 0 := class_fourier ha P
    simp_rw [hterm]
    unfold Part46k.primeMass
    simp only [Complex.ofReal_div,Complex.ofReal_natCast,←sum_filter,sum_const,nsmul_eq_mul]
    ring
  apply Filter.tendsto_ofReal_iff.mp
  have hd := Hsum.div_const (N:ℂ)
  simp only [one_div,←Complex.ofReal_natCast,←Complex.ofReal_inv] at hd
  apply hd.congr'
  exact Eventually.of_forall fun n => by
    change (∑ χ, w χ * E χ n)/(N:ℂ) = _
    rw [exactSum,mul_div_cancel_left₀ _ hN]

/-- Fixed-modulus prime density for the simultaneous square-divisor
conditions on P+h. This theorem has no analytic hypotheses. -/
theorem fixed_prime_AP (h : K[X]) : Part46k.FixedPrimeAP K h := by
  classical
  intro S hs
  let m := ∏ Q ∈ S, Q^2
  have hm : m.Monic := Polynomial.monic_prod_of_monic _ _ fun P hp => (hs P hp).1.pow 2
  have hc : IsCoprime (-h) m := by
    apply IsCoprime.prod_right
    intro Q hQ
    have hp := hs Q hQ
    exact ((hp.2.1.coprime_iff_not_dvd.mpr hp.2.2).symm.neg_left).pow_right
  have H := reduced_prime_class hm hc
  have he : ((Nat.card (AdjoinRoot m)ˣ:ℝ)⁻¹) = ∏ Q ∈ S, Part46k.localBad K Q := by
    rw [show Nat.card (AdjoinRoot m)ˣ = _ from
      Part46l5.adjoin_units_card_squares S (fun Q hQ => ⟨(hs Q hQ).1,(hs Q hQ).2.1⟩)]
    simp only [Nat.cast_prod, ←Finset.prod_inv_distrib]
    apply prod_congr rfl
    intro Q _
    have hp : 1 ≤ qK K ^ Q.natDegree := Nat.one_le_pow _ _ (Fintype.card_pos (α:=K))
    simp [Part46k.localBad,Nat.cast_sub hp]
  rw [he] at H
  simpa only [sub_neg_eq_add] using H

end SuperPolyChar2.Part46l4
