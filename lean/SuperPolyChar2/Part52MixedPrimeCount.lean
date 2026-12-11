import SuperPolyChar2.Part52FixedTwistFourier
import SuperPolyChar2.Part52TwistedPrimeAggregate

/-! # Exact double Fourier expansion of mixed prime counts -/
namespace SuperPolyChar2.Part52MixedPrimeCount
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46l4 Part47k Part52TypeIICharacter Part52FixedTwistFourier
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
variable {g c : K[X]} [Fintype (AdjoinRoot g)] [Fintype (AdjoinRoot c)]
variable [Fintype (MulChar (AdjoinRoot g) ℂ)] [Fintype (MulChar (AdjoinRoot c) ℂ)]

noncomputable def mixedCount (n : ℕ) (g c a b : K[X]) : ℕ :=
  ((monicIrredFinsetK K n).filter (fun P => g∣P-a ∧ c∣P-b)).card

theorem mixedCount_expand {a b : K[X]} (ha : IsCoprime a g) (hb : IsCoprime b c) (n : ℕ) :
    (mixedCount n g c a b:ℂ) =
      ∑ ψ : MulChar (AdjoinRoot g) ℂ, ∑ χ : MulChar (AdjoinRoot c) ℂ,
        (amplitude (h := -a) (by simpa only [neg_neg] using ha) ψ *
         amplitude (h := -b) (by simpa only [neg_neg] using hb) χ) *
          (∑ P∈monicIrredFinsetK K n,
            (productCharacter (liftCharacter c χ) (liftCharacter g ψ)).value P) := by
  unfold mixedCount
  rw [←sum_boole]
  simp_rw [paired_indicator ha hb,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro ψ _
  rw [sum_comm]

omit [Fintype K] in
theorem amplitude_norm {m h : K[X]} [Fintype (AdjoinRoot m)]
    (hh : IsCoprime (-h) m) (χ : MulChar (AdjoinRoot m) ℂ) :
    ‖amplitude hh χ‖=(Nat.card (AdjoinRoot m)ˣ:ℝ)⁻¹ := by
  unfold amplitude
  rw [norm_div,Complex.norm_natCast]
  have hu : ‖χ (↑((((unit_mk_iff m (-h)).mpr hh).unit)⁻¹) : AdjoinRoot m)‖ = 1 :=
    Complex.norm_eq_one_of_mem_rootsOfUnity
      (χ.apply_mem_rootsOfUnity ((((unit_mk_iff m (-h)).mpr hh).unit)⁻¹))
  rw [hu,one_div]

omit [Fintype K] in
theorem amplitude_principal {m h : K[X]} (hh : IsCoprime (-h) m) :
    amplitude hh (1 : MulChar (AdjoinRoot m) ℂ)=(Nat.card (AdjoinRoot m)ˣ:ℂ)⁻¹ := by
  unfold amplitude
  rw [MulChar.one_apply (Units.isUnit _),one_div]

private theorem prime_reduced {n : ℕ} {m : K[X]} (mn : m.natDegree<n) (hm : m.Monic)
    {P : K[X]} (hp : P∈monicIrredFinsetK K n) :
    IsCoprime P m := by
  obtain ⟨_,hi,hd⟩ := mem_monicIrredFinsetK_iff.mp hp
  apply hi.coprime_iff_not_dvd.mpr
  intro d
  have H := natDegree_le_of_dvd d hm.ne_zero
  omega

/-- Keep the purely fixed character terms separate from the
nonprincipal variable terms. No character over the product quotient
has to be induced to a new conductor. -/
theorem mixedCount_error {a b : K[X]} (ha : IsCoprime a g) (hb : IsCoprime b c)
    (gm : g.Monic) (cm : c.Monic) {n : ℕ} (ng : g.natDegree<n) (nc : c.natDegree<n) :
    ‖(mixedCount n g c a b:ℂ)-
      (Iq K n:ℂ)/((Nat.card (AdjoinRoot g)ˣ:ℂ)*(Nat.card (AdjoinRoot c)ˣ:ℂ))‖ ≤
    ((Nat.card (AdjoinRoot g)ˣ:ℝ)⁻¹*(Nat.card (AdjoinRoot c)ˣ:ℝ)⁻¹) *
      ((∑ ψ : MulChar (AdjoinRoot g) ℂ, ∑ χ∈(univ : Finset (MulChar (AdjoinRoot c) ℂ)).erase 1,
        ‖∑ P∈monicIrredFinsetK K n, χ (AdjoinRoot.mk c P)*ψ (AdjoinRoot.mk g P)‖) +
       (∑ ψ∈(univ : Finset (MulChar (AdjoinRoot g) ℂ)).erase 1,
        ‖∑ P∈monicIrredFinsetK K n,ψ (AdjoinRoot.mk g P)‖)) := by
  classical
  let Wg := (Nat.card (AdjoinRoot g)ˣ:ℝ)⁻¹
  let Wc := (Nat.card (AdjoinRoot c)ˣ:ℝ)⁻¹
  let A := MulChar (AdjoinRoot g) ℂ
  let B := MulChar (AdjoinRoot c) ℂ
  have ga : IsCoprime (- -a) g := by simpa only [neg_neg] using ha
  have cb : IsCoprime (- -b) c := by simpa only [neg_neg] using hb
  let F (ψ : A) (χ : B) := ∑ P∈monicIrredFinsetK K n,
    χ (AdjoinRoot.mk c P)*ψ (AdjoinRoot.mk g P)
  let E (ψ : A) (χ : B) := amplitude ga ψ * amplitude cb χ * F ψ χ
  have F1 (ψ : A) : F ψ 1 = ∑ P∈monicIrredFinsetK K n,ψ (AdjoinRoot.mk g P) := by
    apply sum_congr rfl
    intro P hp
    rw [MulChar.one_apply ((unit_mk_iff _ _).mpr (prime_reduced nc cm hp)),one_mul]
  have F11 : F 1 1 = (Iq K n:ℂ) := by
    rw [F1]
    have h (P : K[X]) (hp : P∈monicIrredFinsetK K n) :
        (1:A) (AdjoinRoot.mk g P) = 1 :=
      MulChar.one_apply ((unit_mk_iff _ _).mpr (prime_reduced ng gm hp))
    rw [sum_congr rfl h]
    simp [Iq,nsmul_eq_mul]
  have E11 : E 1 1 = (Iq K n:ℂ)/
      ((Nat.card (AdjoinRoot g)ˣ:ℂ)*(Nat.card (AdjoinRoot c)ˣ:ℂ)) := by
    unfold E
    rw [F11,amplitude_principal,amplitude_principal,div_eq_mul_inv,mul_inv]
    ring
  have split : (∑ ψ : A, ∑ χ : B,E ψ χ)-E 1 1 =
      (∑ ψ : A,∑ χ∈(univ : Finset B).erase 1,E ψ χ) +
        ∑ ψ∈(univ : Finset A).erase 1,E ψ 1 := by
    have h (ψ : A) : (∑ χ : B,E ψ χ) = (∑ χ∈(univ : Finset B).erase 1,E ψ χ)+E ψ 1 :=
      (sum_erase_add _ _ (mem_univ _)).symm
    conv_lhs => lhs; arg 2; ext ψ; rw [h]
    have Hlast : (∑ ψ : A,E ψ 1) =
        (∑ ψ∈(univ : Finset A).erase 1,E ψ 1)+E 1 1 :=
      (sum_erase_add _ _ (mem_univ _)).symm
    rw [sum_add_distrib,Hlast]
    ring
  have exp : (mixedCount n g c a b:ℂ)=∑ ψ : A, ∑ χ : B,E ψ χ :=
    mixedCount_expand ha hb n
  have normE (ψ : A) (χ : B) : ‖E ψ χ‖=(Wg*Wc)*‖F ψ χ‖ := by
    simp only [E,norm_mul,amplitude_norm,Wg,Wc]
  rw [exp,←E11,split]
  have Goal : ‖(∑ ψ : A,∑ χ∈(univ : Finset B).erase 1,E ψ χ)+
      ∑ ψ∈(univ : Finset A).erase 1,E ψ 1‖ ≤
      (Wg*Wc)*((∑ ψ : A,∑ χ∈(univ : Finset B).erase 1,‖F ψ χ‖)+
        ∑ ψ∈(univ : Finset A).erase 1,‖F ψ 1‖) := by
    apply (norm_add_le ..).trans
    rw [mul_add]
    apply add_le_add
    · apply (norm_sum_le ..).trans
      rw [mul_sum]
      apply sum_le_sum
      intro ψ _
      apply (norm_sum_le ..).trans
      simp only [normE,mul_sum]
      exact le_rfl
    · apply (norm_sum_le ..).trans
      simp only [normE,mul_sum]
      exact le_rfl
  simpa only [F1] using Goal

end SuperPolyChar2.Part52MixedPrimeCount
#print axioms SuperPolyChar2.Part52MixedPrimeCount.mixedCount_error
