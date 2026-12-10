import SuperPolyChar2.Part47jCharacterWeights

/-! # The exact principal L series at every monic modulus

Deleting a prime P from the allowed factors subtracts the old counts
shifted by its degree. This yields the Euler polynomial with one factor
for each distinct prime dividing the modulus.
-/
namespace SuperPolyChar2.Part47n2

open Polynomial Finset Char2Chowla.Part27a1 Part46f Part47c Part47j
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

private noncomputable def avoid (S : Finset K[X]) (n : ℕ) : Finset K[X] :=
  (monics K n).filter fun F => ∀ P ∈ S, ¬P ∣ F

private theorem mem_avoid {S : Finset K[X]} {n : ℕ} {F : K[X]} :
    F∈avoid S n ↔ (F.Monic ∧ F.natDegree=n) ∧ ∀ P∈S, ¬P∣F := by
  have h : F∈monics K n ↔ F.Monic ∧ F.natDegree=n := by
    constructor
    · rintro hf; obtain ⟨a,_,rfl⟩ := mem_image.mp hf;exact a.2
    · intro hf;exact mem_image.mpr ⟨⟨F,hf⟩,mem_univ _,rfl⟩
  simp only [avoid,mem_filter,h]

private theorem count_remove (S : Finset K[X]) {P : K[X]} (hp : P.Monic)
    (valid : ∀ Q∈S, Q.Monic ∧ Irreducible Q) (hP : Irreducible P) (out : P∉S) (n : ℕ) :
    (avoid (insert P S) n).card + (if P.natDegree≤n then (avoid S (n-P.natDegree)).card else 0) =
      (avoid S n).card := by
  classical
  let U := avoid S n
  have keep : avoid (insert P S) n=U.filter (fun F => ¬P∣F) := by
    ext F
    simp only [U,mem_avoid,mem_filter,forall_mem_insert]
    tauto
  have removed : (U.filter (fun F => P∣F)).card =
      if P.natDegree≤n then (avoid S (n-P.natDegree)).card else 0 := by
    by_cases dn : P.natDegree≤n
    · rw [ite_eq_left dn]
      have setEq : U.filter (fun F => P∣F) = (avoid S (n-P.natDegree)).image (P*·) := by
        ext F
        constructor
        · intro hf
          obtain ⟨hF,⟨G,rfl⟩⟩ := mem_filter.mp hf
          obtain ⟨⟨mF,dF⟩,rest⟩ := mem_avoid.mp hF
          have mG := hp.of_mul_monic_left mF
          rw [hp.natDegree_mul mG] at dF
          exact mem_image.mpr ⟨G,mem_avoid.mpr ⟨⟨mG,by omega⟩,
            fun Q hQ dv => rest Q hQ (dvd_mul_of_dvd_right dv _)⟩,rfl⟩
        · rintro hf; obtain ⟨G,hG,rfl⟩ := mem_image.mp hf
          obtain ⟨⟨mG,dG⟩,rest⟩ := mem_avoid.mp hG
          apply mem_filter.mpr
          refine ⟨mem_avoid.mpr ⟨⟨hp.mul mG,by rw [hp.natDegree_mul mG,dG];omega⟩,?_⟩,dvd_mul_right _ _⟩
          intro Q hQ div
          obtain ⟨mQ,iQ⟩ := valid Q hQ
          rcases iQ.prime.dvd_mul.mp div with qp|qg
          · have assoc := (iQ.dvd_irreducible_iff_associated hP).mp qp
            exact out (eq_of_monic_of_associated mQ hp assoc ▸ hQ)
          · exact rest Q hQ qg
      rw [setEq,card_image_of_injective _ (mul_right_injective₀ hp.ne_zero)]
    · rw [ite_eq_right dn,card_eq_zero]
      apply filter_eq_empty_iff.mpr
      intro F hf div
      have prop := (mem_avoid.mp hf).1
      exact dn (prop.2 ▸ natDegree_le_of_dvd div prop.1.ne_zero)
  rw [keep,←removed,add_comm]
  exact card_filter_add_card_filter_not _

private noncomputable def avoidSeries (S : Finset K[X]) : PowerSeries ℂ :=
  PowerSeries.mk fun n => ((avoid S n).card : ℂ)

private theorem avoid_insert (S : Finset K[X]) {P : K[X]} (hp : P.Monic)
    (valid : ∀ Q∈S, Q.Monic ∧ Irreducible Q) (hP : Irreducible P) (out : P∉S) :
    avoidSeries (insert P S) = (1-PowerSeries.X^P.natDegree) * avoidSeries S := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul,one_mul,map_sub,PowerSeries.coeff_X_pow_mul']
  simp only [avoidSeries,PowerSeries.coeff_mk]
  have count := count_remove S hp valid hP out n
  split_ifs with hn <;> simp only [hn,ite_true,ite_false,add_zero,sub_zero] at count ⊢
  · apply eq_sub_iff_add_eq.mpr
    exact_mod_cast count
  · exact_mod_cast count

private theorem avoid_empty :
    (1-PowerSeries.C (qK K:ℂ)*PowerSeries.X) * avoidSeries (∅ : Finset K[X])=1 := by
  have hc (n : ℕ) : (avoid (∅ : Finset K[X]) n).card=qK K^n := by
    simp [avoid,monics,card_image_of_injective _ Subtype.val_injective,card_monicDegK]
  apply PowerSeries.ext
  intro n
  rw [sub_mul,one_mul,map_sub,mul_assoc,PowerSeries.coeff_C_mul]
  cases n with
  | zero => simp [avoidSeries,hc]
  | succ n =>
    rw [show PowerSeries.X * avoidSeries (∅:Finset K[X])=PowerSeries.X^1*avoidSeries ∅ by rw [pow_one],
      PowerSeries.coeff_X_pow_mul']
    simp [avoidSeries,hc,pow_succ,mul_comm]

private theorem avoid_euler (S : Finset K[X]) (valid : ∀ P∈S,P.Monic ∧ Irreducible P) :
    (1-PowerSeries.C (qK K:ℂ)*PowerSeries.X) * avoidSeries S =
      ∏ P ∈ S,(1-PowerSeries.X^P.natDegree : PowerSeries ℂ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (avoid_empty (K:=K))
  | @insert P S out ih =>
    have H := valid P (mem_insert_self ..)
    have prev := fun q hq => valid q (mem_insert_of_mem hq)
    rw [avoid_insert S H.1 prev H.2 out,prod_insert out,←ih prev]
    ring

omit [Fintype K] in
private theorem cop_iff {m F : K[X]} (hm : m.Monic) :
    IsCoprime F m ↔ ∀ P∈irredSuppK m, ¬P∣F := by
  constructor
  · intro h P hp
    obtain ⟨_,irr,dvm⟩ := (mem_irredSuppK_iff hm.ne_zero).mp hp
    exact irr.coprime_iff_not_dvd.mp (h.symm.of_isCoprime_of_dvd_left dvm)
  · intro h
    apply isCoprime_of_irreducible_dvd (fun e => hm.ne_zero e.2)
    intro p irr dv dm
    have pn := monic_normalize irr.ne_zero
    have pi := (normalize_associated p).irreducible_iff.mpr irr
    exact h (normalize p) ((mem_irredSuppK_iff hm.ne_zero).mpr ⟨pn,pi,by simpa using dm⟩)
      (by simpa using dv)

/-- Finite Euler factors for the principal character of an arbitrary monic
modulus. Repeated irreducibles appear just once, and the unit modulus has
empty support. -/
theorem principal_euler {m : K[X]} (hm : m.Monic) (χ : PolynomialCharacter m)
    (principal : χ.IsPrincipal) :
    (1 - PowerSeries.C (qK K:ℂ)*PowerSeries.X) * LSeries χ =
      ∏ P ∈ irredSuppK m,(1 - PowerSeries.X^P.natDegree : PowerSeries ℂ) := by
  classical
  have he : LSeries χ = avoidSeries (irredSuppK m) := by
    apply PowerSeries.ext
    intro n
    simp only [LSeries,avoidSeries,PowerSeries.coeff_mk,PolynomialCharacter.monicSum]
    have value (F : K[X]) : χ.value F =
        if ∀ P∈irredSuppK m, ¬P∣F then (1:ℂ) else 0 := by
      by_cases hf : IsCoprime F m
      · rw [principal F hf,ite_eq_left ((cop_iff hm).mp hf)]
      · have zero : χ.value F=0 := norm_eq_zero.mp (by simp [χ.norm_eq,hf])
        rw [zero,ite_eq_right (fun hh => hf ((cop_iff hm).mpr hh))]
    simp_rw [value]
    have card : ((avoid (irredSuppK m) n).card:ℂ) =
        ∑ F ∈ monics K n, if ∀ P∈irredSuppK m, ¬P∣F then (1:ℂ) else 0 := by
      simp only [sum_boole,avoid]
    rw [card,monics,sum_image (fun a _ b _ he => Subtype.ext he)]
  rw [he]
  apply avoid_euler
  intro P hp
  obtain ⟨h₁,h₂,_⟩ := (mem_irredSuppK_iff hm.ne_zero).mp hp
  exact ⟨h₁,h₂⟩

/-- Denominator-cleared reciprocal generating series for the actual
principal-character Möbius coefficients. -/
theorem principal_mobius_finite_euler [CharP K 2] {m : K[X]} (hm : m.Monic)
    (χ : PolynomialCharacter m) (principal : χ.IsPrincipal) :
    weightedSeries χ muK * (∏ P ∈ irredSuppK m,(1 - PowerSeries.X^P.natDegree : PowerSeries ℂ)) =
      1 - PowerSeries.C (qK K:ℂ)*PowerSeries.X := by
  rw [←principal_euler hm χ principal,mul_left_comm,mobius_series_mul_L,mul_one]

end SuperPolyChar2.Part47n2
