import SuperPolyChar2.Part36b2a1GeneralOffDiagSteps

/-! Monic divisor counts on the actual polynomial product, with no squarefree hypothesis. -/
namespace SuperPolyChar2.Part63

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part29b Part36b1b
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]

theorem divisor_card_mul_le {A B : K[X]} (hA : A.Monic) (hB : B.Monic) :
    (monicDivisorsK (A*B)).card ≤ (monicDivisorsK A).card * (monicDivisorsK B).card := by
  classical
  let f (D : monicDivisorsK (A*B)) : (monicDivisorsK A) × (monicDivisorsK B) := by
    have hd := (mem_monicDivisorsK (hA.mul hB).ne_zero).mp D.property
    let g := monicGcdK D.val A
    let u := D.val /ₘ g
    let v := A /ₘ g
    obtain ⟨gm,um,eqD,eqA,hcop⟩ :=
      Part36b2a.coprime_quotient_by_monicGcdK (b:=A) hd.1
    have gd : g ∣ A := ⟨v,eqA⟩
    have ud : u ∣ v*B := by
      have e : g*u ∣ g*(v*B) := by
        rw [← mul_assoc, ← eqA, ← eqD]
        exact hd.2
      exact (mul_dvd_mul_iff_left gm.ne_zero).mp e
    have uB : u ∣ B := hcop.dvd_of_dvd_mul_left ud
    exact (⟨g,(mem_monicDivisorsK hA.ne_zero).mpr ⟨gm,gd⟩⟩,
      ⟨u,(mem_monicDivisorsK hB.ne_zero).mpr ⟨um,uB⟩⟩)
  have value (D : monicDivisorsK (A*B)) : (f D).1.val * (f D).2.val = D.val := by
    have hd := (mem_monicDivisorsK (hA.mul hB).ne_zero).mp D.property
    exact (Part36b2a.coprime_quotient_by_monicGcdK (b:=A) hd.1).2.2.1.symm
  have inj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    rw [← value a,← value b,h]
  simpa only [Fintype.card_coe, Fintype.card_prod] using Fintype.card_le_of_injective f inj

theorem divisor_card_prime_square_le {P : K[X]} (hm : P.Monic) (hp : Irreducible P) :
    (monicDivisorsK (P^2)).card ≤ 3 := by
  classical
  have hs : monicDivisorsK (P^2) ⊆ (range 3).image (fun i : ℕ => P^i) := by
    intro D hD
    obtain ⟨hmD,hd⟩ := (mem_monicDivisorsK (pow_ne_zero 2 hm.ne_zero)).mp hD
    obtain ⟨i,hi,ha⟩ := (dvd_prime_pow hp.prime 2).mp hd
    exact mem_image.mpr ⟨i, mem_range.mpr (by omega), (eq_of_monic_of_associated hmD (hm.pow i) ha).symm⟩
  exact (card_le_card hs).trans (card_image_le.trans (by simp))

theorem divisor_card_prime_square_mul_le {P B : K[X]} (hm : P.Monic) (hp : Irreducible P)
    (hB : B.Monic) :
    (monicDivisorsK (P^2*B)).card ≤ 3*(monicDivisorsK B).card :=
  (divisor_card_mul_le (hm.pow 2) hB).trans (Nat.mul_le_mul_right _ (divisor_card_prime_square_le hm hp))

end SuperPolyChar2.Part63

#print axioms SuperPolyChar2.Part63.divisor_card_mul_le
#print axioms SuperPolyChar2.Part63.divisor_card_prime_square_le
#print axioms SuperPolyChar2.Part63.divisor_card_prime_square_mul_le