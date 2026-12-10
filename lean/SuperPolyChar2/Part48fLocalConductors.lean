import SuperPolyChar2.Part48f2ElementaryFourier
import SuperPolyChar2.Part46l4FourierAP
import SuperPolyChar2.Part47kCharacterTypeI

/-! # Local character coordinates for squarefree polynomial moduli -/

namespace SuperPolyChar2.Part48f

open Polynomial Finset Char2Chowla.Part27a1 Part46l4 Part47c
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

abbrev PrimePoly (K : Type*) [Field K] := {P : K[X] // P.Monic ∧ Irreducible P}

abbrev LocalChar (P : PrimePoly K) := MulChar (AdjoinRoot P.1) ℂ
noncomputable local instance (P : PrimePoly K) : Fintype (AdjoinRoot P.1) := residueFintype P.2.1
noncomputable local instance (P : PrimePoly K) : Fintype (LocalChar P) := Fintype.ofFinite _

noncomputable def modulus (S : Finset (PrimePoly K)) : K[X] := ∏ p ∈ S, p.1

omit [Fintype K] [CharP K 2] in
theorem primes_coprime {p t : PrimePoly K} (h : p≠t) : IsCoprime p.1 t.1 :=
  p.2.2.coprime_iff_not_dvd.mpr (fun hd => h (Subtype.ext
    (monic_prime_dvd_prime_eq p.2.1 t.2.1 p.2.2.prime t.2.2.prime hd)))

omit [Fintype K] [CharP K 2] in
theorem modulus_dvd_iff (S : Finset (PrimePoly K)) (F : K[X]) :
    modulus S ∣ F ↔ ∀ p∈S, p.1∣F := by
  constructor
  · intro H p hp
    exact (dvd_prod_of_mem _ hp).trans H
  · exact prod_dvd_of_coprime (fun _ _ _ _ h => primes_coprime h)

noncomputable def tensor (S : Finset (PrimePoly K)) (χ : ∀ p : PrimePoly K, LocalChar p) :
    PolynomialCharacter (modulus S) where
  value :=
    { toFun := fun F => ∏ p ∈ S, (liftCharacter p.1 (χ p)).value F
      map_one' := by simp
      map_mul' := by intro a b; simp only [map_mul,prod_mul_distrib] }
  periodic a b h := by
    exact prod_congr rfl (fun p hp => (liftCharacter p.1 (χ p)).periodic _ _
      ((modulus_dvd_iff S _).mp h p hp))
  norm_eq F := by
    classical
    change ‖∏ p ∈ S, (liftCharacter p.1 (χ p)).value F‖ = _
    rw [norm_prod]
    have hh : IsCoprime F (modulus S) ↔ ∀ p∈S, IsCoprime F p.1 := IsCoprime.prod_right_iff
    by_cases H : IsCoprime F (modulus S)
    · rw [ite_eq_left H]
      exact prod_eq_one (fun p hp => by rw [(liftCharacter p.1 (χ p)).norm_eq,ite_eq_left (hh.mp H p hp)])
    · rw [ite_eq_right H]
      simp only [hh,not_forall] at H
      obtain ⟨p,hp,hn⟩ := H
      exact prod_eq_zero hp (by rw [(liftCharacter p.1 (χ p)).norm_eq,ite_eq_right hn])

omit [CharP K 2] in
theorem tensor_value (S : Finset (PrimePoly K)) (χ : ∀ p : PrimePoly K, LocalChar p) (F : K[X]) :
    (tensor S χ).value F = ∏ p ∈ S, χ p (AdjoinRoot.mk p.1 F) := by
  rfl

omit [CharP K 2] in
/-- Fourier inversion prime by prime with the product of the exact local unit counts. -/
theorem local_fourier (S : Finset (PrimePoly K)) (h F : K[X]) (hh : IsCoprime h (modulus S)) :
    let hu (p : S) := (unit_mk_iff p.1.1 h).mpr
      (IsCoprime.prod_right_iff.mp hh p.1 p.2)
    (∑ χ : (∀ p : S, LocalChar p.1), ∏ p : S,
        (χ p) (↑((hu p).unit⁻¹) : AdjoinRoot p.1.1) * (χ p) (AdjoinRoot.mk p.1.1 F)) =
      if modulus S ∣ F-h then ∏ p : S, (Nat.card (AdjoinRoot p.1.1)ˣ:ℂ) else 0 := by
  classical
  intro hu
  rw [←Fintype.prod_sum (fun (p : S) (c : LocalChar p.1) => c (↑((hu p).unit⁻¹) : AdjoinRoot p.1.1) * c (AdjoinRoot.mk p.1.1 F))]
  have e (p : S) := Part48f2.class_fourier (IsCoprime.prod_right_iff.mp hh p.1 p.2) F
  have eqp := Finset.prod_congr (s₁:=(univ : Finset S)) rfl (fun p _ => e p)
  rw [eqp]
  by_cases H : modulus S∣F-h
  · rw [ite_eq_left H]
    exact prod_congr rfl (fun p _ => ite_eq_left ((modulus_dvd_iff S _).mp H _ p.2))
  · rw [ite_eq_right H]
    simp only [modulus_dvd_iff,not_forall] at H
    obtain ⟨p,hp,hn⟩ := H
    exact prod_eq_zero (mem_univ (⟨p,hp⟩ : S)) (ite_eq_right hn)

end SuperPolyChar2.Part48f
