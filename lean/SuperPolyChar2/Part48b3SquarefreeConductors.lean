import SuperPolyChar2.Part48b2MultiplicativeLargeSieve

/-! # The concrete squarefree conductor family in the multiplicative large sieve -/
namespace SuperPolyChar2.Part48b
open Polynomial Finset Char2Chowla.Part27a1 Part47c Part47e Part46l4
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

abbrev SquarefreeModuli (K : Type*) [Field K] (r : ℕ) := {m : MonicDegK K r // Squarefree m.1}

noncomputable instance squarefreeQuotientFintype {r : ℕ} (m : SquarefreeModuli K r) :
    Fintype (AdjoinRoot m.1.1) := residueFintype m.1.2.1

noncomputable instance squarefreeCharacterFintype {r : ℕ} (m : SquarefreeModuli K r) :
    Fintype (MulChar (AdjoinRoot m.1.1) ℂ) := Fintype.ofFinite _

abbrev PrimitiveCharacters {r : ℕ} (m : SquarefreeModuli K r) :=
  {χ : MulChar (AdjoinRoot m.1.1) ℂ // Primitive (liftCharacter m.1.1 χ)}

abbrev SquarefreeRows (K : Type*) [Field K] [Fintype K] (r : ℕ) :=
  (m : SquarefreeModuli K r) × PrimitiveCharacters m

noncomputable def squarefreeRow {r : ℕ} (i : SquarefreeRows K r) : CharacterRow K :=
  ⟨i.1.1.1,liftCharacter i.1.1.1 i.2.1⟩

theorem squarefreeRow_injective {r : ℕ} : Function.Injective (squarefreeRow (K:=K) (r:=r)) := by
  rintro ⟨⟨⟨m,hm⟩,sm⟩,χ⟩ ⟨⟨⟨n,hn⟩,sn⟩,ψ⟩ e
  have eq : m=n := congrArg Sigma.fst e
  subst n
  congr 1
  apply Subtype.ext
  apply DFunLike.ext
  intro a
  obtain ⟨x,rfl⟩ := AdjoinRoot.mk_surjective a
  let : Fintype (AdjoinRoot m) := residueFintype hm.1
  have ch : liftCharacter m χ.1=liftCharacter m ψ.1 := eq_of_heq (Sigma.mk.inj e).2
  exact congrArg (fun c : PolynomialCharacter m=>c.value x) ch

/-- Explicit nested sum over every squarefree monic modulus of degree r
and every primitive character of its residue ring. -/
theorem squarefree_multiplicative_large_sieve {r A : ℕ} (w : MonicDegK K A→ℂ) :
    ∑ m : SquarefreeModuli K r, ∑ χ : PrimitiveCharacters m,
      (qK K:ℝ)^r / residueUnitCount m.1.1 *
        ‖∑ F : MonicDegK K A,w F*χ.1 (AdjoinRoot.mk m.1.1 F.1)‖^2 ≤
      (qK K:ℝ)^(max (2*r) A) * ∑ F,‖w F‖^2 := by
  have H := multiplicative_large_sieve (squarefreeRow (K:=K) (r:=r)) squarefreeRow_injective
    (r:=r) (fun i => i.1.1.2.2) (fun i => i.1.1.2.1) (fun i => i.2.2) w
  rwa [Fintype.sum_sigma] at H

end SuperPolyChar2.Part48b
