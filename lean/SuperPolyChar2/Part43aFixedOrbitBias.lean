import SuperPolyChar2.Part43aPrimeComposition
import SuperPolyChar2.Part43aTranslationOrbits
import SuperPolyChar2.Part43aTwinSquarefree

/-! # Signed fixed and swapped contributions to the binary two-point correlation -/

namespace SuperPolyChar2.Part43a

open Polynomial Char2Chowla.Part27a1
open scoped Classical

local notation "𝔽" => ZMod 2
local notation "A" => Polynomial 𝔽
attribute [local instance] fintypeMonicDegK

private theorem all_monic {F : A} (h : F ≠ 0) : F.Monic := by
  have hn := leadingCoeff_ne_zero.mpr h
  change F.leadingCoeff = 1
  generalize he : F.leadingCoeff = v at *
  fin_cases v
  · exact (hn rfl).elim
  · rfl

private noncomputable def traceSign (c : 𝔽) : ℤ := if c = 0 then 1 else -1

private theorem traceSign_add (a b : 𝔽) :
    traceSign (a+b) = traceSign a * traceSign b := by
  fin_cases a <;> fin_cases b <;> decide

theorem prime_comp_mobius {Q : A} (hi : Irreducible Q) :
    muK (Q.comp asCoordinate) = if Q.nextCoeff = 0 then 1 else -1 := by
  have hm := all_monic hi.ne_zero
  by_cases hc : Q.nextCoeff = 0
  · rw [ite_eq_left hc]
    have hs := (squarefree_comp_asCoordinate Q).mpr hi.squarefree
    let F := Q.comp (X^2+X)
    let S := UniqueFactorizationMonoid.normalizedFactors F
    have htwo : S.card = 2 := prime_comp_factor_count_two hm hi hc
    obtain ⟨P,R,hf⟩ := Multiset.card_eq_two.mp htwo
    have hp : P ∈ S := by simp [hf]
    have hr : R ∈ S := by simp [hf]
    have hip := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hp
    have hir := UniqueFactorizationMonoid.irreducible_of_normalized_factor R hr
    have hn : F ≠ 0 := hs.ne_zero
    have hprod : Associated S.prod F := UniqueFactorizationMonoid.prod_normalizedFactors hn
    have hEq : P*R=F := eq_of_monic_of_associated
      ((all_monic hip.ne_zero).mul (all_monic hir.ne_zero)) (all_monic hn) (by simpa [hf] using hprod)
    change Squarefree F at hs
    change muK F = 1
    rw [← hEq] at hs ⊢
    rw [muK_mul_coprime (isRelPrime_iff_isCoprime.mp (squarefree_mul_iff.mp hs).1),
      muK_irreducible hip, muK_irreducible hir]
    decide
  · rw [ite_eq_right hc]
    exact muK_irreducible ((prime_comp_iff_nextCoeff hm hi).mpr hc)

private theorem squarefree_comp_mobius (G : A) (hs : Squarefree G) :
    muK (G.comp asCoordinate) = traceSign G.nextCoeff := by
  induction G using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hs.ne_zero rfl).elim
  | unit u hu =>
    rw [(all_monic hu.ne_zero).eq_one_of_isUnit hu]
    simp [traceSign, Polynomial.nextCoeff]
  | mul a i ha hi ih =>
    obtain ⟨hc,_,hsA⟩ := squarefree_mul_iff.mp hs
    have hcop : IsCoprime (i.comp asCoordinate) (a.comp asCoordinate) :=
      IsCoprime.map (isRelPrime_iff_isCoprime.mp hc) (compRingHom asCoordinate)
    rw [mul_comp, muK_mul_coprime hcop, ih hsA, (all_monic hi.ne_zero).nextCoeff_mul
      (all_monic ha), traceSign_add, prime_comp_mobius hi]
    rfl

/-- The sign on the Artin–Schreier fixed subring is determined by one coefficient. -/
theorem comp_asCoordinate_mobius (G : A) : muK (G.comp asCoordinate) =
    (if G.nextCoeff = 0 then 1 else -1) * muK G ^ 2 := by
  by_cases hs : Squarefree G
  · rw [mu_sq, ite_eq_left hs, mul_one, squarefree_comp_mobius G hs, traceSign]
  · rw [muK_of_not_squarefree hs, muK_of_not_squarefree (fun h => hs ((squarefree_comp_asCoordinate G).mp h))]
    ring

private theorem nextCoeff_add_one {G : A} (hd : 2 ≤ G.natDegree) :
    (G+1).nextCoeff = G.nextCoeff := by
  have h : (G+1).natDegree = G.natDegree := natDegree_add_eq_left_of_natDegree_lt (by simp; omega)
  rw [nextCoeff_of_natDegree_pos (by omega), nextCoeff_of_natDegree_pos (by omega), h, coeff_add,
    coeff_one, ite_eq_right (by omega), add_zero]

/-- The signed contribution of each fixed polynomial equals the twin-squarefree indicator
of the polynomial in the quotient coordinate. -/
theorem fixed_orbit_weight {G : A} (hd : 2 ≤ G.natDegree) :
    muK (G.comp asCoordinate) * muK (G.comp asCoordinate + 1) =
      muK G ^ 2 * muK (G+1) ^ 2 := by
  rw [show G.comp asCoordinate + 1 = (G+1).comp asCoordinate by simp,
    comp_asCoordinate_mobius, comp_asCoordinate_mobius, nextCoeff_add_one hd]
  split_ifs <;> ring

/-- The swapped-family count at quotient degree k. -/
noncomputable def swapSquarefreeCount (k : ℕ) : ℤ :=
  ∑ G : MonicDegK 𝔽 k, if Squarefree (X+G.1.comp asCoordinate) then 1 else 0

/-- The exact signed bias of the two exceptional families at degree 2k. -/
theorem translation_bias (k : ℕ) (hk : 2 ≤ k) :
    (∑ G : MonicDegK 𝔽 k, muK (G.1.comp asCoordinate) * muK (G.1.comp asCoordinate + 1)) +
    (∑ G : MonicDegK 𝔽 k, muK (X+G.1.comp asCoordinate) * muK ((X+G.1.comp asCoordinate)+1)) =
      twinSquarefreeCount k + swapSquarefreeCount k := by
  congr 1
  · unfold twinSquarefreeCount
    apply Finset.sum_congr (by ext; simp only [Finset.mem_univ])
    intro G _
    exact fixed_orbit_weight (by rw [G.2.2]; exact hk)
  · unfold swapSquarefreeCount
    exact Finset.sum_congr rfl fun G _ =>
      swapped_orbit_weight ((translation_swapped_iff _).mpr ⟨G.1,rfl⟩)

end SuperPolyChar2.Part43a
