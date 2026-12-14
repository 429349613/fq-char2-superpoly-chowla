import SuperPolyChar2.Part63HayesTowerBridge

/-!
# Characteristic-two Hayes roots from split towers

The point estimate behind this Weil–Rhin bound comes from the
characteristic-two specialization of Ruiyi Zhang's Hayes character
square-root proof (Apache-2.0, upstream commit
41ed23dbe570583c4152585598e7f11bce595778,
https://github.com/ryzfsu/hayes-characters-square-root-bound).
The tower bridge supplies the count, not a Hasse–Weil or RH hypothesis.
No sharp equality for the modulus of imprimitive roots is asserted.

Here we choose a single even splitting stride, absorb the finitely many
exceptional points, and use one-sided moments of the original, unsplit
ray. The constants depend on the field, finite modulus and top depth,
not on the running extension degree.
-/

namespace SuperPolyChar2.Part63
open Polynomial Finset Part53RaySeries Part53RayEuler Char2Chowla.Part27a1
open scoped Classical
noncomputable section

/-- Reindex every split monic polynomial by a *standard finite set*. In
particular, the split constant polynomial is handled by the empty set. -/
theorem tameFinSplit {F : Type*} [Field F] {P : F[X]}
    (hm : P.Monic) (hs : P.Splits) :
    ∃ (r : ℕ) (γ : Fin r → F) (m : Fin r → ℕ), Function.Injective γ ∧
      P = ∏ i : Fin r, (X - C (γ i)) ^ (m i + 1) := by
  let e := (Fintype.equivFin ↥P.roots.toFinset).symm
  refine ⟨_, fun i => (e i).val, fun i => rootMultiplicity (e i).val P - 1,
    fun i j hij => e.injective (Subtype.ext hij), ?_⟩
  exact (tameSplitPresentation hm hs).trans
    (e.prod_comp (fun z => (X - C z.val) ^ ((rootMultiplicity z.val P - 1)+1))).symm

/-- The cost of omitting the bad points and the exceptional tower fibres
is independent of the degree of the running extension. -/
theorem tameMoment_absorb {t : ℝ} {D J S : ℕ} {d : ℕ} (hS : 1 ≤ S)
    {Q : ℕ} (data : SplitFiberData t Q ((2*(D:ℝ)+4)*S + 2*J) d) :
    t ≤ (2*(D:ℝ)+4 + 2*J + d) * S := by
  have h : (1:ℝ) ≤ S := by exact_mod_cast hS
  refine (data.trace_le (by positivity)).trans ?_
  have hl : 2*(J:ℝ) + d ≤ (2*(J:ℝ) + d)*S :=
    le_mul_of_one_le_right (by positivity) h
  linarith only [hl]

/-- In an even stride every extension in the progression is a square
field, with square root both an integral power of two and precisely the
normalization needed by the original Hayes moment. -/
theorem tameSquareScale (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {s : ℕ} (hs : 0 < s) (he : Even s) (n : ℕ) :
    ∃ S : ℕ, n < S ∧ (∃ e : ℕ, S = 2^e) ∧ (qK K)^(s*n) = S^2 ∧
      (Real.sqrt (qK K))^(s*n) = (S:ℝ) := by
  obtain ⟨u, hu⟩ := he
  let e := rankK K * u * n
  have he' : n ≤ e := Nat.le_mul_of_pos_left n
    (Nat.mul_pos (one_le_rankK (K := K)) (by omega : 0 < u))
  have hp : (qK K)^(s*n) = (2^e)^2 := by
    rw [qK_eq_two_pow_rankK, ← pow_mul, ← pow_mul, hu]
    congr 1
    dsimp [e]
    ring
  refine ⟨2^e, lt_of_le_of_lt he' Nat.lt_two_pow_self, ⟨e,rfl⟩, hp, ?_⟩
  have hsq : ((Real.sqrt (qK K))^(s*n))^2 = ((↑(2^e : ℕ)) : ℝ)^2 := by
    rw [← pow_mul, mul_comm (s*n) 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast hp
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h

/-- Original Hayes moments over any characteristic-two residue field.
The splitting field, centre multiplicities, and both constants are fixed
once per modulus and depth, *before* the quantified extension degree. -/
theorem hayesOneSidedMoments_charTwo (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    HayesOneSidedMoments K := by
  constructor
  intro M hm k χ _
  obtain ⟨s, hs, he, hsp⟩ := tameEvenSplitStride M 2
  let hns : NeZero s := ⟨hs.ne'⟩
  let F := FiniteField.Extension K 2 s
  let : Fintype F := Fintype.ofFinite F
  let : CharP F 2 := charP_of_injective_algebraMap (algebraMap K F).injective 2
  have hsF : Module.finrank K F = s := FiniteField.finrank_extension K 2 s
  have hsplit : (M.map (algebraMap K F)).Splits := hsp hns
  obtain ⟨r, γ, m, hγ, hMF⟩ := tameFinSplit (hm.map _) hsplit
  let D := TowerPort.D (Fintype.card F) k m
  let J := TowerPort.J (Fintype.card F) k m
  refine ⟨s, hs, 2*(D:ℝ)+4 + 2*J + M.natDegree, by positivity,
    D^2+6*D+5, ?_⟩
  intro n hN hn
  let : NeZero n := ⟨hn.ne'⟩
  let E := FiniteField.Extension F 2 n
  let : Fintype E := Fintype.ofFinite E
  let : CharP E 2 := charP_of_injective_algebraMap (algebraMap F E).injective 2
  let : Algebra K E := ((algebraMap F E).comp (algebraMap K F)).toAlgebra
  let : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq' rfl
  have hdeg : Module.finrank K E = s*n := by
    rw [← Module.finrank_mul_finrank K F E, hsF, show Module.finrank F E = n from
      FiniteField.finrank_extension F 2 n]
  obtain ⟨S, hnS, hS, hsq, hsqrt⟩ := tameSquareScale K hs he n
  have hE : Fintype.card E = S^2 := by
    rw [Module.card_eq_pow_finrank (K := K) (V := E), hdeg]
    exact hsq
  have hD : D^2+6*D+5 ≤ S := hN.trans hnS.le
  obtain ⟨data⟩ := splitHayesGoodLang_data_of_tower K F E γ m hm hγ hMF χ S hE hS hD
  rw [hsqrt, ← hdeg]
  exact tameMoment_absorb (by omega : 1 ≤ S) data

/-- The original, unsplit Hayes square-root input including repeated
finite factors and every prescribed depth at infinity. -/
theorem hayesSqrtRoots_charTwo (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    HayesSqrtRoots K :=
  (hayesOneSidedMoments_charTwo K).toSqrtRoots

/-- In particular the ordinary finite conductor input needed by Part 47c
no longer has to be assumed over finite fields of characteristic two. -/
theorem weil1948Inputs_charTwo (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    Part47c.Weil1948Inputs K :=
  (hayesSqrtRoots_charTwo K).toWeil1948Inputs

end
end SuperPolyChar2.Part63
