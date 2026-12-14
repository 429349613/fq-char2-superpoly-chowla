/-
Part63 compatibility, isolated crosswalk for the finite modulus only.
Uses Ruiyi Zhang's Apache-2.0 HayesCharacters tower (see PORT-NOTICE.md).
-/
import TowerPort.FiniteBound
import SuperPolyChar2.Part63HayesWildDictionary
import SuperPolyChar2.Part63HayesFiberWeight

open Polynomial Finset SuperPolyChar2.Part63 SuperPolyChar2.Part53HayesUnits
  HayesCharacters.MomentBounds HayesCharacters.LangFiberCorrespondence

namespace TowerPort

noncomputable section
open Classical
universe u

variable {F E : Type u} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]

/-- The underlying residue rings use literally the same quotient. The two
Frobenii agree by evaluation on polynomial representatives, *not* by raising
the quotient ring, including its nilpotent variable, to an integer power. -/
theorem native_frob_eq (p f : ℕ) [Fact p.Prime] [CharP E p]
    (hF : Fintype.card F = p ^ f) (m : ℕ) (z : Trunc E m) :
    frobTruncRing E p f m z = truncFiberFrob F E m z := by
  have h : frobPowHom E p f 1 =
      (FiniteField.frobeniusAlgEquivOfAlgebraic F E).toRingHom := by
    apply DFunLike.ext
    intro a
    rw [frobPowHom_apply, pow_one]
    change a ^ (p ^ f) = a ^ Fintype.card F
    rw [hF]
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [wild_frob_mk]
  change AdjoinRoot.mk (powerMod m) (P.map (frobPowHom E p f 1)) = _
  rw [h]

theorem native_frob_units_eq (p f : ℕ) [Fact p.Prime] [CharP E p]
    (hF : Fintype.card F = p ^ f) (m : ℕ) (z : (Trunc E m)ˣ) :
    frobTruncUnits E p f m z = Units.map (truncFiberFrob F E m).toMonoidHom z :=
  Units.ext (native_frob_eq p f hF m z.val)

/-- Native split labels: the zero top depth does not require transporting
the two constructions of constant terms on the truncated top group. -/
def finiteLabel {n : ℕ} (γ : Fin n → E) (m : Fin n → ℕ)
    (x : {x : E // ∀ i : Fin n, x ≠ γ i}) : SplitFiberBox E m 0 :=
  (fun i => truncLinUnit (m i) (x.property i), 1)

theorem finiteLabel_apply {n : ℕ} (γ : Fin n → E) (m : Fin n → ℕ)
    (x : {x : E // ∀ i : Fin n, x ≠ γ i}) (i : Fin n) :
    ((finiteLabel γ m x).1 i).val =
      AdjoinRoot.mk (powerMod (m i)) (X + C (γ i - x.val)) := by
  unfold finiteLabel truncLinUnit
  exact IsUnit.unit_spec _

theorem native_finite_solvable (p f : ℕ) [Fact p.Prime] [CharP E p]
    (hF : Fintype.card F = p ^ f) {n : ℕ} (γ : Fin n → E) (m : Fin n → ℕ)
    (x : {x : E // ∀ i : Fin n, x ≠ γ i}) (c : SplitFiberBox E m 0)
    (he : splitBoxNormBase F E m 0 (finiteLabel γ m x) = splitBoxNormBase F E m 0 c) :
    finiteSolvable p f γ m c.1 x := by
  have hn := (splitBoxNormBase_eq_iff F (finiteLabel γ m x) c).mp he
  obtain ⟨⟨y,hy⟩⟩ := (splitSolution_nonempty_iff F (finiteLabel γ m x) c).mpr hn
  refine ⟨y.1, fun i => ?_⟩
  rw [native_frob_units_eq p f hF]
  change Units.map (truncFiberFrob F E (m i)).toMonoidHom (y.1 i) * (y.1 i)⁻¹ =
    (finiteLabel γ m x).1 i * (c.1 i)⁻¹
  rw [hy.1 i, mul_inv_cancel_right]

/-- Every actual norm label, including empty fibres, is bounded. The group
size on the left is that of the split box over F, not that of the unsplit
ray over the original coefficient field. -/
theorem native_finite_fiber_card_le (p f : ℕ) [Fact p.Prime] [CharP E p]
    (hF : Fintype.card F = p ^ f) {n : ℕ} (γ : Fin n → E) (hγ : Function.Injective γ)
    (m : Fin n → ℕ) (g : SplitFiberBox F m 0)
    (S : ℕ) (hE : Fintype.card E = S ^ 2) (hS : ∃ e, S = p ^ e)
    (hD : D (p ^ f) 0 m ^ 2 + 6 * D (p ^ f) 0 m + 5 ≤ S) :
    Nat.card (SplitFiberBox F m 0) *
      (univ.filter fun x => splitBoxNormBase F E m 0 (finiteLabel γ m x) = g).card ≤
        S ^ 2 + (2 * D (p ^ f) 0 m + 4) * S + 2 * J (p ^ f) 0 m := by
  let B := univ.filter fun x => splitBoxNormBase F E m 0 (finiteLabel γ m x) = g
  rw [splitFiberBox_card, hF]
  by_cases hb : B.Nonempty
  · obtain ⟨x₀,h₀⟩ := hb
    have hh : B ⊆ univ.filter (finiteSolvable p f γ m (finiteLabel γ m x₀).1) := by
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _, native_finite_solvable p f hF γ m x (finiteLabel γ m x₀) ?_⟩
      exact (mem_filter.mp hx).2.trans (mem_filter.mp h₀).2.symm
    exact (Nat.mul_le_mul_left (J (p ^ f) 0 m) (Finset.card_le_card hh)).trans
      (finiteSolvable_card_le p f (algebraMap F E) hF γ hγ m (finiteLabel γ m x₀).1 S hE hS hD)
  · have hzero : B.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hb)
    change _ * B.card ≤ _
    rw [hzero, mul_zero]
    exact Nat.zero_le _

/-- The exact real-valued upper bound used by the one-sided weighting API. -/
theorem native_finite_labelled_le (p f : ℕ) [Fact p.Prime] [CharP E p]
    (hF : Fintype.card F = p ^ f) {n : ℕ} (γ : Fin n → E) (hγ : Function.Injective γ)
    (m : Fin n → ℕ) [Fintype (SplitFiberBox F m 0)] (g : SplitFiberBox F m 0)
    (S : ℕ) (hE : Fintype.card E = S ^ 2) (hS : ∃ e, S = p ^ e)
    (hD : D (p ^ f) 0 m ^ 2 + 6 * D (p ^ f) 0 m + 5 ≤ S) :
    labelledFiberCard univ (fun x => splitBoxNormBase F E m 0 (finiteLabel γ m x)) g ≤
      ((S : ℝ) ^ 2 + (2 * (D (p ^ f) 0 m : ℝ) + 4) * S + 2 * J (p ^ f) 0 m) /
        (Fintype.card (SplitFiberBox F m 0) : ℝ) := by
  have h := native_finite_fiber_card_le p f hF γ hγ m g S hE hS hD
  rw [Nat.card_eq_fintype_card] at h
  apply (le_div_iff₀ (by exact_mod_cast (Fintype.card_pos :
    0 < Fintype.card (SplitFiberBox F m 0)))).mpr
  rw [mul_comm]
  unfold labelledFiberCard
  have hcast := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hcast
  refine le_trans (le_of_eq ?_) hcast
  apply congrArg (fun A : Finset {x : E // ∀ i : Fin n, x ≠ γ i} =>
    (Fintype.card (SplitFiberBox F m 0) : ℝ) * (A.card : ℝ))
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ]

end
end TowerPort

#print axioms TowerPort.native_frob_eq
#print axioms TowerPort.native_frob_units_eq
#print axioms TowerPort.finiteLabel_apply
#print axioms TowerPort.native_finite_solvable
#print axioms TowerPort.native_finite_fiber_card_le
#print axioms TowerPort.native_finite_labelled_le
