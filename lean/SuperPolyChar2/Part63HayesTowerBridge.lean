import SuperPolyChar2.Part63HayesSplitPull
import TowerPort.JointCount

namespace SuperPolyChar2.Part63

open Polynomial Finset Part53HayesUnits
open HayesCharacters.MomentBounds HayesCharacters.LangFiberCorrespondence
open scoped Classical
noncomputable section

variable (K F E : Type*) [Field K] [Field F] [Field E] [Fintype E]
  [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
  {n : ℕ} {M : K[X]} (γ : Fin n → F) (m : Fin n → ℕ)

/-- No points are silently deleted or duplicated when passing from the
tame Euler census to the actual finite list of centres. -/
def splitGoodPointEquiv (hMF : M.map (algebraMap K F) = ∏ i, (X - C (γ i)) ^ (m i+1)) :
    {x : E // aeval x M ≠ 0} ≃ {x : E // ∀ i, x ≠ algebraMap F E (γ i)} := by
  have h (x : E) : aeval x M ≠ 0 ↔ ∀ i, x ≠ algebraMap F E (γ i) :=
    (show aeval x M ≠ 0 ↔ aeval x (M.map (algebraMap K F)) ≠ 0 by
      rw [tameGood_tower K F]).trans ((tameGood_iff F γ m hMF x).trans
        (forall_congr' fun _ => ne_comm))
  exact { toFun := fun x => ⟨x.val, (h x.val).mp x.property⟩
          invFun := fun x => ⟨x.val, (h x.val).mpr x.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

omit [Fintype E] in
theorem splitGoodPointEquiv_val (hMF : M.map (algebraMap K F) = ∏ i, (X - C (γ i)) ^ (m i+1))
    (x : {x : E // aeval x M ≠ 0}) :
    (splitGoodPointEquiv K F E γ m hMF x).val = x.val := rfl

/-- The geometry and Euler trace now use the same labels at every digit,
including all repeated centres and k at infinity. -/
theorem splitPointBox_jointLabel
    (hMF : M.map (algebraMap K F) = ∏ i, (X - C (γ i)) ^ (m i+1)) (k : ℕ)
    (x : {x : E // aeval x M ≠ 0}) :
    splitPointBox F γ m hMF k x.val (by rw [tameGood_tower K F]; exact x.property) =
      TowerPort.jointLabel (fun i => algebraMap F E (γ i)) m k
        (splitGoodPointEquiv K F E γ m hMF x) := by
  apply Prod.ext
  · funext i
    apply Units.ext
    let z := splitGoodPointEquiv K F E γ m hMF x
    have ht : aeval x.val (M.map (algebraMap K F)) ≠ 0 := by
      rw [tameGood_tower K F]
      exact x.property
    have hn : algebraMap F E (γ i) ≠ x.val := (tameGood_iff F γ m hMF x.val).mp ht i
    change (tameLinear F (γ i) (m i) x.val hn).val =
      (truncLinUnit (m i) (z.property i)).val
    have hz : z.val = x.val := splitGoodPointEquiv_val K F E γ m hMF x
    calc
      _ = tameJet (algebraMap F E (γ i)) (m i) (X-C x.val) :=
        tameLinear_val F (γ i) (m i) x.val hn
      _ = AdjoinRoot.root (powerMod (m i)) +
          AdjoinRoot.of (powerMod (m i)) (algebraMap F E (γ i)) -
          AdjoinRoot.of (powerMod (m i)) x.val := tameJet_linear F (γ i) (m i) x.val
      _ = AdjoinRoot.mk (powerMod (m i)) (X + C (algebraMap F E (γ i) - z.val)) := by
        rw [hz, map_add, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
        change _ = _ + AdjoinRoot.of (powerMod (m i)) (_ - _)
        rw [map_sub]
        ring
      _ = _ := (IsUnit.unit_spec _).symm
  · rfl

end
end SuperPolyChar2.Part63

#print axioms SuperPolyChar2.Part63.splitGoodPointEquiv
#print axioms SuperPolyChar2.Part63.splitGoodPointEquiv_val
#print axioms SuperPolyChar2.Part63.splitPointBox_jointLabel

namespace SuperPolyChar2.Part63

open Polynomial Finset Part53RaySeries Part53RayEuler
open scoped Classical
noncomputable section

universe u
variable (K : Type*) (F E : Type u) [Field K] [Field F] [Field E]
  [Fintype K] [Fintype F] [Fintype E] [Algebra K F] [Algebra F E]
  [Algebra K E] [IsScalarTower K F E] [CharP F 2] [CharP E 2]
  {n k : ℕ} {M : K[X]} (γ : Fin n → F) (m : Fin n → ℕ)

/-- The native generic tower bound is applied to the exact original
Euler trace, with no conditional arithmetic input or lost top digits.
The remaining parameters only specify a sufficiently large finite
extension in which the fixed split modulus splits. -/
theorem splitHayesGoodLang_data_of_tower (hm : M.Monic) (hγ : Function.Injective γ)
    (hMF : M.map (algebraMap K F) = ∏ i, (X - C (γ i)) ^ (m i+1))
    (χ : Ray M k →* ℂ) (S : ℕ)
    (hE : Fintype.card E = S ^ 2) (hS : ∃ e, S = 2 ^ e)
    (hD : TowerPort.D (Fintype.card F) k m ^ 2 +
      6 * TowerPort.D (Fintype.card F) k m + 5 ≤ S) :
    Nonempty (SplitFiberData (-((rayWeight M k χ).trace (Module.finrank K E)).re)
      (Fintype.card E)
      ((2 * (TowerPort.D (Fintype.card F) k m : ℝ) + 4) * S + 2 * TowerPort.J (Fintype.card F) k m)
      M.natDegree) := by
  let : Fintype (SplitFiberBox F m k) := splitBoxFintype F m k
  let : Fintype (SplitFiberBox E m k) := splitBoxFintype E m k
  refine splitHayesGoodLang_data K F E γ m hm hγ hMF χ (by positivity) ?_
  dsimp only
  intro z
  exact TowerPort.joint_count_le (F := F) (fun i => algebraMap F E (γ i))
    ((algebraMap F E).injective.comp hγ) m k (splitGoodPointEquiv K F E γ m hMF)
    (fun x => splitPointBox F γ m hMF k x.val (by rw [tameGood_tower K F]; exact x.property))
    (splitPointBox_jointLabel K F E γ m hMF k) S hE hS hD z

end
end SuperPolyChar2.Part63

#print axioms SuperPolyChar2.Part63.splitHayesGoodLang_data_of_tower
