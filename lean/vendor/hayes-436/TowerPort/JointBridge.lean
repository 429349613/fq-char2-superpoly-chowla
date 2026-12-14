/-
Part63 compatibility, isolated crosswalk for the full split ray.
Uses Ruiyi Zhang's Apache-2.0 HayesCharacters tower (see PORT-NOTICE.md).
-/
import TowerPort.NativeBridge

open Polynomial Finset SuperPolyChar2.Part63 SuperPolyChar2.Part53HayesUnits
  HayesCharacters.MomentBounds HayesCharacters.LangFiberCorrespondence HayesCharacters.TowerPoints

namespace TowerPort

noncomputable section
open Classical
universe u

variable {F E : Type u} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]

/-- The quotient is the same; evaluation at zero and extraction of the
zeroth coefficient need a proof. -/
theorem native_constant_eq (E : Type u) [Field E] [Fintype E] (k : ℕ) :
    HayesCharacters.MomentBounds.constant E k =
      SuperPolyChar2.Part53HayesUnits.constant (K := E) k := by
  apply DFunLike.ext
  intro z
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective z
  exact (HayesCharacters.MomentBounds.constant_mk E k P).trans
    (SuperPolyChar2.Part53HayesUnits.constant_mk k P).symm

/-- Identity on underlying units; inverse transports only the kernel proof. -/
def topEquiv (E : Type u) [Field E] [Fintype E] (k : ℕ) :
    oneUnits (K := E) k ≃ Top E k where
  toFun z := ⟨z.val, by
    change Units.map (HayesCharacters.MomentBounds.constant E k).toMonoidHom z.val = 1
    rw [native_constant_eq]
    exact z.property⟩
  invFun z := ⟨z.val, by
    change Units.map (SuperPolyChar2.Part53HayesUnits.constant (K := E) k).toMonoidHom z.val = 1
    rw [← native_constant_eq]
    exact z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem topClass_val (k : ℕ) (P : E[X]) (hP : P.Monic) :
    (topClass E k P hP).val = (reverseUnit k hP).val := by
  apply Units.ext
  unfold topClass
  rw [topOfConstOne_val]
  exact (reverseUnit_coe k hP).symm

def jointLabel {n : ℕ} (γ : Fin n → E) (m : Fin n → ℕ) (k : ℕ)
    (x : {x : E // ∀ i : Fin n, x ≠ γ i}) : SplitFiberBox E m k :=
  (fun i => truncLinUnit (m i) (x.property i), reverseUnit k (monic_X_sub_C x.val))

def jointTransport {n : ℕ} (m : Fin n → ℕ) (k : ℕ) :
    SplitFiberBox E m k ≃ ((∀ i : Fin n, (Truncated E (m i))ˣ) × Top E k) :=
  Equiv.prodCongr (Equiv.refl _) (topEquiv E k)

theorem joint_twist_le (p f : ℕ) [Fact p.Prime] [CharP E p]
    (hF : Fintype.card F = p ^ f) {n : ℕ} (γ : Fin n → E) (m : Fin n → ℕ) (k : ℕ)
    (c : SplitFiberBox E m k) (x : {x : E // ∀ i : Fin n, x ≠ γ i})
    [Fintype (SplitFiberBox E m k)] [∀ i : Fin n, Fintype (Truncated E (m i))ˣ]
    [Fintype (Top E k)] :
    (univ.filter fun y => splitFiberSolution F (jointLabel γ m k x) c y).card ≤
      splitLangCount p f γ m k (jointTransport m k c) x.val x.property := by
  unfold splitLangCount
  refine Finset.card_le_card_of_injOn (jointTransport m k) ?_ (jointTransport m k).injective.injOn
  intro y h
  have hy := (mem_filter.mp h).2
  refine mem_filter.mpr ⟨mem_univ _, fun i => ?_, ?_⟩
  · change frobTruncUnits E p f (m i) (y.1 i) *
      (show (Truncated E (m i))ˣ from y.1 i)⁻¹ =
      truncLinUnit (m i) (x.property i) * (show (Truncated E (m i))ˣ from c.1 i)⁻¹
    rw [native_frob_units_eq p f hF]
    change Units.map (truncFiberFrob F E (m i)).toMonoidHom (y.1 i) * (y.1 i)⁻¹ =
      (jointLabel γ m k x).1 i * (c.1 i)⁻¹
    rw [hy.1 i, mul_inv_cancel_right]
  · apply Subtype.ext
    change frobTruncUnits E p f k y.2.val * (show (Truncated E k)ˣ from y.2.val)⁻¹ =
      (topClass E k (X - C x.val) (monic_X_sub_C x.val)).val *
        (show (Truncated E k)ˣ from c.2.val)⁻¹
    rw [native_frob_units_eq p f hF, topClass_val]
    change Units.map (truncFiberFrob F E k).toMonoidHom y.2.val * y.2.val⁻¹ =
      (jointLabel γ m k x).2.val * c.2.val⁻¹
    rw [hy.2, mul_inv_cancel_right]

/-- Actual norm fibres over the full split ray, k arbitrary. No claim that
the norm to the nonsplit original ring is surjective. -/
theorem native_joint_fiber_card_le (p f : ℕ) [Fact p.Prime] [CharP E p]
    (hF : Fintype.card F = p ^ f) {n : ℕ} (γ : Fin n → E) (hγ : Function.Injective γ)
    (m : Fin n → ℕ) (k : ℕ) (g : SplitFiberBox F m k)
    (S : ℕ) (hE : Fintype.card E = S ^ 2) (hS : ∃ e, S = p ^ e)
    (hD : D (p ^ f) k m ^ 2 + 6 * D (p ^ f) k m + 5 ≤ S) :
    Nat.card (SplitFiberBox F m k) *
      (univ.filter fun x => splitBoxNormBase F E m k (jointLabel γ m k x) = g).card ≤
        S ^ 2 + (2 * D (p ^ f) k m + 4) * S + 2 * J (p ^ f) k m := by
  let : Fintype (SplitFiberBox E m k) := splitBoxFintype E m k
  let : ∀ i : Fin n, Fintype (Truncated E (m i))ˣ :=
    fun i => Fintype.ofEquiv _ (wildUnitEquiv E (m i)).symm
  let : Fintype (Top E k) :=
    Fintype.ofEquiv _ ((wildTopEquiv E k).symm.trans (topEquiv E k))
  let B := univ.filter fun x => splitBoxNormBase F E m k (jointLabel γ m k x) = g
  by_cases hb : B.Nonempty
  · obtain ⟨x₀,h₀⟩ := hb
    let c := jointLabel γ m k x₀
    have hg : splitBoxNormBase F E m k c = g := (mem_filter.mp h₀).2
    rw [← hg, splitFiberBox_card, splitBoxNormBase_count F univ (jointLabel γ m k) c]
    exact (Finset.sum_le_sum (fun x _ => joint_twist_le p f hF γ m k c x)).trans
      (sum_splitLang_le p f (algebraMap F E) hF γ hγ m k (jointTransport m k c) S hE hS hD)
  · have hzero : B.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hb)
    change _ * B.card ≤ _
    rw [hzero, mul_zero]
    exact Nat.zero_le _

theorem native_joint_labelled_le (p f : ℕ) [Fact p.Prime] [CharP E p]
    (hF : Fintype.card F = p ^ f) {n : ℕ} (γ : Fin n → E) (hγ : Function.Injective γ)
    (m : Fin n → ℕ) (k : ℕ) [Fintype (SplitFiberBox F m k)] (g : SplitFiberBox F m k)
    (S : ℕ) (hE : Fintype.card E = S ^ 2) (hS : ∃ e, S = p ^ e)
    (hD : D (p ^ f) k m ^ 2 + 6 * D (p ^ f) k m + 5 ≤ S) :
    labelledFiberCard univ (fun x => splitBoxNormBase F E m k (jointLabel γ m k x)) g ≤
      ((S : ℝ) ^ 2 + (2 * (D (p ^ f) k m : ℝ) + 4) * S + 2 * J (p ^ f) k m) /
        (Fintype.card (SplitFiberBox F m k) : ℝ) := by
  have h := native_joint_fiber_card_le p f hF γ hγ m k g S hE hS hD
  rw [Nat.card_eq_fintype_card] at h
  apply (le_div_iff₀ (by exact_mod_cast (Fintype.card_pos :
    0 < Fintype.card (SplitFiberBox F m k)))).mpr
  rw [mul_comm]
  unfold labelledFiberCard
  have hcast := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hcast
  refine le_trans (le_of_eq ?_) hcast
  apply congrArg (fun A : Finset {x : E // ∀ i : Fin n, x ≠ γ i} =>
    (Fintype.card (SplitFiberBox F m k) : ℝ) * (A.card : ℝ))
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ]

end
end TowerPort

#print axioms TowerPort.native_constant_eq
#print axioms TowerPort.topEquiv
#print axioms TowerPort.topClass_val
#print axioms TowerPort.joint_twist_le
#print axioms TowerPort.native_joint_fiber_card_le
#print axioms TowerPort.native_joint_labelled_le
