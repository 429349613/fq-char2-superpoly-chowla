import SuperPolyChar2.Part54CStripRectanglePhase

/-! # Low-degree additive subgroup and its actual binary dual support -/
namespace SuperPolyChar2.Part54CStripRectangleSupport
open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part25d1
open Part53FiniteGaussBinary Part54CBinaryFourier Part54CStripAffine
open scoped Classical
noncomputable section

local instance (a : ℕ) : Fintype (degreeLT F a) := fintypeDegreeLTK F a

def lowGroup (c : F[X]) (a : ℕ) : AddSubgroup (AdjoinRoot c) :=
  (degreeLT F a).toAddSubgroup.map (AdjoinRoot.mk c).toAddMonoidHom

noncomputable local instance {c : F[X]} [Fintype (AdjoinRoot c)] (a : ℕ) :
    Fintype (lowGroup c a) := Fintype.ofFinite _

theorem bounded_mk_injective {c : F[X]} (hc : c.Monic) {a : ℕ} (ha : a ≤ c.natDegree) :
    Function.Injective (fun x : degreeLT F a => AdjoinRoot.mk c x.val) := by
  intro x y H
  have hx : x.val ∈ degreeLT F c.natDegree := mem_degreeLT.mpr
    ((mem_degreeLT.mp x.2).trans_le (by exact_mod_cast ha))
  have hy : y.val ∈ degreeLT F c.natDegree := mem_degreeLT.mpr
    ((mem_degreeLT.mp y.2).trans_le (by exact_mod_cast ha))
  apply Subtype.ext
  simpa only [AdjoinRoot.modByMonicHom_mk,Part32a.modByMonic_eq_self_of_mem_degreeLTK hc hx,
    Part32a.modByMonic_eq_self_of_mem_degreeLTK hc hy] using
      congrArg (AdjoinRoot.modByMonicHom hc) H

def lowEquiv {c : F[X]} (hc : c.Monic) (a : ℕ) (ha : a ≤ c.natDegree) :
    degreeLT F a ≃ lowGroup c a := by
  let f : degreeLT F a → lowGroup c a := fun x => ⟨AdjoinRoot.mk c x.val,⟨x.val,x.2,rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y H
    exact bounded_mk_injective hc ha (congrArg Subtype.val H)
  · intro y
    obtain ⟨x,hx,E⟩ := y.2
    exact ⟨⟨x,hx⟩,Subtype.ext E⟩

theorem card_lowGroup {c : F[X]} [Fintype (AdjoinRoot c)]
    (hc : c.Monic) (a : ℕ) (ha : a ≤ c.natDegree) :
    Fintype.card (lowGroup c a) = 2^a := by
  rw [←Fintype.card_congr (lowEquiv hc a ha),card_degreeLTK]
  rfl

theorem phase_sign {c : F[X]} (hc : c.Monic) (hm : 0<c.natDegree) (x : AdjoinRoot c) :
    |phaseR x| = 1 := by
  obtain ⟨w,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [Part54CStripRectanglePhase.phase_top hc hm]
  simp [walshSign]
  split <;> norm_num

theorem annihilator_mk {c k : F[X]} (hc : c.Monic) (hm : 0<c.natDegree)
    (hk : k.natDegree<c.natDegree) (a : ℕ) (ha : a ≤ c.natDegree) :
    annihilates (lowGroup c a) phaseR (AdjoinRoot.mk c k) ↔
      k ∈ degreeLT F (c.natDegree-a) := by
  let ψ (z : F) := (walshSign z : ℝ)
  have h0 : ψ 0 = 1 := by simp [ψ,walshSign]
  have detect (z : F) (hz : z ≠ 0) : ∃ t : F, ψ (t*z) ≠ 1 := by
    refine ⟨1,?_⟩
    norm_num [ψ,walshSign,hz]
  rw [←Part54CStripAnnihilator.trivial_iff_mem_dual c k hc hm hk a ha ψ h0 detect]
  constructor
  · intro H x hx
    have E := H ⟨AdjoinRoot.mk c x,⟨x,hx,rfl⟩⟩
    change phaseR (AdjoinRoot.mk c k * AdjoinRoot.mk c x) = 1 at E
    rw [←map_mul,Part54CStripRectanglePhase.phase_top hc hm] at E
    exact E
  · intro H y
    obtain ⟨x,hx,E⟩ := y.2
    change AdjoinRoot.mk c x = (y:AdjoinRoot c) at E
    rw [←E,←map_mul,Part54CStripRectanglePhase.phase_top hc hm]
    exact H x hx

def fullEquiv {c : F[X]} (hc : c.Monic) :
    degreeLT F c.natDegree ≃ AdjoinRoot c :=
  Equiv.ofBijective (fun x => AdjoinRoot.mk c x.val) ⟨bounded_mk_injective hc le_rfl,by
    intro y
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨⟨p%ₘ c,Part32a.modByMonic_mem_degreeLTK hc p⟩,?_⟩
    have E := congrArg (AdjoinRoot.mk c) (modByMonic_add_div p c)
    simpa only [map_add,map_mul,AdjoinRoot.mk_self,zero_mul,add_zero] using E⟩

theorem card_residue {c : F[X]} [Fintype (AdjoinRoot c)] (hc : c.Monic) :
    Fintype.card (AdjoinRoot c) = 2^c.natDegree := by
  rw [←Fintype.card_congr (fullEquiv hc),card_degreeLTK]
  rfl

def dualEmbed {c : F[X]} (hc : c.Monic) (a : ℕ) (h : (AdjoinRoot c)ˣ) :
    degreeLT F (c.natDegree-a) ↪ AdjoinRoot c where
  toFun k := AdjoinRoot.mk c k.val * (↑h⁻¹ : AdjoinRoot c)
  inj' := fun _ _ E => bounded_mk_injective hc (Nat.sub_le _ _) ((Units.mul_left_inj h⁻¹).mp E)

theorem dualEmbed_zero {c : F[X]} (hc : c.Monic) (a : ℕ) (h : (AdjoinRoot c)ˣ) :
    dualEmbed hc a h 0 = 0 := by
  change AdjoinRoot.mk c 0 * (↑h⁻¹ : AdjoinRoot c) = 0
  rw [map_zero,zero_mul]

theorem annihilates_iff_range {c : F[X]} (hc : c.Monic) (hm : 0<c.natDegree)
    (a : ℕ) (ha : a ≤ c.natDegree) (h : (AdjoinRoot c)ˣ) (ξ : AdjoinRoot c) :
    annihilates (lowGroup c a) phaseR (ξ*(h:AdjoinRoot c)) ↔
      ∃ k, dualEmbed hc a h k = ξ := by
  let x := (fullEquiv hc).symm (ξ*(h:AdjoinRoot c))
  have hx : AdjoinRoot.mk c x.val = ξ*(h:AdjoinRoot c) := (fullEquiv hc).apply_symm_apply _
  have hxd : x.val.natDegree < c.natDegree := by
    by_cases H : x.val=0
    · simpa [H] using hm
    have E := mem_degreeLT.mp x.2
    rw [degree_eq_natDegree H] at E
    exact WithBot.coe_lt_coe.mp E
  rw [←hx,annihilator_mk hc hm hxd a ha]
  constructor
  · intro H
    refine ⟨⟨x.val,H⟩,?_⟩
    change AdjoinRoot.mk c x.val * (↑h⁻¹ : AdjoinRoot c) = ξ
    rw [hx,mul_assoc,←Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
  · rintro ⟨k,E⟩
    have H : AdjoinRoot.mk c k.val = AdjoinRoot.mk c x.val := by
      rw [hx,←E]
      change _ = AdjoinRoot.mk c k.val * (↑h⁻¹ : AdjoinRoot c)*(h:AdjoinRoot c)
      rw [mul_assoc,←Units.val_mul,inv_mul_cancel,Units.val_one,mul_one]
    let z : degreeLT F c.natDegree :=
      ⟨k.val,mem_degreeLT.mpr ((mem_degreeLT.mp k.2).trans_le (by exact_mod_cast Nat.sub_le c.natDegree a))⟩
    have E' : z=x := bounded_mk_injective hc le_rfl H
    have V : k.val=x.val := congrArg Subtype.val E'
    rw [←V]
    exact k.2

def indicator {c : F[X]} [Fintype (AdjoinRoot c)] (a : ℕ) (b : AdjoinRoot c)
    (h : (AdjoinRoot c)ˣ) (x : AdjoinRoot c) : ℝ :=
  if x ∈ affineImage (lowGroup c a) b h then 1 else 0

theorem indicator_transform_abs {c : F[X]} [Fintype (AdjoinRoot c)] (hc : c.Monic)
    (hm : 0<c.natDegree) (a : ℕ) (ha : a ≤ c.natDegree)
    (b : AdjoinRoot c) (h : (AdjoinRoot c)ˣ) (ξ : AdjoinRoot c) :
    |Part54CStripFourier.transform phaseR (indicator a b h) ξ| =
      if ∃ k, dualEmbed hc a h k = ξ then (2:ℝ)^a else 0 := by
  unfold indicator
  rw [transform_indicator_abs (lowGroup c a) phaseR (phaseR_add hc) (phase_sign hc hm),
    annihilates_iff_range hc hm a ha h,card_lowGroup hc a ha]
  push_cast
  rfl


end
end SuperPolyChar2.Part54CStripRectangleSupport
#print axioms SuperPolyChar2.Part54CStripRectangleSupport.annihilator_mk

#print axioms SuperPolyChar2.Part54CStripRectangleSupport.indicator_transform_abs
