import SuperPolyChar2.Part63CompactAxisBlocks

/-!
# Compact long-axis cross term: a single shared derivative fibre

For the actual ordered unequal Q pairs, exchange the full X₀-sum with
the coefficient blocks before reparametrizing X₀. Both rows have the
same U and the same short variable x. Only the three outer gates, the
prime-axis mask and the witness coefficient are frozen. Both Möbius
signs and both short tags remain inside a single signed sum.
-/

namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Part32a
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {d l a J k r m : ℕ} {π : K[X]}

def compactAxisSection (π : K[X]) (a : ℕ) (U : MonicDegK K k) : MonicDegK K a :=
  if h : ∃ Z : MonicDegK K a, axisD π Z.val = U.val then h.choose
  else ⟨X^a,monic_X_pow a,natDegree_X_pow a⟩

/-- One prime axis suffices; no need to choose a second prime of degree r.
This includes m=0. -/
theorem compact_axis_single_equiv (hp : IsMonicOfDegree π r) (hs : Squarefree π)
    (hm : r+2*m = a+1) (hk : r+a = 2*k+1) :
    ∃ e : MonicDegK K k × degreeLT K m ≃ MonicDegK K a,
      ∀ U x, axisD π (e (U,x)).val = U.val ∧
        (e (U,x)).val = (compactAxisSection π a U).val + π*x.val^2 := by
  have hF (Z : MonicDegK K a) : IsMonicOfDegree Z.val a := ⟨Z.property.2,Z.property.1⟩
  have hU (Z : MonicDegK K a) : (axisD π Z.val).Monic ∧ (axisD π Z.val).natDegree = k := by
    have hd : (π * Z.val).natDegree = 2*k+1 := (hp.mul (hF Z)).natDegree_eq.trans hk
    have ht := axisD_monic_and_deg_of_odd_prod hp.monic Z.property.1 hd
    exact ⟨ht.1,ht.2.1⟩
  let U : MonicDegK K a → MonicDegK K k := fun Z => ⟨axisD π Z.val,hU Z⟩
  have hfib (Z : MonicDegK K a) :
      ∃ x : degreeLT K m, Z.val = (compactAxisSection π a (U Z)).val + π*x.val^2 := by
    apply (axisD_monic_fiber_iff hp hs hm (hF Z) (hF _)).mp
    have hex : ∃ Y : MonicDegK K a, axisD π Y.val = (U Z).val := ⟨Z,rfl⟩
    unfold compactAxisSection
    rw [dite_eq_left hex]
    exact hex.choose_spec.symm
  let R : MonicDegK K a → MonicDegK K k × degreeLT K m :=
    fun Z => (U Z,(hfib Z).choose)
  have hrec (Z : MonicDegK K a) :
      Z.val = (compactAxisSection π a (R Z).1).val + π*(R Z).2.val^2 :=
    (hfib Z).choose_spec
  have hi : Function.Injective R := by
    intro Z W h
    apply Subtype.ext
    rw [hrec Z,h,hrec W]
  have hcard : Fintype.card (MonicDegK K a) =
      Fintype.card (MonicDegK K k × degreeLT K m) := by
    rw [Fintype.card_prod,card_monicDegK,card_monicDegK,card_degreeLTK,← pow_add,
      show k+m=a by omega]
  let e := Equiv.ofBijective R ((Fintype.bijective_iff_injective_and_card R).mpr ⟨hi,hcard⟩)
  refine ⟨e.symm,?_⟩
  intro V x
  have hv : R (e.symm (V,x)) = (V,x) := e.apply_symm_apply _
  refine ⟨congrArg (fun z => z.1.val) hv,?_⟩
  exact (hrec _).trans (by rw [hv])

theorem compact_axis_section_spec (hp : IsMonicOfDegree π r) (hs : Squarefree π)
    (hm : r+2*m = a+1) (hk : r+a = 2*k+1) (U : MonicDegK K k) :
    axisD π (compactAxisSection π a U).val = U.val := by
  obtain ⟨e,he⟩ := compact_axis_single_equiv hp hs hm hk
  obtain ⟨hx,hy⟩ := he U 0
  simpa only [hy,Submodule.coe_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using hx

/-- The fibre representative for F and its exact displacement. -/
def compactAxisFibreStart (s Q h M π : K[X]) (a : ℕ) (U : MonicDegK K k) : K[X] :=
  s^2*Q*(compactAxisSection π a U).val + (compactAxisLift (s^2*Q) h M).2

def compactAxisFibreF (s Q h M π : K[X]) (a : ℕ) (U : MonicDegK K k) (x : K[X]) : K[X] :=
  compactAxisFibreStart s Q h M π a U + s^2*Q*π*x^2

/-- This factor is constant in x, including the zero-weight conditions.
In particular no polynomial factor of h was inserted in a frozen modulus. -/
def compactAxisFrozen (ρ : Fin J → ℕ) (β : K[X] → ℂ)
    (s Q h M π : K[X]) (a : ℕ) (U : MonicDegK K k) : ℂ :=
  let D := s^2*Q
  let e := (compactAxisLift D h M).2
  let F := compactAxisFibreStart s Q h M π a U
  if Squarefree Q ∧ IsCoprime D M ∧ IsCoprime (D*M) h then
    β D * (if π ∣ D*F*h then 0 else axisDivisorCount ρ D (longConductor π s Q e U.val)) /
      (compactWitnessDensity ρ D : ℂ)
  else 0

def compactAxisLeaf (tag : K[X] → K[X] → ℂ) (s Q h M π : K[X])
    (a : ℕ) (U : MonicDegK K k) (x : K[X]) : ℂ :=
  let F := compactAxisFibreF s Q h M π a U x
  (muK F : ℂ) * tag M F

theorem compact_axis_fibre_F (s Q h M π : K[X]) (a : ℕ) (U : MonicDegK K k)
    (x : K[X]) :
    s^2*Q*((compactAxisSection π a U).val+π*x^2)+(compactAxisLift (s^2*Q) h M).2 =
      compactAxisFibreF s Q h M π a U x := by
  unfold compactAxisFibreF compactAxisFibreStart
  ring

theorem compact_axis_fibre_mask (s Q h M π : K[X]) (a : ℕ) (U : MonicDegK K k)
    (x : K[X]) :
    π ∣ s^2*Q*compactAxisFibreF s Q h M π a U x*h ↔
      π ∣ s^2*Q*compactAxisFibreStart s Q h M π a U*h := by
  unfold compactAxisFibreF
  rw [mul_add,add_mul]
  exact dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
    (dvd_mul_left π _) _) _) _)

/-- The moving-target gates are retained and the whole U-layer uses the
same intercept for every short x. -/
theorem compact_axis_signed_factor (ρ : Fin J → ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s Q h M : K[X])
    (hp : IsMonicOfDegree π r) (hs : Squarefree π)
    (hm : r+2*m = a+1) (hk : r+a = 2*k+1) (U : MonicDegK K k) (x : K[X]) :
    compactSignedQ ρ β tag s Q h M ((compactAxisSection π a U).val+π*x^2) π =
      compactAxisFrozen ρ β s Q h M π a U * compactAxisLeaf tag s Q h M π a U x := by
  have hU : axisD π ((compactAxisSection π a U).val+π*x^2) = U.val :=
    ((axisD_fiber_iff hs).mpr ⟨x,rfl⟩).trans (compact_axis_section_spec hp hs hm hk U)
  have hc := longConductor_eq_axisD π s Q (compactAxisLift (s^2*Q) h M).2
    ((compactAxisSection π a U).val+π*x^2)
  rw [hU,compact_axis_fibre_F] at hc
  unfold compactSignedQ compactAxisFrozen compactAxisLeaf
  dsimp only
  rw [compact_axis_fibre_F,← hc,compact_axis_fibre_mask]
  split
  · ring
  · exact (zero_mul _).symm

/-- The two signs still share one short variable. No absolute values,
decoupling, or local estimate have been used. -/
def compactAxisJointLeaf (tag : K[X] → K[X] → ℂ) (s Q₀ Q₁ h M π : K[X])
    (a m : ℕ) (U : MonicDegK K k) : ℂ :=
  ∑ x : degreeLT K m, compactAxisLeaf tag s Q₀ h M π a U x.val *
    star (compactAxisLeaf tag s Q₁ h M π a U x.val)

def compactAxisCrossRay (ρ : Fin J → ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s Q₀ Q₁ h M π : K[X])
    (a m : ℕ) (U : MonicDegK K k) : ℝ :=
  (compactAxisFrozen ρ β s Q₀ h M π a U * star (compactAxisFrozen ρ β s Q₁ h M π a U) *
    compactAxisJointLeaf tag s Q₀ Q₁ h M π a m U).re

theorem compact_axis_pair_signed (ρ : Fin J → ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s Q₀ Q₁ h M : K[X])
    (hp : IsMonicOfDegree π r) (hs : Squarefree π)
    (hm : r+2*m = a+1) (hk : r+a = 2*k+1) :
    (∑ Z : MonicDegK K a, (compactSignedQ ρ β tag s Q₀ h M Z.val π *
      star (compactSignedQ ρ β tag s Q₁ h M Z.val π)).re) =
      ∑ U : MonicDegK K k, compactAxisCrossRay ρ β tag s Q₀ Q₁ h M π a m U := by
  obtain ⟨e,he⟩ := compact_axis_single_equiv hp hs hm hk
  rw [← e.sum_comp (fun Z => (compactSignedQ ρ β tag s Q₀ h M Z.val π *
      star (compactSignedQ ρ β tag s Q₁ h M Z.val π)).re),Fintype.sum_prod_type]
  refine sum_congr rfl fun U _ => ?_
  rw [compactAxisCrossRay,compactAxisJointLeaf,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [(he U x).2,compact_axis_signed_factor ρ β tag s Q₀ h M hp hs hm hk,
    compact_axis_signed_factor ρ β tag s Q₁ h M hp hs hm hk,star_mul]
  apply congrArg Complex.re
  ring

/-- Nonzero signed contribution implies common-row support, not just
possibly different witnesses for each of the two coefficients. -/
theorem compact_axis_cross_support {ρ : Fin J → ℕ} {β : K[X] → ℂ}
    {tag : K[X] → K[X] → ℂ} {s Q₀ Q₁ h M : K[X]} {U : MonicDegK K k}
    (hp : IsMonicOfDegree π r) (hs : Squarefree π)
    (hm : r+2*m = a+1) (hk : r+a = 2*k+1)
    (hn : compactAxisCrossRay ρ β tag s Q₀ Q₁ h M π a m U ≠ 0) :
    ∃ x : degreeLT K m, ∃ Z : MonicDegK K a,
      Z.val = (compactAxisSection π a U).val + π*x.val^2 ∧
      compactSignedQ ρ β tag s Q₀ h M Z.val π ≠ 0 ∧
      compactSignedQ ρ β tag s Q₁ h M Z.val π ≠ 0 := by
  obtain ⟨e,he⟩ := compact_axis_single_equiv hp hs hm hk
  by_contra hbad
  apply hn
  rw [compactAxisCrossRay,compactAxisJointLeaf,mul_sum,Complex.re_sum]
  refine sum_eq_zero fun x _ => ?_
  have ht : compactSignedQ ρ β tag s Q₀ h M (e (U,x)).val π *
      star (compactSignedQ ρ β tag s Q₁ h M (e (U,x)).val π) = 0 := by
    by_cases hz : compactSignedQ ρ β tag s Q₀ h M (e (U,x)).val π = 0
    · rw [hz,zero_mul]
    · have hz' : compactSignedQ ρ β tag s Q₁ h M (e (U,x)).val π = 0 := by
        by_contra hh
        exact hbad ⟨x,e (U,x),(he U x).2,hz,hh⟩
      rw [hz',star_zero,mul_zero]
  rw [(he U x).2,compact_axis_signed_factor ρ β tag s Q₀ h M hp hs hm hk,
    compact_axis_signed_factor ρ β tag s Q₁ h M hp hs hm hk,star_mul] at ht
  refine Eq.trans ?_ (congrArg Complex.re ht)
  apply congrArg Complex.re
  ring

variable {b : ℕ}

private theorem compact_cross_point (ρ : Fin J → ℕ) (d r : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (h : K[X]) (s : MonicDegK K b) (M : MonicDegK K l) (Z : MonicDegK K a)
    (u : degreeLT K l) (π : K[X]) :
    compactBlockWeight K d l a r b *
      compactBlockCross ρ d β tag h (l:=l) (a:=a) ⟨b,s,M,Z,u,π⟩ =
      (∑ Q₀ ∈ compactQClass M u (d-2*b), ∑ Q₁ ∈ (compactQClass M u (d-2*b)).erase Q₀,
        (compactSignedQ ρ β tag s.val Q₀.val h M.val Z.val π *
          star (compactSignedQ ρ β tag s.val Q₁.val h M.val Z.val π)).re) /
        ((qK K:ℝ)^(d+l+a) * (Iq K r:ℝ) * (qK K:ℝ)^(d-2*b-l)) := by
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  unfold compactBlockWeight compactBlockCross
  dsimp only
  rw [div_mul_div_comm, sq,show ∀ x y : ℝ, x * (y*y) = y * (x*y) by intros; ring]
  exact mul_div_mul_left _ _ (pow_pos hq _).ne'

/-- Actual unequal Q pairs, with ordered summation, the original
normalization, and a joint short signed sum inside each U. -/
def compactAxisOffDiagonal (ρ : Fin J → ℕ) (S : Finset ℕ) (d l a r k m : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X]) : ℝ :=
  ∑ b ∈ S, ∑ s : MonicDegK K b, ∑ M : MonicDegK K l, ∑ u : degreeLT K l,
    ∑ π ∈ monicIrredFinsetK K r, ∑ Q₀ ∈ compactQClass M u (d-2*b),
      ∑ Q₁ ∈ (compactQClass M u (d-2*b)).erase Q₀,
        (∑ U : MonicDegK K k,
          compactAxisCrossRay ρ β tag s.val Q₀.val Q₁.val h M.val π a m U) /
          ((qK K:ℝ)^(d+l+a) * (Iq K r:ℝ) * (qK K:ℝ)^(d-2*b-l))

theorem compact_axis_cross_identity (ρ : Fin J → ℕ) (S : Finset ℕ) (d l : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X])
    (hm : r+2*m = a+1) (hk : r+a = 2*k+1) :
    (∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1 *
      compactBlockCross ρ d β tag h i) =
      compactAxisOffDiagonal ρ S d l a r k m β tag h := by
  rw [compactAxisBlocks,sum_sigma,compactAxisOffDiagonal]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun M _ => ?_
  simp only [sum_product,compact_cross_point,sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun π hπ => ?_
  obtain ⟨hp,hd,hi⟩ := mem_monicIrredFinsetK.mp hπ
  rw [sum_comm]
  refine sum_congr rfl fun Q₀ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Q₁ _ => ?_
  rw [← sum_div,← sum_div]
  exact congrArg (fun x : ℝ => x / _)
    (compact_axis_pair_signed ρ β tag s.val Q₀.val Q₁.val h M.val
      ⟨hd,hp⟩ hi.squarefree hm hk)

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.compact_axis_single_equiv
#print axioms SuperPolyChar2.Part63.compact_axis_section_spec
#print axioms SuperPolyChar2.Part63.compact_axis_fibre_F
#print axioms SuperPolyChar2.Part63.compact_axis_fibre_mask
#print axioms SuperPolyChar2.Part63.compact_axis_signed_factor
#print axioms SuperPolyChar2.Part63.compact_axis_pair_signed
#print axioms SuperPolyChar2.Part63.compact_axis_cross_support
#print axioms SuperPolyChar2.Part63.compact_cross_point
#print axioms SuperPolyChar2.Part63.compact_axis_cross_identity
