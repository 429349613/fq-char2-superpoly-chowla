import SuperPolyChar2.Part32aAxisFrobeniusAndXC
import SuperPolyChar2.Part63WitnessVariance
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Ring

/-! Geometry of the paired Frobenius axes in characteristic two.
A single squarefree axis has kernel consisting of its square translations.
For distinct monic irreducibles the *joint* kernel is zero, in all degrees;
the two families of translations supply separate free coordinates. -/

namespace SuperPolyChar2.Part63

open Polynomial Char2Chowla.Part27a1 SuperPolyChar2.Part32a

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Cramer's formula in squared coordinates. The only obstruction to
recovering F from its two rows is a vanishing determinant. -/
theorem axisD_reconstruction (p t F : K[X]) :
    (axisDet p t)^2 * F = p * (axisD t F)^2 + t * (axisD p F)^2 := by
  have hd : axisDet p t = axisD p t := (axisD_eq p t).symm
  rw [hd]
  unfold axisD
  simp only [← derivative_eq_split1K_sq, derivative_mul]
  have hz : p * t * derivative F + p * t * derivative F = 0 := add_self_polyK _
  linear_combination -hz

theorem axisD_pair_injective_of_det {p t : K[X]} (hΔ : axisDet p t ≠ 0) :
    Function.Injective (fun F : K[X] => (axisD p F, axisD t F)) := by
  intro F G h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  apply mul_left_cancel₀ (pow_ne_zero 2 hΔ)
  rw [axisD_reconstruction, axisD_reconstruction, h₁, h₂]

theorem axisD_pair_injective {p t : K[X]} (hp : p.Monic) (hp' : Irreducible p)
    (ht : t.Monic) (ht' : Irreducible t) (hne : p ≠ t) :
    Function.Injective (fun F : K[X] => (axisD p F, axisD t F)) :=
  axisD_pair_injective_of_det (axisDet_ne_zero_of_monic_irred_ne hp hp' ht ht' hne)

/-- No degree cut is imposed in the single-axis kernel. -/
theorem axisD_fiber_iff {p F G : K[X]} (hp : Squarefree p) :
    axisD p F = axisD p G ↔ ∃ y : K[X], F = G + p * y^2 := by
  constructor
  · intro h
    have hz : axisD p (F-G) = 0 := by
      rw [CharTwo.sub_eq_add, axisD_add, h, CharTwo.add_self_eq_zero]
    have he : p * (F-G) = (axisE p (F-G))^2 := by
      simpa [hz] using axis_frob_identity p (F-G)
    have hd : p ∣ axisE p (F-G) :=
      (hp.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp ⟨_, he.symm⟩
    obtain ⟨y,hy⟩ := hd
    refine ⟨y, ?_⟩
    rw [add_comm, ← sub_eq_iff_eq_add]
    apply mul_left_cancel₀ hp.ne_zero
    rw [he, hy]
    ring
  · rintro ⟨y,rfl⟩
    exact axisD_add_pi_mul_sq p G y

/-- The two translations add independent coordinates, with the same
determinant on the two rows. The order is t·u² then p·v². -/
theorem axisD_pair_translate (p t F u v : K[X]) :
    let Y := F + (t * u^2 + p * v^2)
    axisD p Y = axisD p F + axisDet p t * u ∧
      axisD t Y = axisD t F + axisDet p t * v := by
  dsimp only
  rw [← add_assoc]
  constructor
  · rw [axisD_add_pi_mul_sq, axisD_add_other_pi_mul_sq]
  · rw [axisD_add_other_pi_mul_sq, axisD_add_pi_mul_sq, axisDet_symm t p]

omit [Fintype K] [CharP K 2] in
theorem axis_shift_mem_degreeLT {p : K[X]} {r a m : ℕ}
    (hp : IsMonicOfDegree p r) (hm : r + 2*m = a + 1) (u : degreeLT K m) :
    p * u.val^2 ∈ degreeLT K a := by
  by_cases hu : u.val = 0
  · simp [hu]
  have hlt := natDegree_lt_of_mem_degreeLTK u.property hu
  apply mem_degreeLTK_of_natDegree_lt
  rw [natDegree_mul hp.ne_zero (pow_ne_zero 2 hu), hp.natDegree_eq, natDegree_pow]
  omega

/-- On an actual monic box with a+r odd, the free translation is exactly
the degree-<m box, not merely an upper bound for it. -/
theorem axisD_monic_fiber_iff {p F G : K[X]} {r a m : ℕ}
    (hp : IsMonicOfDegree p r) (hs : Squarefree p)
    (hm : r + 2*m = a + 1) (hF : IsMonicOfDegree F a) (hG : IsMonicOfDegree G a) :
    axisD p F = axisD p G ↔ ∃ u : degreeLT K m, F = G + p * u.val^2 := by
  rw [axisD_fiber_iff hs]
  constructor
  · rintro ⟨u,hu⟩
    have hmemb : u ∈ degreeLT K m := by
      by_cases h0 : u = 0
      · simp [h0]
      have he : F-G = p * u^2 := by rw [hu, add_sub_cancel_left]
      have ha : a ≠ 0 := by
        intro ha
        subst a
        rw [isMonicOfDegree_zero_iff.mp hF, isMonicOfDegree_zero_iff.mp hG,
          sub_self] at he
        exact mul_ne_zero hp.ne_zero (pow_ne_zero 2 h0) he.symm
      have hlt := hF.natDegree_sub_lt ha hG
      rw [he, natDegree_mul hp.ne_zero (pow_ne_zero 2 h0), hp.natDegree_eq,
        natDegree_pow] at hlt
      exact mem_degreeLTK_of_natDegree_lt (by omega)
    exact ⟨⟨u,hmemb⟩,hu⟩
  · rintro ⟨u,hu⟩
    exact ⟨u.val,hu⟩

/-- Splitting a finite additive group along an injective additive map. This
also fixes labels of any chosen type of the right size, so distinct pairs
may use a common label space without identifying their actual quotients. -/
private theorem split_additive_box {Z W C : Type*} [AddCommGroup Z] [AddCommGroup W]
    [Fintype Z] [Fintype W] [Fintype C] (f : W →+ Z) (hf : Function.Injective f)
    (hcard : Fintype.card C * Fintype.card W = Fintype.card Z) :
    ∃ s : C → Z, ∃ e : C × W ≃ Z, ∀ c w, e (c,w) = s c + f w := by
  classical
  let H := f.range
  let q : Z →+ Z ⧸ H := QuotientAddGroup.mk' H
  have hq : Function.Surjective q := QuotientAddGroup.mk'_surjective H
  choose rep hrep using hq
  have hz (w : W) : q (f w) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (show f w ∈ H from ⟨w,rfl⟩)
  let φ : (Z ⧸ H) × W → Z := fun z => rep z.1 + f z.2
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨i,u⟩ ⟨j,v⟩ h
      change rep i + f u = rep j + f v at h
      have hij := congrArg q h
      rw [map_add, map_add, hrep, hrep, hz, hz, add_zero, add_zero] at hij
      subst j
      exact Prod.ext rfl (hf (add_left_cancel h))
    · intro z
      have hh : z - rep (q z) ∈ H := by
        apply (QuotientAddGroup.eq_zero_iff _).mp
        change q (z - rep (q z)) = 0
        rw [map_sub, hrep, sub_self]
      obtain ⟨w,hw⟩ := hh
      refine ⟨(q z,w), ?_⟩
      change rep (q z) + f w = z
      rw [hw, add_comm, sub_add_cancel]
  let _ : Fintype (Z ⧸ H) := Fintype.ofSurjective q (QuotientAddGroup.mk'_surjective H)
  let e₀ := Equiv.ofBijective φ hφ
  have hcount := Fintype.card_congr e₀
  rw [Fintype.card_prod] at hcount
  have hc : Fintype.card C = Fintype.card (Z ⧸ H) :=
    Nat.eq_of_mul_eq_mul_right Fintype.card_pos (hcard.trans hcount.symm)
  let k := Fintype.equivOfCardEq hc
  refine ⟨rep ∘ k, (k.prodCongr (Equiv.refl W)).trans e₀, ?_⟩
  intro c w
  rfl

/-- A uniform degree-a monic sample is exactly a common label of r−1 field
coordinates and two independent degree-<m variables. No irreducibility is
needed beyond the nonvanishing of the indicated determinant. -/
theorem axisD_matched_product {p t : K[X]} {r a m : ℕ}
    (hp : IsMonicOfDegree p r) (ht : IsMonicOfDegree t r)
    (hΔ : axisDet p t ≠ 0) (hr : 0 < r) (hm : r + 2*m = a + 1) :
    ∃ base : degreeLT K (r-1) → MonicDegK K a,
      ∃ e : degreeLT K (r-1) × degreeLT K m × degreeLT K m ≃ MonicDegK K a,
      ∀ g u v,
        (e (g,u,v)).val = (base g).val + (t * u.val^2 + p * v.val^2) ∧
        axisD p (e (g,u,v)).val = axisD p (base g).val + axisDet p t * u.val ∧
        axisD t (e (g,u,v)).val = axisD t (base g).val + axisDet p t * v.val := by
  let _ := fintypeDegreeLTK K (r-1)
  let _ := fintypeDegreeLTK K m
  let _ := fintypeDegreeLTK K a
  let f : degreeLT K m × degreeLT K m →+ degreeLT K a := {
    toFun := fun uv => ⟨t * uv.1.val^2 + p * uv.2.val^2,
      (degreeLT K a).add_mem (axis_shift_mem_degreeLT ht hm uv.1)
        (axis_shift_mem_degreeLT hp hm uv.2)⟩
    map_zero' := by
      apply Subtype.ext
      change t * (0 : K[X])^2 + p * (0 : K[X])^2 = 0
      simp
    map_add' := by
      rintro ⟨u,v⟩ ⟨s,w⟩
      apply Subtype.ext
      change t * (u.val+s.val)^2 + p * (v.val+w.val)^2 =
        (t * u.val^2 + p * v.val^2) + (t * s.val^2 + p * w.val^2)
      rw [CharTwo.add_sq, CharTwo.add_sq]
      ring }
  have hf : Function.Injective f := by
    rintro ⟨u,v⟩ ⟨s,w⟩ huv
    have eq := congrArg Subtype.val huv
    change t * u.val^2 + p * v.val^2 = t * s.val^2 + p * w.val^2 at eq
    have h₁ := axisD_pair_translate p t 0 u.val v.val
    have h₂ := axisD_pair_translate p t 0 s.val w.val
    dsimp only at h₁ h₂
    rw [eq] at h₁
    exact Prod.ext
      (Subtype.ext (mul_left_cancel₀ hΔ (add_left_cancel (h₁.1.symm.trans h₂.1))))
      (Subtype.ext (mul_left_cancel₀ hΔ (add_left_cancel (h₁.2.symm.trans h₂.2))))
  have hc : Fintype.card (degreeLT K (r-1)) *
      Fintype.card (degreeLT K m × degreeLT K m) = Fintype.card (degreeLT K a) := by
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, card_degreeLTK,
      ← pow_add, ← pow_add, show r - 1 + (m + m) = a by omega]
  obtain ⟨s,e,he⟩ := split_additive_box f hf hc
  let ψ := degreeLTEquivMonicDegK K a
  refine ⟨ψ ∘ s, e.trans ψ, ?_⟩
  intro g u v
  simp only [Function.comp_apply, Equiv.trans_apply]
  have hrow : (ψ (e (g,(u,v)))).val = (ψ (s g)).val + (t * u.val^2 + p * v.val^2) := by
    rw [he]
    change X^a + ((s g).val + (t * u.val^2 + p * v.val^2)) = (X^a + (s g).val) + _
    rw [add_assoc]
  rw [hrow]
  exact ⟨rfl, axisD_pair_translate p t (ψ (s g)).val u.val v.val⟩

open Finset
open scoped BigOperators
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

set_option maxHeartbeats 1500000 in
/-- Specialization of the finite product rule to the actual polynomial
axes. One choice of base works simultaneously for all real weights and
all reference means, including the centered indicator of a witness. -/
theorem axisD_matched_covariance {p t : K[X]} {r a m : ℕ}
    (hp : IsMonicOfDegree p r) (ht : IsMonicOfDegree t r)
    (hp' : Irreducible p) (ht' : Irreducible t) (hne : p ≠ t)
    (hr : 0 < r) (hm : r + 2*m = a + 1) :
    ∃ base : degreeLT K (r-1) → MonicDegK K a,
      ∀ (f g : K[X] → ℝ) (c : ℝ),
      (𝔼 F : MonicDegK K a, (f (axisD p F.val) - c) * (g (axisD t F.val) - c)) =
        𝔼 l : degreeLT K (r-1),
          (𝔼 u : degreeLT K m, (f (axisD p (base l).val + axisDet p t * u.val) - c)) *
          (𝔼 v : degreeLT K m, (g (axisD t (base l).val + axisDet p t * v.val) - c)) := by
  classical
  obtain ⟨base,e,he⟩ := axisD_matched_product hp ht
    (axisDet_ne_zero_of_monic_irred_ne hp.monic hp' ht.monic ht' hne) hr hm
  refine ⟨base, ?_⟩
  intro f g c
  refine axis_covariance_of_product_fibers
    (X := MonicDegK K a) (G := degreeLT K (r-1)) (U := degreeLT K m) (V := degreeLT K m)
    univ univ univ univ c
    (fun F : MonicDegK K a => f (axisD p F.val))
    (fun F : MonicDegK K a => g (axisD t F.val))
    (fun (l : degreeLT K (r-1)) (u : degreeLT K m) => f (axisD p (base l).val + axisDet p t * u.val))
    (fun (l : degreeLT K (r-1)) (v : degreeLT K m) => g (axisD t (base l).val + axisDet p t * v.val))
    e ?_ ?_
  · simpa only [univ_product_univ, coe_univ] using e.bijective.bijOn_univ
  · intro l _ u _ v _
    exact ⟨congrArg f (he l u v).2.1, congrArg g (he l u v).2.2⟩

set_option maxHeartbeats 1000000 in

/-- The first row of a matched product is itself a bijection in (label,u).
This proves uniformity of the single conductor coordinate and rules out
repeated labels in a fixed translated determinant box. -/
theorem axisD_matched_row_equiv {p t : K[X]} {r a m k : ℕ}
    (hp : IsMonicOfDegree p r) (hs : Squarefree p)
    (hr : 0 < r) (hm : r + 2*m = a + 1) (hk : r + a = 2*k+1)
    (base : degreeLT K (r-1) → MonicDegK K a)
    (e : degreeLT K (r-1) × degreeLT K m × degreeLT K m ≃ MonicDegK K a)
    (he : ∀ g u v, (e (g,u,v)).val = (base g).val + (t * u.val^2 + p * v.val^2)) :
    ∃ row : degreeLT K (r-1) × degreeLT K m ≃ MonicDegK K k,
      ∀ g u, (row (g,u)).val = axisD p (base g).val + axisDet p t * u.val := by
  let F (z : degreeLT K (r-1) × degreeLT K m) := e (z.1, z.2, 0)
  have hF (z) : IsMonicOfDegree (F z).val a := ⟨(F z).property.2, (F z).property.1⟩
  have hrow (z) : (axisD p (F z).val).Monic ∧ (axisD p (F z).val).natDegree = k := by
    have hd : (p * (F z).val).natDegree = 2*k+1 := (hp.mul (hF z)).natDegree_eq.trans hk
    have hh := axisD_monic_and_deg_of_odd_prod hp.monic (hF z).monic hd
    exact ⟨hh.1,hh.2.1⟩
  let R : degreeLT K (r-1) × degreeLT K m → MonicDegK K k :=
    fun z => ⟨axisD p (F z).val,hrow z⟩
  have hi : Function.Injective R := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    have hD : axisD p (F (i,u)).val = axisD p (F (j,v)).val := congrArg Subtype.val h
    obtain ⟨w,hw⟩ := (axisD_monic_fiber_iff hp hs hm (hF (i,u)) (hF (j,v))).mp hD
    have hmatch : e (i,u,0) = e (j,v,w) := by
      apply Subtype.ext
      change (e (i,u,0)).val = (e (j,v,0)).val + p * w.val^2 at hw
      rw [hw, he, he]
      simp [add_assoc]
    have hij := e.injective hmatch
    exact Prod.ext (Prod.mk.inj hij).1 (Prod.mk.inj (Prod.mk.inj hij).2).1
  have hcard : Fintype.card (degreeLT K (r-1) × degreeLT K m) =
      Fintype.card (MonicDegK K k) := by
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, card_monicDegK,
      ← pow_add, show r-1+m=k by omega]
  refine ⟨Equiv.ofBijective R ((Fintype.bijective_iff_injective_and_card R).mpr ⟨hi,hcard⟩), ?_⟩
  intro g u
  change axisD p (e (g,u,0)).val = _
  rw [he]
  exact (axisD_pair_translate p t (base g).val u.val (0 : degreeLT K m).val).1


set_option maxHeartbeats 1000000 in
/-- A common label, together with one independent short coordinate, is
exactly the data of either one of the two monic projections. Both recover
the *same* label when evaluated on a sampled pair. This is weaker than
unconditional independence; the shared label must be retained. -/
theorem axisD_matched_projections {p t : K[X]} {r a m k : ℕ}
    (hp : IsMonicOfDegree p r) (ht : IsMonicOfDegree t r)
    (hsp : Squarefree p) (hst : Squarefree t) (hΔ : axisDet p t ≠ 0)
    (hr : 0 < r) (hm : r + 2*m = a + 1) (hk : r + a = 2*k+1) :
    ∃ base : degreeLT K (r-1) → MonicDegK K a,
      ∃ e : degreeLT K (r-1) × degreeLT K m × degreeLT K m ≃ MonicDegK K a,
      ∃ row col : degreeLT K (r-1) × degreeLT K m ≃ MonicDegK K k,
      ∀ l u v,
        (e (l,u,v)).val = (base l).val + (t * u.val^2 + p * v.val^2) ∧
        axisD p (e (l,u,v)).val = (row (l,u)).val ∧
        axisD t (e (l,u,v)).val = (col (l,v)).val ∧
        (row (l,u)).val = axisD p (base l).val + axisDet p t * u.val ∧
        (col (l,v)).val = axisD t (base l).val + axisDet p t * v.val := by
  obtain ⟨base,e,he⟩ := axisD_matched_product hp ht hΔ hr hm
  obtain ⟨row,hrow⟩ := axisD_matched_row_equiv (t := t) hp hsp hr hm hk base e
    (fun l u v => (he l u v).1)
  let e' := ((Equiv.refl (degreeLT K (r-1))).prodCongr
    (Equiv.prodComm (degreeLT K m) (degreeLT K m))).trans e
  obtain ⟨col,hcol⟩ := axisD_matched_row_equiv (t := p) ht hst hr hm hk base e'
    (fun l u v => (he l v u).1.trans (congrArg ((base l).val + ·) (add_comm _ _)))
  refine ⟨base,e,row,col,?_⟩
  intro l u v
  have hx := hcol l v
  rw [axisDet_symm t p] at hx
  exact ⟨(he l u v).1, (he l u v).2.1.trans (hrow l u).symm,
    (he l u v).2.2.trans hx.symm, hrow l u, hx⟩

end SuperPolyChar2.Part63
