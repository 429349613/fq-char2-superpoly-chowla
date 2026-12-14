import SuperPolyChar2.Part64AxisOneRayVariance
import SuperPolyChar2.Part63CompactLongAxis

/-!
# Arithmetic construction of the depth-`r-j` Bessel buckets

Only the stored coordinate is rebased to a monic atom (the unrebased
axis is in `V_k`). Its correction in the affine lift is mandatory.
The actual conductor, all ratio congruences and the shift are unchanged.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Part32a Part63
open Part36b1b Char2Chowla.Part29b Part53RayPrime Part53RayEuler Part53RayPolynomial Part53RaySeries
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {s Q h Δ g : K[X]} {J t w m δ r k l d b n z : ℕ} {Γ : Type*}

structure AxisOneBandGeometry (s Q h Δ g : K[X]) (r k m l t : ℕ) (Γ : Type*)
    (S : Finset (RayLabel Δ r Γ)) where
  R : K[X]
  c : K
  δ : ℕ
  w : ℕ
  hR : R.Monic
  hg : g.Monic
  hδ : Δ.natDegree + δ = r
  hmod : g * R = s * Q * Δ * C c
  hlen : t+w = R.natDegree + m + δ
  row : RayAxis Δ r → (Γ × degreeLT K m ≃ MonicDegK K k)
  hrow : ∀ b i z, (row b (i,z)).val = (row b (i,0)).val + Δ * z.val
  a : K[X] → K[X]
  e : K[X] → K[X]
  hm : ∀ i ∈ S, IsMonicOfDegree i.2.1 l
  hc : ∀ i ∈ S, IsCoprime i.1.val.1 i.2.1
  hπ : ∀ i ∈ S, ¬ i.1.val.1 ∣ s^2 * Q * h
  hM : ∀ i ∈ S, IsCoprime (s^2 * Q * i.2.1) h
  hlift : ∀ i ∈ S, i.2.1 * e i.2.1 = s^2 * Q * a i.2.1 + h
  quotient : ∀ i ∈ S, ∃ P : ResidualMonic R (t+w),
    longConductor i.1.val.1 s Q (e i.2.1) (row i.1 (i.2.2,0)).val = g * P.val.val

namespace AxisOneBandGeometry
variable {S : Finset (RayLabel Δ r Γ)}

/-- This is a spatial error: an actual sum of divisor counts on the
complete row less the principal count, with no dual sum in its definition. -/
def error (B : AxisOneBandGeometry s Q h Δ g r k m l t Γ S)
    (ρ : Fin J → ℕ) (i : RayLabel Δ r Γ) : ℂ :=
  (∑ z : degreeLT K m, axisDivisorCount ρ (s * Q * Δ)
    (longConductor i.1.val.1 s Q (B.e i.2.1) (B.row i.1 (i.2.2,z)).val)) /
      (qK K : ℂ)^m - compactAxisPrincipal ρ (s * Q * Δ) B.R B.δ m B.w

/-- Uniform factor bound from the integer budgets. In particular one can
use 4J rather than postulate a constant for arbitrary ray conductors. -/
theorem hayes_budget (B : AxisOneBandGeometry s Q h Δ g r k m l t Γ S)
    (_hr : 0 < r) (hd : d+r ≤ t) (hD : Q.natDegree + 2*s.natDegree = d)
    {v : ℕ} (hv : t < 2*(J*v)) :
    (B.R.natDegree : ℝ) + B.δ + 1 + (s*Q*Δ).natDegree ≤ (4*(J:ℝ))*v := by
  have hn : s * Q * Δ * C B.c ≠ 0 := by rw [← B.hmod]; exact (B.hg.mul B.hR).ne_zero
  obtain ⟨hn',hc⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hsQ,hΔ⟩ := mul_ne_zero_iff.mp hn'
  obtain ⟨hs,hQ⟩ := mul_ne_zero_iff.mp hsQ
  have he := congrArg natDegree B.hmod
  rw [natDegree_mul B.hg.ne_zero B.hR.ne_zero, natDegree_mul hn' hc, natDegree_C] at he
  have hf : (s * Q * Δ).natDegree = s.natDegree + Q.natDegree + Δ.natDegree := by
    rw [natDegree_mul hsQ hΔ, natDegree_mul hs hQ]
  have hδ := B.hδ
  have hnum : B.R.natDegree + B.δ + 1 + (s*Q*Δ).natDegree ≤ 4*(J*v) := by omega
  rw [mul_assoc (4:ℝ) (J:ℝ) (v:ℝ)]
  exact_mod_cast hnum

/-- Build the joint Bessel input from the physical row and the original
Hayes hypothesis. The ray label and the Fourier expansion are both derived. -/
def toAxisOneRayBucket (B : AxisOneBandGeometry s Q h Δ g r k m l t Γ S)
    (H : HayesSqrtRoots K) (ρ : Fin J → ℕ) (ht : (∑ i, ρ i) = t)
    (hρ : ∀ i, 0 < ρ i ∧ t < 2*(J*ρ i))
    (hr : 0 < r) (hd : d+r ≤ t) (hD : Q.natDegree + 2*s.natDegree = d) :
    AxisOneRayBucket s Q h Δ g r k m l t Γ S (B.error ρ) (((4*(J:ℝ))^J)^2) := by
  letI := residualRayFintype B.hR B.δ
  letI := axisDualFintype (ResidualRay B.R B.δ)
  let y (i : RayLabel Δ r Γ) : ResidualRay B.R B.δ :=
    if hi : i ∈ S then residualPoint B.δ (B.quotient i hi).choose else 1
  have hl (i) (hi : i ∈ S) :
      ∃ P : MonicDegK K (t+B.w),
        longConductor i.1.val.1 s Q (B.e i.2.1) (B.row i.1 (i.2.2,0)).val = g * P.val ∧
        axisRayData B.R B.δ P = ((y i).1.val,(y i).2) := by
    refine ⟨(B.quotient i hi).choose.val, (B.quotient i hi).choose_spec, ?_⟩
    unfold y
    rw [dite_eq_left hi]
    rfl
  refine {
    R := B.R, c := B.c, δ := B.δ, w := B.w, hR := B.hR, hg := B.hg, hδ := B.hδ,
    hmod := B.hmod, hlen := B.hlen, row := B.row, hrow := B.hrow,
    a := B.a, e := B.e, label := y, hm := B.hm, hc := B.hc, hπ := ?_,
    hlift := B.hlift, hlabel := hl, I := univ.erase 1, hn := fun _ hχ => (mem_erase.mp hχ).1,
    A := hayesWitness ρ (s * Q * Δ), U := (4*(J:ℝ))^J * (Real.sqrt (qK K))^t,
    hA := ?_, hU := ?_, hE := ?_ }
  · intro i hi
    have hπ := i.1.property.2.1.coprime_iff_not_dvd.mpr (B.hπ i hi)
    exact hπ.of_mul_right_left.of_mul_right_right.symm
  · intro χ hχ
    have hn : s * Q * Δ * C B.c ≠ 0 := by rw [← B.hmod]; exact (B.hg.mul B.hR).ne_zero
    have hbound := H.witness_bound B.hR (mul_ne_zero_iff.mp hn).1 ρ
      (fun i => (hρ i).1) (fun i => B.hayes_budget hr hd hD (hρ i).2) χ
      (mem_erase.mp hχ).1
    rwa [ht] at hbound
  · rw [mul_pow, pow_right_comm (Real.sqrt (qK K)), Real.sq_sqrt (by positivity)]
  · intro i hi
    obtain ⟨P,hP,hy⟩ := hl i hi
    have hz (z : degreeLT K m) :
        longConductor i.1.val.1 s Q (B.e i.2.1) (B.row i.1 (i.2.2,z)).val =
        g * P.val + s * Q * Δ * z.val := by
      rw [B.hrow, ← hP]
      unfold longConductor
      ring
    unfold error
    simp_rw [hz]
    exact compact_axis_nonprincipal B.hR B.hg B.hmod B.hlen P (y i) hy ρ ht

end AxisOneBandGeometry

section Joint

variable (S : ∀ Δ : degreeLT K r, Finset (RayLabel Δ.val r Γ))
    (f : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → K[X])
    (data : ∀ Δ, ∀ a ∈ (S Δ).image (f Δ),
       AxisOneBandGeometry s Q h Δ.val a r k m l t Γ ((S Δ).filter fun i => f Δ i = a))

/-- Spatial errors on the retained sets.  The artificial outside value 0
is never counted. The determinants range over the full vector space. -/
def axisOneJointError (ρ : Fin J → ℕ) (Δ : degreeLT K r) (i : RayLabel Δ.val r Γ) : ℂ :=
  if hi : i ∈ S Δ then
    (data Δ (f Δ i) (mem_image_of_mem _ hi)).error ρ i else 0

theorem axisOneJointError_on (ρ : Fin J → ℕ) (Δ : degreeLT K r)
    (a : K[X]) (ha : a ∈ (S Δ).image (f Δ))
    (i : RayLabel Δ.val r Γ) (hi : i ∈ (S Δ).filter fun i => f Δ i = a) :
    axisOneJointError S f data ρ Δ i = (data Δ a ha).error ρ i := by
  obtain ⟨his,rfl⟩ := mem_filter.mp hi
  unfold axisOneJointError
  rw [dite_eq_left his]

/-- Joint nonprincipal estimate for the true arithmetic rows of §2.4.
The density in the denominator is the original p(s²Q), not the pruned
p(sQΔ) used when estimating a single principal term.  The only analytic
hypothesis here is the explicitly stated Hayes reciprocal-root input. -/
theorem axisOne_joint_saving
    (H : HayesSqrtRoots K) (ρ : Fin J → ℕ) (ht : (∑ i, ρ i) = t)
    (hρ : ∀ i, 0 < ρ i ∧ t < 2*(J*ρ i))
    (hr : 0 < r) (hd : d+r ≤ t)
    (hs : s*Q ≠ 0) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d)
    (hI : 0 < Iq K r) (hp : 0 < compactWitnessDensity ρ (s^2 * Q))
    (hm : 2*m + d + l + r + 1 = n)
    (hsmall : 2*b ≤ z) (hmLower : z ≤ m) (hgap : 3*d+z+1≤l+n+r) :
    (∑ Δ, ∑ i ∈ S Δ, ‖axisOneJointError S f data ρ Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^r * (qK K : ℝ)^l *
          (compactWitnessDensity ρ (s^2 * Q))^2) ≤
      (((qK K : ℝ)^r / Iq K r)^2 * ((b+r : ℕ) : ℝ) * ((4*(J:ℝ))^J)^2 /
        (compactWitnessDensity ρ (s^2 * Q))^2) / (qK K : ℝ)^(z/2) := by
  refine axisOne_joint_ray_bucket_variance_saving (k := k) (t := t) S f
    (axisOneJointError S f data ρ) ?_ hs hsq hh hb hD (sq_nonneg _) hI hp n z hm
    hsmall hmLower hgap
  intro Δ a ha
  let B := (data Δ a ha).toAxisOneRayBucket H ρ ht hρ hr hd (by rwa [hb])
  exact { B with hE := fun i hi =>
    (axisOneJointError_on S f data ρ Δ a ha i hi).trans (B.hE i hi) }

end Joint


omit [Fintype K] [CharP K 2] in
private theorem compact_axis_gcd_split {F H : K[X]} (hF : F.Monic) (hH : H.Monic)
    (hx : monicGcdK F H = g) :
    g.Monic ∧ (H /ₘ g).Monic ∧ g * (H /ₘ g) = H ∧
      (F /ₘ g).Monic ∧ F = g * (F /ₘ g) ∧ IsUnit (AdjoinRoot.mk (H /ₘ g) (F /ₘ g)) := by
  subst g
  obtain ⟨hg,hA,hB,hC,hcop⟩ := Part36b2a.coprime_quotient_by_monicGcdK (b := H) hF
  exact ⟨hg, Monic.of_mul_monic_left hg (hC ▸ hH), hC.symm, hA, hB,
    (Part46l4.unit_mk_iff _ _).mpr hcop⟩

/-- Construct every geometric field of a retained nonempty gcd bucket
from the matched rows, the unperturbed degree relation and ordinary gcds.
There is no input asserting a ray lift exists or that any two labels are
independent.  Δ may have arbitrary nonzero leading coefficient. -/
theorem axisOne_geometry_of_rows
    (S : Finset (RayLabel Δ r Γ)) (hne : S.Nonempty)
    (row : RayAxis Δ r → (Γ × degreeLT K m ≃ MonicDegK K k))
    (hrow : ∀ b i z, (row b (i,z)).val = (row b (i,0)).val + Δ * z.val)
    (a e : K[X] → K[X]) (hs : s.Monic) (hQ : Q.Monic)
    (hΔ : Δ ≠ 0) (hdeg : Δ.natDegree < r)
    {u : ℕ} (hk : r+u=2*k) (hrm : r+2*m=u)
    (ht : t+g.natDegree ≤ s.natDegree + Q.natDegree + k)
    (hm : ∀ i ∈ S, IsMonicOfDegree i.2.1 l)
    (hc : ∀ i ∈ S, IsCoprime i.1.val.1 i.2.1)
    (hπ : ∀ i ∈ S, ¬ i.1.val.1 ∣ s^2 * Q * h)
    (hM : ∀ i ∈ S, IsCoprime (s^2 * Q * i.2.1) h)
    (hlift : ∀ i ∈ S, i.2.1 * e i.2.1 = s^2 * Q * a i.2.1 + h)
    (he : ∀ i ∈ S, (e i.2.1).degree <
      ((2*s.natDegree + Q.natDegree + (u+1) : ℕ) : WithBot ℕ))
    (hgcd : ∀ i ∈ S, monicGcdK
      (longConductor i.1.val.1 s Q (e i.2.1) (row i.1 (i.2.2,0)).val)
      (s * Q * Δ * C (s * Q * Δ).leadingCoeff⁻¹) = g) :
    ∃ G : AxisOneBandGeometry s Q h Δ g r k m l t Γ S,
      G.row = row ∧ G.e = e ∧ G.R = (s * Q * Δ * C (s * Q * Δ).leadingCoeff⁻¹) /ₘ g ∧
      G.δ = r - Δ.natDegree ∧ G.w = s.natDegree + Q.natDegree + k - g.natDegree - t := by
  let D := s * Q * Δ
  let H := D * C D.leadingCoeff⁻¹
  let R := H /ₘ g
  let F (i : RayLabel Δ r Γ) :=
    longConductor i.1.val.1 s Q (e i.2.1) (row i.1 (i.2.2,0)).val
  have hn : D ≠ 0 := mul_ne_zero (hs.mul hQ).ne_zero hΔ
  have hH : H.Monic := monic_mul_leadingCoeff_inv hn
  have hHdeg : H.natDegree = s.natDegree + Q.natDegree + Δ.natDegree := by
    have hC : C D.leadingCoeff⁻¹ ≠ 0 := (mul_ne_zero_iff.mp hH.ne_zero).2
    unfold H
    rw [natDegree_mul hn hC, natDegree_C, Nat.add_zero]
    unfold D
    rw [natDegree_mul (hs.mul hQ).ne_zero hΔ, hs.natDegree_mul hQ]
  have hf (i : RayLabel Δ r Γ) (hi : i ∈ S) :
      IsMonicOfDegree (F i) (s.natDegree + Q.natDegree + k) :=
    compact_axis_conductor_degree (a:=u+1) hs hQ i.1.property.1 (row i.1 (i.2.2,0)) (by omega) (he i hi)
  obtain ⟨i₀,hi₀⟩ := hne
  obtain ⟨hg,hR,hmod,_⟩ := compact_axis_gcd_split (hf i₀ hi₀).monic hH (hgcd i₀ hi₀)
  have hr : g.natDegree + R.natDegree = H.natDegree :=
    (hg.natDegree_mul hR).symm.trans (congrArg natDegree hmod)
  let δ := r - Δ.natDegree
  let w := s.natDegree + Q.natDegree + k - g.natDegree - t
  refine ⟨{
    R := R, c := D.leadingCoeff⁻¹, δ := δ, w := w,
    hR := hR, hg := hg, hδ := by unfold δ; omega, hmod := hmod,
    hlen := by unfold w δ; omega, row := row, hrow := hrow, a := a, e := e,
    hm := hm, hc := hc, hπ := hπ, hM := hM, hlift := hlift, quotient := ?_ },rfl,rfl,rfl,rfl,rfl⟩
  intro i hi
  obtain ⟨_,_,_,hY,heq,hu⟩ := compact_axis_gcd_split (hf i hi).monic hH (hgcd i hi)
  have hdegY : (F i /ₘ g).natDegree = t+w := by
    have hsum : g.natDegree + (F i /ₘ g).natDegree = s.natDegree + Q.natDegree + k :=
      (hg.natDegree_mul hY).symm.trans ((congrArg natDegree heq.symm).trans (hf i hi).natDegree_eq)
    unfold w
    omega
  exact ⟨⟨⟨F i /ₘ g,hY,hdegY⟩,hu⟩, heq⟩


omit [CharP K 2] in
/-- Shift an additive row to monics, with its degree and fibre structure
retained exactly. This is only a coordinate conjugacy. -/
theorem axisOne_degreeLT_translate {P : K[X]} (hP : IsMonicOfDegree P k) :
    ∃ φ : degreeLT K k ≃ MonicDegK K k, ∀ u, (φ u).val=P+u.val := by
  have hu (u : degreeLT K k) : u.val.degree < P.degree := by
    rw [degree_eq_natDegree hP.ne_zero,hP.natDegree_eq]
    exact Polynomial.mem_degreeLT.mp u.property
  let f (u : degreeLT K k) : MonicDegK K k :=
    ⟨P+u.val,hP.monic.add_of_left (hu u),
      (natDegree_add_eq_left_of_degree_lt (hu u)).trans hP.natDegree_eq⟩
  have hf : Function.Injective f := fun x y he =>
    Subtype.ext (add_left_cancel (congrArg Subtype.val he))
  have hc : Fintype.card (degreeLT K k) = Fintype.card (MonicDegK K k) := by
    rw [card_degreeLTK,card_monicDegK]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hc⟩),
    fun _ => rfl⟩

abbrev AxisOneRows (K : Type*) [Field K] [Fintype K] [CharP K 2] (r k m : ℕ) :=
  ∀ Δ : degreeLT K r, RayAxis Δ.val r →
    (degreeLT K r × degreeLT K m ≃ MonicDegK K k)

/-- Joint factorization, expressed on the storage monic row, without
changing the size of the physical sample to `q^(a+1)`. -/
theorem axisOne_rows_exist {a : ℕ} (hm : r+2*m=a) (hk : r+a=2*k) :
    ∃ row : AxisOneRows K r k m, ∀ Δ, Δ.val ≠ 0 →
      (∀ b i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val+Δ.val*z.val) ∧
      ∃ E : RayAxis Δ.val r →
        (degreeLT K r × degreeLT K m × degreeLT K m ≃ MonicDegK K a),
      ∀ b i x y,
        axisD b.val.1 ((E b (i,x,y)).val+X^(a+1)) = (row Δ b (i,x)).val := by
  have hc : Fintype.card (degreeLT K r × degreeLT K m) =
      Fintype.card (MonicDegK K k) := by
    rw [Fintype.card_prod,card_degreeLTK,card_degreeLTK,card_monicDegK,←pow_add]
    congr 1
    omega
  have hex (Δ : degreeLT K r) (hΔ : Δ.val ≠ 0) (b : RayAxis Δ.val r) :
    ∃ R : degreeLT K r × degreeLT K m ≃ MonicDegK K k,
      ∃ E : degreeLT K r × degreeLT K m × degreeLT K m ≃ MonicDegK K a,
      (∀ i x y, axisD b.val.1 ((E (i,x,y)).val+X^(a+1)) = (R (i,x)).val) ∧
      ∀ i z, (R (i,z)).val = (R (i,0)).val+Δ.val*z.val := by
    obtain ⟨hp,hi,ht,he⟩ := b.property
    have hd := he.symm ▸ hΔ
    obtain ⟨base,E,hE⟩ := axisOne_matched_product hp ht hd hm
    obtain ⟨row,hrow⟩ := axisOne_matched_row_equiv (t:=b.val.2)
      hp hi.squarefree hm hk base E (fun i x y => (hE i x y).1)
    have hg : (b.val.1*X^(a+1)).natDegree = 2*k+1 := by
      rw [hp.monic.natDegree_mul (monic_X_pow _),hp.natDegree_eq,natDegree_X_pow]
      omega
    have hφ₁ := axisD_monic_and_deg_of_odd_prod hp.monic (monic_X_pow _) hg
    obtain ⟨φ,hφ⟩ := axisOne_degreeLT_translate (show
      IsMonicOfDegree (axisD b.val.1 (X^(a+1))) k from ⟨hφ₁.2.1,hφ₁.1⟩)
    refine ⟨row.trans φ,E,?_,?_⟩
    · intro i x y
      change _ = (φ (row (i,x))).val
      rw [axisD_add,hφ,hrow,(hE i x y).2.1]
      ring
    · intro i z
      change (φ (row (i,z))).val=(φ (row (i,0))).val+Δ.val*z.val
      rw [hφ,hφ,hrow i z,hrow i 0,he]
      simp [add_assoc]
  choose R E hR using hex
  let row : AxisOneRows K r k m := fun Δ b =>
    if hΔ : Δ.val ≠ 0 then R Δ hΔ b else Fintype.equivOfCardEq hc
  refine ⟨row,?_⟩
  intro Δ hΔ
  unfold row
  simp only [dite_eq_left hΔ]
  exact ⟨fun b => (hR Δ hΔ b).2,E Δ hΔ,fun b => (hR Δ hΔ b).1⟩

def axisOneRebasedOffset (s Q h M : K[X]) (a : ℕ) : K[X] :=
  (compactAxisLift (s^2*Q) h M).2+s^2*Q*X^(a+1)

omit [Fintype K] in
theorem axisOne_rebased_lift {a : ℕ} {M : K[X]}
    (hs : s.Monic) (hQ : Q.Monic) (hM : IsMonicOfDegree M l)
    (hc : IsCoprime (s^2*Q) M)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1)) :
    M*axisOneRebasedOffset s Q h M a =
      s^2*Q*((compactAxisLift (s^2*Q) h M).1+M*X^(a+1))+h ∧
    (axisOneRebasedOffset s Q h M a).degree <
      ((2*s.natDegree+Q.natDegree+(a+1):ℕ):WithBot ℕ) := by
  have hD : IsMonicOfDegree (s^2*Q) (2*s.natDegree+Q.natDegree) := by
    refine ⟨?_,(hs.pow 2).mul hQ⟩
    rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow]
  obtain ⟨_,hE,hB⟩ := axisOne_lift_stats hD hM hc hh
  refine ⟨?_,?_⟩
  · unfold axisOneRebasedOffset
    linear_combination hE
  · unfold axisOneRebasedOffset
    rw [←CharTwo.sub_eq_add]
    have hP : IsMonicOfDegree (s^2*Q*X^(a+1)) (2*s.natDegree+Q.natDegree+a+1) := by
      simpa only [Nat.add_assoc] using
        (hD.mul (show IsMonicOfDegree (X^(a+1):K[X]) (a+1) from
          ⟨natDegree_X_pow _,monic_X_pow _⟩))
    by_cases hz : ((compactAxisLift (s^2*Q) h M).2-s^2*Q*X^(a+1)) = 0
    · rw [hz,degree_zero]
      exact WithBot.bot_lt_coe _
    rw [degree_eq_natDegree hz,Nat.cast_lt]
    have hlt := hB.natDegree_sub_lt (by omega :
      2*s.natDegree+Q.natDegree+a+1 ≠ 0) hP
    omega

theorem axisOne_rebased_conductor (π s Q h M Z : K[X]) (a : ℕ) :
    longConductor π s Q (axisOneRebasedOffset s Q h M a)
      (axisD π (Z+X^(a+1))) =
      axisD (π*Q) (s^2*Q*Z+(compactAxisLift (s^2*Q) h M).2) := by
  rw [axisOneRebasedOffset,axisD_add,axisOne_conductor_rebase,longConductor_eq_axisD]

end
end SuperPolyChar2.Part64
