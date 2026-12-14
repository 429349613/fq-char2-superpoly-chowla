import SuperPolyChar2.Part64AxisOneBessel
import SuperPolyChar2.Part63CompactAxisCentered

/-!
# All actual retained Orientation 1 rays, on a common schedule

The dummy budget variable `n` below is two below the target degree;
this keeps all the Part63 finite numeric margins with identical `r,m`.
The physical monic sample is one degree longer and the stored
conductor-coordinate degree increases by exactly one.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Part32a Part63 Part36b1b Char2Chowla.Part29b
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {s Q h Δ g : K[X]} {J t w m δ r k l d b n z : ℕ} {Γ : Type*}

abbrev AxisOneLabel (Δ : K[X]) (r : ℕ) := RayLabel Δ r (degreeLT K r)

set_option maxHeartbeats 1600000 in
theorem axisOne_joint_inverse {u A : ℕ}
    (S : ∀ Δ : degreeLT K r, Finset (RayLabel Δ.val r Γ))
    (f : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → K[X])
    (data : ∀ Δ, ∀ a ∈ (S Δ).image (f Δ),
       AxisOneBandGeometry s Q h Δ.val a r k m l t Γ ((S Δ).filter fun i => f Δ i = a))
    (H : HayesSqrtRoots K)
    (hJ : 0 < J) (hn : 4*J ≤ n)
    (ht : J*J + J ≤ t) (hmJ : 9*t ≤ 2*(J*m)) (hrJ : 3*t ≤ J*r)
    (hr : 0 < r) (hd : d+r ≤ t)
    (hs : s*Q ≠ 0) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d)
    (hm : 2*m + d + l + r = n+1)
    (hsmall : 2*b ≤ z) (hmLower : z ≤ m) (hgap : 3*d + z ≤ l+n+r+1)
    (hu : n ≤ qK K ^ u) (htu : 2*(J*(u+1)) ≤ t) (hz : u*(6*J+5+A) ≤ z/2) :
    (∑ Δ, ∑ i ∈ S Δ, ‖axisOneJointError S f data (witnessDegree J t) Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^r * (qK K : ℝ)^l *
          (compactWitnessDensity (witnessDegree J t) (s^2 * Q))^2) ≤ 1 / (n:ℝ)^A := by
  obtain ⟨_,_,hsum,hdeg⟩ := longAxis_witnessDegrees_of_budget hJ ht hmJ hrJ
  have hρ (i : Fin J) := (hdeg i).2.1
  have hq : 2 ≤ qK K := by exact_mod_cast (qK_cast_ge_two (K := K))
  have hsize (i : Fin J) : 4 * (s^2*Q).natDegree ≤ qK K ^ witnessDegree J t i := by
    have hmin : u+2 ≤ witnessDegree J t i := by
      have hlt := htu.trans_lt (hρ i)
      exact Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left hlt))
    have h4 : 4 ≤ qK K ^ 2 := (show 4 = (2:ℕ)^2 by decide).le.trans
      (Nat.pow_le_pow_left hq _)
    have hD' : (s^2*Q).natDegree ≤ n := by
      rw [natDegree_mul (pow_ne_zero _ (mul_ne_zero_iff.mp hs).1) (mul_ne_zero_iff.mp hs).2,
        natDegree_pow, hb]
      omega
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < qK K) hmin)
    rw [pow_add, Nat.mul_comm (qK K ^ u)]
    exact Nat.mul_le_mul h4 (hD'.trans hu)
  have hne := mul_ne_zero (pow_ne_zero 2 (mul_ne_zero_iff.mp hs).1) (mul_ne_zero_iff.mp hs).2
  have hp := compact_axis_density_lower (n := n) hne (by omega) (witnessDegree J t)
    (fun i => ⟨(hdeg i).1, by have := (hdeg i).2.2.2.1; omega, hsize i⟩)
  have hpos := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hI : 0 < Iq K r := Nat.pos_of_ne_zero (fun he => by
    have hh' := Iq_lower_bound (K := K) hr
    rw [he, Nat.mul_zero, Nat.mul_zero] at hh'
    exact (pow_pos (by omega : 0 < qK K) r).not_ge hh')
  have hbr : b+r ≤ n := by
    have hmp : 0 < m := by
      by_contra! hm'
      rw [show m = 0 by omega, Nat.mul_zero] at hmJ
      omega
    omega
  exact (axisOne_joint_saving S f data H (witnessDegree J t) hsum
    (fun i => ⟨(hdeg i).1,hρ i⟩) hr hd hs hsq hh hb hD hI hpos (n:=n+2) (by omega) hsmall hmLower (by omega)).trans
    (compact_axis_inverse_budget (by omega) hr hbr hn hp hu hz)



/-- The actual gcd at the origin of one translated row. Only the modulus
is normalized. Neither the row origin nor its direction is rescaled. -/
def axisOneGcd (s Q h : K[X]) (row : AxisOneRows K r k m)
    (Δ : degreeLT K r) (i : AxisOneLabel Δ.val r) : K[X] :=
  monicGcdK
    (longConductor i.1.val.1 s Q (axisOneRebasedOffset s Q h i.2.1 (2*k-r))
      (row Δ i.1 (i.2.2,0)).val)
    (s*Q*Δ.val*C (s*Q*Δ.val).leadingCoeff⁻¹)

/-- Explicit support of the retained nonprincipal estimate, after dropping
the π ∣ F terms. Bad axes, the diagonal, and large gcds are not estimated by
this bound. Both axes are prime; neither can divide the moving target. -/
structure AxisOneRetainedConditions (s Q h : K[X]) (row : AxisOneRows K r k m)
    (Δ : degreeLT K r) (i : AxisOneLabel Δ.val r) : Prop where
  nonzero : Δ.val ≠ 0
  prime : Irreducible i.1.val.2
  distinct : i.1.val.1 ≠ i.1.val.2
  good₁ : ¬ i.1.val.1 ∣ s^2*Q*h
  good₂ : ¬ i.1.val.2 ∣ s^2*Q*h
  cop₁ : IsCoprime i.1.val.1 i.2.1
  cop₂ : IsCoprime i.1.val.2 i.2.1
  lift : IsCoprime (s^2*Q) i.2.1
  target : IsCoprime (s^2*Q*i.2.1) h
  small : 4 * (axisOneGcd s Q h row Δ i).natDegree ≤ m

/-- No user-supplied set of privileged tuples: take every ordered axis,
every monic M of degree l and every label in the matched box, subject to
the stated arithmetic cuts. -/
def axisOneRetained (s Q h : K[X]) (l : ℕ) (row : AxisOneRows K r k m)
    (Δ : degreeLT K r) : Finset (AxisOneLabel Δ.val r) :=
  letI := compactRayAxisFintype Δ.val r
  ((univ : Finset (RayAxis Δ.val r)) ×ˢ
    ((univ : Finset (MonicDegK K l)).image Subtype.val ×ˢ
      (univ : Finset (degreeLT K r)))).filter (AxisOneRetainedConditions s Q h row Δ)

theorem axisOneRetained_mem {row : AxisOneRows K r k m}
    {Δ : degreeLT K r} {i : AxisOneLabel Δ.val r} :
    i ∈ axisOneRetained s Q h l row Δ ↔
      IsMonicOfDegree i.2.1 l ∧ AxisOneRetainedConditions s Q h row Δ i := by
  unfold axisOneRetained
  rw [mem_filter, mem_product, mem_product]
  simp only [mem_univ, true_and, and_true]
  apply and_congr_left
  intro _
  constructor
  · intro hi
    obtain ⟨M,_,hv⟩ := mem_image.mp hi
    rw [← hv]
    exact ⟨M.property.2,M.property.1⟩
  · intro hi
    exact mem_image.mpr ⟨⟨i.2.1,hi.monic,hi.natDegree_eq⟩,mem_univ _,rfl⟩

/-- Physical row average minus its true principal character contribution.
No choice of a gcd-bucket geometry or Fourier data enters this expression. -/
def axisOnePhysicalError (s Q h : K[X]) (row : AxisOneRows K r k m)
    (ρ : Fin J → ℕ) (Δ : degreeLT K r) (i : AxisOneLabel Δ.val r) : ℂ :=
  let g := axisOneGcd s Q h row Δ i
  let R := (s*Q*Δ.val*C (s*Q*Δ.val).leadingCoeff⁻¹) /ₘ g
  let w := s.natDegree + Q.natDegree + k - g.natDegree - ∑ j, ρ j
  (∑ z : degreeLT K m, axisDivisorCount ρ (s * Q * Δ.val)
    (longConductor i.1.val.1 s Q (axisOneRebasedOffset s Q h i.2.1 (2*k-r))
      (row Δ i.1 (i.2.2,z)).val)) / (qK K : ℂ)^m -
      compactAxisPrincipal ρ (s * Q * Δ.val) R (r-Δ.val.natDegree) m w

/-- Every nonempty bucket of the explicit retained set has the matching
geometry required by the joint estimate. Its errors are the physical ones. -/
theorem axisOne_retained_geometry {a : ℕ}
    (row : AxisOneRows K r k m)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val * z.val)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1))
    (hrm : r+2*m = a) (hk : r+a = 2*k)
    (ht : t + m/4 ≤ s.natDegree + Q.natDegree + k)
    (Δ : degreeLT K r) (g : K[X])
    (hg : g ∈ (axisOneRetained s Q h l row Δ).image (axisOneGcd s Q h row Δ)) :
    let S := (axisOneRetained s Q h l row Δ).filter fun i => axisOneGcd s Q h row Δ i = g
    ∃ G : AxisOneBandGeometry s Q h Δ.val g r k m l t (degreeLT K r) S,
      ∀ ρ : Fin J → ℕ, (∑ j, ρ j) = t → ∀ i ∈ S,
        G.error ρ i = axisOnePhysicalError s Q h row ρ Δ i := by
  intro S
  obtain ⟨i₀,hi₀,he⟩ := mem_image.mp hg
  have h₀ := (axisOneRetained_mem.mp hi₀).2
  have hΔ := h₀.nonzero
  have hgsmall := h₀.small
  rw [he] at hgsmall
  have spec (i) (hi : i ∈ S) := axisOneRetained_mem.mp (mem_filter.mp hi).1
  have hrowlen : 2*k-r=a := by omega
  have stats (i) (hi : i ∈ S) :=
    axisOne_rebased_lift hs hQ (spec i hi).1 (spec i hi).2.lift hh
  have hex := axisOne_geometry_of_rows (h := h) (t := t) (l := l) (g := g) (u:=a) S
    ⟨i₀,mem_filter.mpr ⟨hi₀,he⟩⟩ (row Δ) (hrow Δ hΔ)
    (fun M => (compactAxisLift (s^2*Q) h M).1+M*X^(a+1)) (fun M => axisOneRebasedOffset s Q h M a)
    hs hQ hΔ (natDegree_lt_of_mem_degreeLTK Δ.property hΔ) hk hrm (by omega)
    (fun i hi => (spec i hi).1) (fun i hi => (spec i hi).2.cop₁)
    (fun i hi => (spec i hi).2.good₁) (fun i hi => (spec i hi).2.target)
    (fun i hi => (stats i hi).1)
    (fun i hi => (stats i hi).2)
    (fun i hi => by
      have hf := (mem_filter.mp hi).2
      simpa only [axisOneGcd,hrowlen] using hf)
  obtain ⟨G,hR,he',hmod,hδ,hw⟩ := hex
  refine ⟨G,?_⟩
  intro ρ hsum i hi
  unfold AxisOneBandGeometry.error axisOnePhysicalError
  simp only [hR,he',hmod,hδ,hw,(mem_filter.mp hi).2,hsum,hrowlen]

set_option maxHeartbeats 1600000 in
/-- Actual compact-box joint Bessel estimate. The variable M is the
short modulus of degree l and a = n - d - l is the monic sample length.
Every admitted axis pair, M and label is counted.  No row system, ray
lift, multiplicity, moment estimate, denominator lower bound or Fourier
decomposition is an input.  The result concerns the pruned nonprincipal
part only; the principal difference and deleted terms are separate. -/
theorem axisOne_retained_inverse {a u A : ℕ}
    (H : HayesSqrtRoots K)
    (hJ : 0 < J) (hn : 4*J ≤ n)
    (ht : J*J + J ≤ t) (hmJ : 9*t ≤ 2*(J*m)) (hrJ : 3*t ≤ J*r)
    (hr : 0 < r) (hd : d+r ≤ t)
    (hs : s.Monic) (hQ : Q.Monic) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hhdeg : IsMonicOfDegree h (n+2)) (hb : s.natDegree = b)
    (hD : Q.natDegree + 2*b = d)
    (ha : d+l+a = n+1) (hrm : r+2*m = a) (hk : r+a = 2*k)
    (hfit : t + m/4 + b ≤ d+k)
    (hsmall : 2*b ≤ z) (hmLower : z ≤ m) (hgap : 3*d + z ≤ l+n+r+1)
    (hu : n ≤ qK K ^ u) (htu : 2*(J*(u+1)) ≤ t) (hz : u*(6*J+5+A) ≤ z/2) :
    ∃ row : AxisOneRows K r k m,
      (∀ Δ : degreeLT K r, Δ.val ≠ 0 →
        (∀ b i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val * z.val) ∧
        ∃ E : RayAxis Δ.val r →
            (degreeLT K r × degreeLT K m × degreeLT K m ≃ MonicDegK K a),
          ∀ b i x y, axisD b.val.1 ((E b (i,x,y)).val+X^(a+1)) = (row Δ b (i,x)).val) ∧
      (∑ Δ, ∑ i ∈ axisOneRetained s Q h l row Δ,
        ‖axisOnePhysicalError s Q h row (witnessDegree J t) Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^r * (qK K : ℝ)^l *
          (compactWitnessDensity (witnessDegree J t) (s^2 * Q))^2) ≤ 1 / (n:ℝ)^A := by
  obtain ⟨row,hrow⟩ := axisOne_rows_exist (K := K) hrm hk
  refine ⟨row,hrow,?_⟩
  have hdeg' : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1) := by
    rwa [show 2*s.natDegree+Q.natDegree+l+a+1=n+2 by omega]
  have geom := axisOne_retained_geometry (J := J) (t := t) row
    (fun Δ hΔ => (hrow Δ hΔ).1) hs hQ hdeg' hrm hk (by omega)
  choose data hdata using geom
  have hsum := (longAxis_witnessDegrees_of_budget hJ ht hmJ hrJ).2.2.1
  refine (le_of_eq ?_).trans (axisOne_joint_inverse
    (axisOneRetained s Q h l row) (axisOneGcd s Q h row) data H hJ hn ht hmJ hrJ
    hr hd (hs.mul hQ).ne_zero hsq hh hb hD (by omega) hsmall hmLower hgap hu htu hz)
  apply congrArg (fun x : ℝ => x /
    ((Iq K r : ℝ)^2 * (qK K : ℝ)^r * (qK K : ℝ)^l *
      (compactWitnessDensity (witnessDegree J t) (s^2 * Q))^2))
  refine sum_congr rfl fun Δ _ => sum_congr rfl fun i hi => ?_
  have hg := mem_image_of_mem (axisOneGcd s Q h row Δ) hi
  have href : i ∈ (axisOneRetained s Q h l row Δ).filter
      (fun j => axisOneGcd s Q h row Δ j = axisOneGcd s Q h row Δ i) :=
    mem_filter.mpr ⟨hi,rfl⟩
  rw [axisOneJointError_on _ _ data _ Δ _ hg i href,
    hdata Δ _ hg _ hsum i href]



theorem compact_retained_card (s Q h : K[X]) (l : ℕ) (row : AxisOneRows K r k m) :
    (∑ Δ, (axisOneRetained s Q h l row Δ).card) ≤
      (Iq K r)^2 * qK K^r * qK K^l := by
  let P := monicIrredFinsetK K r
  let V := (univ : Finset (MonicDegK K l)).image Subtype.val
  let S := (univ : Finset (degreeLT K r)).sigma (axisOneRetained s Q h l row)
  let T := (P ×ˢ P) ×ˢ (V ×ˢ (univ : Finset (degreeLT K r)))
  let f : (Σ Δ : degreeLT K r, AxisOneLabel Δ.val r) →
      (K[X] × K[X]) × K[X] × degreeLT K r := fun p => (p.2.1.val,p.2.2)
  have hinj : Function.Injective f := by
    rintro ⟨Δ,i⟩ ⟨Δ',i'⟩ he
    have hx : i.1.val = i'.1.val := (Prod.mk.inj he).1
    have hd : Δ = Δ' := by
      apply Subtype.ext
      rw [← i.1.property.2.2.2, ← i'.1.property.2.2.2, hx]
    subst Δ'
    exact congrArg (Sigma.mk Δ) (Prod.ext (Subtype.ext hx) (Prod.mk.inj he).2)
  have hmap : Set.MapsTo f S T := by
    rintro ⟨Δ,i⟩ hi
    have hmem : i ∈ axisOneRetained s Q h l row Δ := (mem_sigma.mp hi).2
    obtain ⟨hM,hi'⟩ := axisOneRetained_mem.mp hmem
    obtain ⟨hπ,hπ',hτ,_⟩ := i.1.property
    exact mem_product.mpr ⟨mem_product.mpr
      ⟨mem_monicIrredFinsetK.mpr ⟨hπ.monic,hπ.natDegree_eq,hπ'⟩,
        mem_monicIrredFinsetK.mpr ⟨hτ.monic,hτ.natDegree_eq,hi'.prime⟩⟩,
      mem_product.mpr ⟨mem_image.mpr ⟨⟨i.2.1,hM.monic,hM.natDegree_eq⟩,mem_univ _,rfl⟩,
        mem_univ _⟩⟩
  have hcard : S.card = ∑ Δ, (axisOneRetained s Q h l row Δ).card := by
    unfold S
    rw [card_sigma]
  rw [← hcard]
  refine (card_le_card_of_injOn f hmap hinj.injOn).trans_eq ?_
  unfold T V
  rw [card_product,card_product,card_product,card_image_of_injective _ Subtype.val_injective,
    card_univ,card_univ,card_monicDegK,card_degreeLTK]
  change Iq K r * Iq K r * (qK K ^ l * qK K ^ r) = _
  ring



end
end SuperPolyChar2.Part64
