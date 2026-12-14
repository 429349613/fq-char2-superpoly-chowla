import SuperPolyChar2.Part63CompactLongAxis
import SuperPolyChar2.Part63AxisFibers

/-!
# Unequal-degree Goldbach: Orientation 1 axis geometry

The real sample is monic of degree `a = n-1-d-e`. When `r+a=2*k`,
the derivative projection takes values in the *entire* additive degree
box `V_k`. The paired translations have exactly `q^r` common labels.
We use the additive-box argument of Part63AxisFibers, with neither row
made monic nor the determinant replaced by its monic associate.
-/
namespace SuperPolyChar2.Part64
open Polynomial Char2Chowla.Part27a1 Part32a Part63
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
theorem axisOne_shift_mem_degreeLT {p : K[X]} {r a m : ℕ}
    (hp : IsMonicOfDegree p r) (hm : r + 2*m = a) (u : degreeLT K m) :
    p * u.val^2 ∈ degreeLT K a := by
  by_cases hu : u.val = 0
  · simp [hu]
  have hlt := natDegree_lt_of_mem_degreeLTK u.property hu
  apply mem_degreeLTK_of_natDegree_lt
  rw [natDegree_mul hp.ne_zero (pow_ne_zero 2 hu), hp.natDegree_eq, natDegree_pow]
  omega

theorem axisOne_monic_fiber_iff {p F G : K[X]} {r a m : ℕ}
    (hp : IsMonicOfDegree p r) (hs : Squarefree p)
    (hm : r + 2*m = a) (hF : IsMonicOfDegree F a) (hG : IsMonicOfDegree G a) :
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
        rw [ha] at hF hG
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

theorem axisOne_matched_product {p t : K[X]} {r a m : ℕ}
    (hp : IsMonicOfDegree p r) (ht : IsMonicOfDegree t r)
    (hΔ : axisDet p t ≠ 0) (hm : r + 2*m = a) :
    ∃ base : degreeLT K r → MonicDegK K a,
      ∃ e : degreeLT K r × degreeLT K m × degreeLT K m ≃ MonicDegK K a,
      ∀ g u v,
        (e (g,u,v)).val = (base g).val + (t * u.val^2 + p * v.val^2) ∧
        axisD p (e (g,u,v)).val = axisD p (base g).val + axisDet p t * u.val ∧
        axisD t (e (g,u,v)).val = axisD t (base g).val + axisDet p t * v.val := by
  let _ := fintypeDegreeLTK K r
  let _ := fintypeDegreeLTK K m
  let _ := fintypeDegreeLTK K a
  let f : degreeLT K m × degreeLT K m →+ degreeLT K a := {
    toFun := fun uv => ⟨t * uv.1.val^2 + p * uv.2.val^2,
      (degreeLT K a).add_mem (axisOne_shift_mem_degreeLT ht hm uv.1)
        (axisOne_shift_mem_degreeLT hp hm uv.2)⟩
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
  have hc : Fintype.card (degreeLT K r) *
      Fintype.card (degreeLT K m × degreeLT K m) = Fintype.card (degreeLT K a) := by
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, card_degreeLTK,
      ← pow_add, ← pow_add, show r + (m + m) = a by omega]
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


/-- Even total degree freezes the odd projection below `k`. -/
theorem axisOne_projection_mem {p F : K[X]} {r a k : ℕ}
    (hp : IsMonicOfDegree p r) (hF : IsMonicOfDegree F a) (hk : r+a=2*k) :
    axisD p F ∈ degreeLT K k := by
  by_cases hn : axisD p F = 0
  · simp [hn]
  have hd := degree_derivative_lt (mul_ne_zero hp.ne_zero hF.ne_zero)
  rw [derivative_eq_split1K_sq] at hd
  change ((axisD p F)^2).degree < (p*F).degree at hd
  rw [degree_eq_natDegree (pow_ne_zero 2 hn), natDegree_pow,
    degree_eq_natDegree (mul_ne_zero hp.ne_zero hF.ne_zero),
    (hp.mul hF).natDegree_eq, Nat.cast_lt] at hd
  exact mem_degreeLTK_of_natDegree_lt (by omega)

set_option maxHeartbeats 1000000 in
theorem axisOne_matched_row_equiv {p t : K[X]} {r a m k : ℕ}
    (hp : IsMonicOfDegree p r) (hs : Squarefree p)
    (hm : r + 2*m = a) (hk : r + a = 2*k)
    (base : degreeLT K r → MonicDegK K a)
    (e : degreeLT K r × degreeLT K m × degreeLT K m ≃ MonicDegK K a)
    (he : ∀ g u v, (e (g,u,v)).val = (base g).val + (t * u.val^2 + p * v.val^2)) :
    ∃ row : degreeLT K r × degreeLT K m ≃ degreeLT K k,
      ∀ g u, (row (g,u)).val = axisD p (base g).val + axisDet p t * u.val := by
  let F (z : degreeLT K r × degreeLT K m) := e (z.1, z.2, 0)
  have hF (z) : IsMonicOfDegree (F z).val a := ⟨(F z).property.2, (F z).property.1⟩
  have hrow (z) : axisD p (F z).val ∈ degreeLT K k :=
    axisOne_projection_mem hp (hF z) hk
  let R : degreeLT K r × degreeLT K m → degreeLT K k :=
    fun z => ⟨axisD p (F z).val,hrow z⟩
  have hi : Function.Injective R := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    have hD : axisD p (F (i,u)).val = axisD p (F (j,v)).val := congrArg Subtype.val h
    obtain ⟨w,hw⟩ := (axisOne_monic_fiber_iff hp hs hm (hF (i,u)) (hF (j,v))).mp hD
    have hmatch : e (i,u,0) = e (j,v,w) := by
      apply Subtype.ext
      change (e (i,u,0)).val = (e (j,v,0)).val + p * w.val^2 at hw
      rw [hw, he, he]
      simp [add_assoc]
    have hij := e.injective hmatch
    exact Prod.ext (Prod.mk.inj hij).1 (Prod.mk.inj (Prod.mk.inj hij).2).1
  have hcard : Fintype.card (degreeLT K r × degreeLT K m) =
      Fintype.card (degreeLT K k) := by
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, card_degreeLTK,
      ← pow_add, show r+m=k by omega]
  refine ⟨Equiv.ofBijective R ((Fintype.bijective_iff_injective_and_card R).mpr ⟨hi,hcard⟩), ?_⟩
  intro g u
  change axisD p (e (g,u,0)).val = _
  rw [he]
  exact (axisD_pair_translate p t (base g).val u.val (0 : degreeLT K m).val).1

set_option maxHeartbeats 1000000 in
theorem axisOne_matched_projections {p t : K[X]} {r a m k : ℕ}
    (hp : IsMonicOfDegree p r) (ht : IsMonicOfDegree t r)
    (hsp : Squarefree p) (hst : Squarefree t) (hΔ : axisDet p t ≠ 0)
    (hm : r + 2*m = a) (hk : r + a = 2*k) :
    ∃ base : degreeLT K r → MonicDegK K a,
      ∃ e : degreeLT K r × degreeLT K m × degreeLT K m ≃ MonicDegK K a,
      ∃ row col : degreeLT K r × degreeLT K m ≃ degreeLT K k,
      ∀ l u v,
        (e (l,u,v)).val = (base l).val + (t * u.val^2 + p * v.val^2) ∧
        axisD p (e (l,u,v)).val = (row (l,u)).val ∧
        axisD t (e (l,u,v)).val = (col (l,v)).val ∧
        (row (l,u)).val = axisD p (base l).val + axisDet p t * u.val ∧
        (col (l,v)).val = axisD t (base l).val + axisDet p t * v.val := by
  obtain ⟨base,e,he⟩ := axisOne_matched_product hp ht hΔ hm
  obtain ⟨row,hrow⟩ := axisOne_matched_row_equiv (t := t) hp hsp hm hk base e
    (fun l u v => (he l u v).1)
  let e' := ((Equiv.refl (degreeLT K r)).prodCongr
    (Equiv.prodComm (degreeLT K m) (degreeLT K m))).trans e
  obtain ⟨col,hcol⟩ := axisOne_matched_row_equiv (t := p) ht hst hm hk base e'
    (fun l u v => (he l v u).1.trans (congrArg ((base l).val + ·) (add_comm _ _)))
  refine ⟨base,e,row,col,?_⟩
  intro l u v
  have hx := hcol l v
  rw [axisDet_symm t p] at hx
  exact ⟨(he l u v).1, (he l u v).2.1.trans (hrow l u).symm,
    (he l u v).2.2.trans hx.symm, hrow l u, hx⟩


/-- Exact count of matched labels and their two independent free boxes. -/
theorem axisOne_matched_card (K : Type*) [Field K] [Fintype K] {r a m : ℕ}
    (hm : r+2*m=a) :
    Fintype.card (degreeLT K r) = qK K^r ∧
      Fintype.card (degreeLT K r × degreeLT K m × degreeLT K m) = qK K^a := by
  simp only [Fintype.card_prod,card_degreeLTK]
  rw [←pow_add,←pow_add, ←hm, two_mul]
  simp

omit [Fintype K] [CharP K 2] in
/-- Actual lift in the unequal degree box: the affine offset is monic
of degree `d+a+1`, one degree above the variable part of the product. -/
theorem axisOne_lift_stats {D M h : K[X]} {d a e : ℕ}
    (hD : IsMonicOfDegree D d) (hM : IsMonicOfDegree M e) (hc : IsCoprime D M)
    (hh : IsMonicOfDegree h (d+e+a+1)) :
    (compactAxisLift D h M).1.degree < M.degree ∧
    M*(compactAxisLift D h M).2 = D*(compactAxisLift D h M).1+h ∧
    IsMonicOfDegree (compactAxisLift D h M).2 (d+a+1) := by
  obtain ⟨ha,hb,_⟩ := compact_axis_lift_stats (h:=h) hD.monic hM hc
    (u:=a+2) (by rw [degree_eq_natDegree hh.ne_zero,hh.natDegree_eq,hD.natDegree_eq,
      Nat.cast_lt]; omega)
  refine ⟨ha,hb,?_⟩
  let A := (compactAxisLift D h M).1
  let B := (compactAxisLift D h M).2
  have hsmall : (D*A).degree < h.degree := by
    by_cases hiz : A = 0
    · simpa only [hiz,mul_zero,degree_zero] using bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hh.ne_zero)
    have ha' : A.natDegree < e := by
      change A.degree < M.degree at ha
      rwa [degree_eq_natDegree hiz, degree_eq_natDegree hM.ne_zero, hM.natDegree_eq, Nat.cast_lt] at ha
    rw [degree_eq_natDegree (mul_ne_zero hD.ne_zero hiz), natDegree_mul hD.ne_zero hiz,
      hD.natDegree_eq, degree_eq_natDegree hh.ne_zero, hh.natDegree_eq, Nat.cast_lt]
    omega
  have hp : (D*A+h).Monic := by rw [add_comm]; exact hh.monic.add_of_left hsmall
  have hpb : (M*B).Monic := hb ▸ hp
  have hBm : B.Monic := by
    change (M*B).Monic at hpb
    rw [Monic,leadingCoeff_mul,hM.monic.leadingCoeff,one_mul] at hpb
    exact hpb
  have hd : (M*B).natDegree = d+e+a+1 := by
    rw [hb, add_comm, natDegree_add_eq_left_of_degree_lt hsmall,hh.natDegree_eq]
  have hm := hM.monic.natDegree_mul hBm
  rw [hd,hM.natDegree_eq] at hm
  change IsMonicOfDegree B _
  exact ⟨by omega,hBm⟩

/-- Conductor of the genuine odd row `π Q B`; no leading-coefficient
hypothesis for the additive variable `U` and no change of the offset. -/
theorem axisOne_conductor_degree {π s Q b : K[X]} {r a k : ℕ}
    (hs : s.Monic) (hQ : Q.Monic) (hπ : IsMonicOfDegree π r)
    (hb : IsMonicOfDegree b (2*s.natDegree+Q.natDegree+a+1))
    (hk : r+a=2*k) (U : degreeLT K k) :
    IsMonicOfDegree (longConductor π s Q b U.val) (s.natDegree+Q.natDegree+k) := by
  let L := s.natDegree+Q.natDegree+k
  have hπQ := hπ.monic.mul hQ
  have hd : (π*Q*b).natDegree = 2*L+1 := by
    rw [hπQ.natDegree_mul hb.monic, hπ.monic.natDegree_mul hQ,
      hπ.natDegree_eq,hb.natDegree_eq]
    unfold L
    omega
  have hv' := axisD_monic_and_deg_of_odd_prod hπQ hb.monic hd
  have hv : IsMonicOfDegree (axisD (π*Q) b) L := ⟨hv'.2.1,hv'.1⟩
  have hu : (s*Q*U.val).degree < (axisD (π*Q) b).degree := by
    by_cases hU : U.val = 0
    · simpa [hU] using bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hv.ne_zero)
    have hu₀ := natDegree_lt_of_mem_degreeLTK U.property hU
    rw [degree_eq_natDegree (mul_ne_zero (hs.mul hQ).ne_zero hU),
      natDegree_mul (hs.mul hQ).ne_zero hU, hs.natDegree_mul hQ, degree_eq_natDegree hv.ne_zero, hv.natDegree_eq, Nat.cast_lt]
    unfold L
    omega
  unfold longConductor
  rw [add_comm]
  exact ⟨(natDegree_add_eq_left_of_degree_lt hu).trans hv.natDegree_eq,
    hv.monic.add_of_left hu⟩

/-- Exact ray length and nonprincipal exponent, before any long-axis
degree cutoff. Positive-part losses are on the doubled exponents. -/
theorem axisOne_ray_length {d e a n r m k b g j : ℕ}
    (hn : d+e+a+1=n) (hm : r+2*m=a) (hk : r+a=2*k)
    (hj : j<r) (hb : 2*b≤d) (hg : g≤d-b+j) :
    1≤r-j ∧ (d-b+j-g)+(r-j)+m=k+d-b-g ∧
    2*((d:ℤ)-(b:ℤ)+(r:ℤ)-(g:ℤ)-(m:ℤ)) =
      3*(d:ℤ)+(e:ℤ)-(n:ℤ)+1+3*(r:ℤ)-2*(b:ℤ)-2*(g:ℤ) := by
  omega

theorem axisOne_exponent_cancellation (n d e a r m b : ℤ)
    (hn : d+e+a+1=n) (hm : r+2*m=a) :
    (3*d-e-n+1-r)-2*b+2*max 0 (r+e-(d-2*b)) =
      max ((3*d-e-n+1-r)-2*b) (-2*m+2*b) := by
  by_cases h : 0 ≤ r+e-(d-2*b)
  · rw [max_eq_right h, max_eq_right (by omega)]
    omega
  · rw [max_eq_left (by omega),max_eq_left (by omega)]
    omega

/-- Axis selection with a free parity bit and guaranteed strict margin;
`s` is the desired linear slack. -/
theorem axisOne_axis_exists (n d e s : ℤ)
    (hs : 1≤s) (hde : e≤d) (hw : 4*s+5≤n-2*d) :
    ∃ r m : ℤ, s≤r ∧ n-1-d-e-r=2*m ∧ s≤m ∧
      3*d-e-n+1-r≤-s ∧ r≤n-1-d-e-2*s := by
  let a := n-1-d-e
  let g := max 0 (3*d-e-n+1)
  let x := g+s
  let z := (a-x)%2
  have hz₀ : 0≤z := Int.emod_nonneg _ (by decide)
  have hz₂ : z<2 := Int.emod_lt_of_pos _ (by decide)
  have he : a-x=2*((a-x)/2)+z := by dsimp [z]; omega
  have hg₀ : 0≤g := le_max_left _ _
  have hg₁ : 3*d-e-n+1≤g := le_max_right _ _
  have hg₂ : g≤a-(4*s+2) := by
    apply max_le
    · unfold a
      omega
    · unfold a
      omega
  refine ⟨x+z,(a-x)/2,?_⟩
  dsimp [a,x] at *
  omega

/-- Once the exact labels and kernel have been counted, the physical
normalizer yields the same exponential saving as the signed budget. -/
theorem axisOne_bucket_exponent {d b e r m n z t : ℕ}
    (ht : t+2*b=d) (hm : r+2*m+d+e+1=n)
    (hb : 2*b≤z) (hzm : z≤m) (hgap : 3*d+z+1≤e+n+r) :
    d+(r+e-t)+z/2≤b+e+r+m := by
  by_cases h : t≤r+e
  · omega
  · omega

/-- The `πQ B` odd coordinate is unchanged if one uses a monic row
instead of the additive row, provided the same polynomial translation
is then entered into the affine cofactor offset. -/
theorem axisOne_conductor_rebase (π s Q b u z : K[X]) :
    longConductor π s Q (b+s^2*Q*z) (u+axisD π z) =
      longConductor π s Q b u := by
  have hz : axisD (π*Q) (s^2*Q*z) = s*Q*axisD π z := by
    simpa only [longConductor,add_zero,axisD_add,mul_zero,zero_add,show axisD (π*Q) 0 = 0 by
      simp [axisD]] using (longConductor_eq_axisD π s Q 0 z).symm
  unfold longConductor
  rw [axisD_add,hz,mul_add]
  have he := add_self_polyK (s*Q*axisD π z)
  linear_combination he

end
end SuperPolyChar2.Part64
