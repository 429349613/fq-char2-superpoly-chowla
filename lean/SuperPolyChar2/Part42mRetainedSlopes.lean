import SuperPolyChar2.Part40bMovingCompositeMu
import SuperPolyChar2.Part39xOddLeadingRows
import SuperPolyChar2.Part37kGcdRankinTail
import SuperPolyChar2.Part42dBandwidthBudgets

/-! # Retained composite slopes on the original bilinear witness space -/

namespace SuperPolyChar2.Part42m

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open Char2Chowla.Part27b2D Char2Chowla.Part29b SuperPolyChar2.Part32c
open SuperPolyChar2.Part32a SuperPolyChar2.Part34 SuperPolyChar2.Part36b2a SuperPolyChar2.Part37k
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

/-- The unnormalized Fourier witness and the primitive signed row have exactly
the same degree-T prime divisors when T exceeds the original slope degree. -/
theorem retained_witness_iff {b h g S R H : K[X]} (hb : b=g*(S*R^2)) (hh : h=g*H)
    (hgm : g.Monic) (hSm : S.Monic) (hRm : R.Monic) (π X₀ : K[X])
    {P : K[X]} (hp : Irreducible P) (hbig : b.natDegree<P.natDegree) :
    P ∣ b*X₀+axisD π (b*h) ↔ P ∣ (S*R)*X₀+axisD π (S*H) := by
  have he : axisD π (b*h) = (g*R)*axisD π (S*H) := by
    rw [hb,hh,show g*(S*R^2)*(g*H)=(g*R)^2*(S*H)+0 by ring,axisD_dil]
    simp [axisD_eq]
  have hf : b*X₀+axisD π (b*h)=(g*R)*((S*R)*X₀+axisD π (S*H)) := by rw [he,hb]; ring
  have hdvd : g*R ∣ b := ⟨S*R,by rw [hb];ring⟩
  have hb0 : b ≠ 0 := hb ▸ (hgm.mul (hSm.mul (hRm.pow _))).ne_zero
  have hu : ¬ P ∣ g*R := fun e => hbig.not_ge (Polynomial.natDegree_le_of_dvd (e.trans hdvd) hb0)
  rw [hf]
  exact ⟨fun u => (hp.prime.dvd_or_dvd u).resolve_left hu,fun u => dvd_mul_of_dvd_right u _⟩

/-- The primitive reduction of the genuine Möbius value retains precisely one
coprimality indicator and two fixed Möbius factors. -/
theorem retained_mobius {b h g S R H : K[X]} (hb : b=g*(S*R^2)) (hh : h=g*H)
    (hs : Squarefree S) (hc : IsCoprime (S*R^2) H) (a : K[X]) :
    muK (b*a+h) = ((if IsCoprime g ((S*R^2)*a+H) then muK g else 0)*muK S) *
      muK ((S*R)^2*a+S*H) := by
  classical
  have e := Part39p.mobius_on_gcd_multiple_class (W:=g) a 0 hb hh rfl hs hc (dvd_refl _)
  simpa only [mul_zero,zero_add,show S*((S*R^2)*a+H)=(S*R)^2*a+S*H by ring] using e

omit [Fintype K] [CharP K 2] in
/-- A frozen modulus containing g makes the coprimality indicator constant
on the complete axis residue class, with arbitrary shift and representative. -/
theorem mask_on_axis_class {g M : K[X]} (hg : g ∣ M) (e H F π w v : K[X]) :
    IsCoprime g (e*(F+π*(w+M*v)^2)+H) ↔ IsCoprime g (e*(F+π*w^2)+H) := by
  obtain ⟨z,rfl⟩ := hg
  let L := e*π*z*v*(2*w+g*z*v)
  have eq : e*(F+π*(w+(g*z)*v)^2)+H = e*(F+π*w^2)+H + L*g := by dsimp [L];ring
  rw [eq]
  refine ⟨fun h => ?_, fun h => h.add_mul_right_right L⟩
  convert h.add_mul_right_right (-L) using 1
  ring

/-- Every common divisor of a primitive row slope and its conductor divides
the actual small polynomial πR. This controls multiplicities, uniformly in H. -/
theorem common_slope_conductor_dvd {π S R H v : K[X]} (hs : Squarefree S) (hc : IsCoprime S H)
    (hv₁ : v ∣ S*R) (hv₂ : v ∣ axisD π (S*H)) : v ∣ π*R := by
  obtain ⟨u,z,hu,hz,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hv₁
  have hD := dvd_trans (dvd_mul_right u z) hv₂
  have hrad := (hs.squarefree_of_dvd hu).isRadical
  have hsqr : u ∣ (axisE π (S*H))^2 := by
    have hid := axis_frob_identity π (S*H)
    rw [show axisE π (S*H)^2=π*(S*H)-X*(axisD π (S*H))^2 by linear_combination -hid]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hu _) _)
      (dvd_mul_of_dvd_right (dvd_trans hD (dvd_pow_self _ (by decide))) _)
  have hE : u ∣ axisE π (S*H) := hrad 2 _ hsqr
  have hsq : u^2 ∣ π*(S*H) := by
    rw [axis_frob_identity]
    exact dvd_add (pow_dvd_pow_of_dvd hE 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hD 2) _)
  obtain ⟨s,he⟩ := hu
  have hus : IsRelPrime u s := (squarefree_mul_iff.mp (he ▸ hs)).1
  have hcop : IsCoprime u H := hc.of_isCoprime_of_dvd_left ⟨s,he⟩
  have hcan : u ∣ s*(H*π) := by
    by_cases hu0 : u=0
    · subst u
      simp [he] at hs
    apply (mul_dvd_mul_iff_left hu0).mp
    rw [he] at hsq
    convert hsq using 1 <;> ring
  exact mul_dvd_mul (hcop.dvd_of_dvd_mul_left (hus.dvd_of_dvd_mul_left hcan)) hz

/-- Only the actual common-factor degree is charged in the cutoff. The
coefficient degree B appears solely in the exponentially decreasing remainder. -/
theorem monic_AP_tail {d B H L : ℕ} {c v : K[X]} (hc : c.Monic)
    (hB : c.natDegree ≤ B) (hfit : B ≤ d) (hd : 0<d) (hv : v.natDegree<c.natDegree+d)
    (hg : (monicGcdK c v).natDegree ≤ L) :
    probMonicDegK K d (fun X₀ => H+2*L < (sqfullPartK (c*X₀+v)).natDegree) ≤
      (1-(qK K:ℝ)^(-(1/2:ℝ)))⁻¹^2 *
        ((qK K:ℝ)^(-(H:ℝ)/2)+(B:ℝ)*(qK K:ℝ)^(-((d-B:ℕ):ℝ)/2)) := by
  classical
  let g := monicGcdK c v
  let c' := c /ₘ g
  let v' := v /ₘ g
  obtain ⟨hgm,hcm,he,hv',hcop⟩ := coprime_quotient_by_monicGcdK (b:=v) hc
  have hdc : c.natDegree = g.natDegree+c'.natDegree := he ▸ Polynomial.natDegree_mul hgm.ne_zero hcm.ne_zero
  have hlow : v'.natDegree<c'.natDegree+d := by
    by_cases hz : v'=0
    · rw [hz,natDegree_zero];omega
    · have heq : v.natDegree=g.natDegree+v'.natDegree := hv' ▸ Polynomial.natDegree_mul hgm.ne_zero hz
      omega
  have ht := card_monicDegK_ap_sqfull_tail_le (d:=d) (k:=B) (hstar:=H)
    hcm (show c'.natDegree ≤ B by omega) hcop hlow hfit
  rw [probMonicDegK_eq_div]
  apply le_trans _ (ht.trans_eq (by ring))
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro u hu
  have hbad := (Finset.mem_filter.mp hu).2
  have hcM : (c'*u.1).natDegree=c'.natDegree+d := by rw [natDegree_mul hcm.ne_zero u.2.1.ne_zero,u.2.2]
  have hne : c'*u.1+v' ≠ 0 := fun hz => by
    have hl := congrArg natDegree (eq_neg_of_add_eq_zero_left hz)
    rw [natDegree_neg,hcM] at hl
    omega
  have eq : c*u.1+v=g*(c'*u.1+v') := by calc
    _ = (g*c')*u.1+(g*v') := congrArg₂ (·+·) (congrArg (·*u.1) he) hv'
    _ = _ := by ring
  change H+2*L < (sqfullPartK (c*u.1+v)).natDegree at hbad
  rw [eq] at hbad
  have h : (sqfullPartK (g*(c'*u.1+v'))).natDegree ≤ 2*g.natDegree+(sqfullPartK (c'*u.1+v')).natDegree :=
    sqfullPartK_natDegree_mul_le hgm.ne_zero hne
  have hgl : g.natDegree ≤ L := hg
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  change H < (sqfullPartK (c'*u.1+v')).natDegree
  omega

/-- Small common-factor budget for either parity of the projected row. The
arbitrary additive multiple of the slope includes the even-axis monic lift. -/
theorem conductor_gcd_degree {π S R H : K[X]} (hπ : π ≠ 0) (hs : S.Monic)
    (hR : R.Monic) (hsf : Squarefree S) (hc : IsCoprime S H) (u : K[X]) :
    (monicGcdK (S*R) (axisD π (S*H)+(S*R)*u)).natDegree ≤ π.natDegree+R.natDegree := by
  let g := monicGcdK (S*R) (axisD π (S*H)+(S*R)*u)
  have hL : g ∣ S*R := monicGcdK_dvd_left (Or.inl (hs.mul hR).ne_zero)
  have hG : g ∣ axisD π (S*H)+(S*R)*u := monicGcdK_dvd_right (Or.inl (hs.mul hR).ne_zero)
  have hD : g ∣ axisD π (S*H) := (dvd_add_left (dvd_mul_of_dvd_left hL u)).mp hG
  simpa only [Polynomial.natDegree_mul hπ hR.ne_zero] using
    Polynomial.natDegree_le_of_dvd (common_slope_conductor_dvd hsf hc hL hD) (mul_ne_zero hπ hR.ne_zero)

noncomputable def squarefullError (K : Type*) [Field K] [Fintype K] (d B H : ℕ) : ℝ :=
  (1-(qK K:ℝ)^(-(1/2:ℝ)))⁻¹^2 *
    ((qK K:ℝ)^(-(H:ℝ)/2)+(B:ℝ)*(qK K:ℝ)^(-((d-B:ℕ):ℝ)/2))

/-- Squarefull tail of the actual primitive conductor, with the true squarepart
charged in the cutoff even for linear short slopes. -/
theorem odd_conductor_squarefull {n r d m B J H : ℕ} {π S R N : K[X]}
    (hπm : π.Monic) (hπ : Irreducible π) (hπd : π.natDegree=r) (ho : n+r=2*d+1)
    (hsplit : d+m=n) (hn : 0<n) (hd : 0<d) (hSm : S.Monic) (hRm : R.Monic)
    (hS : Squarefree S) (hc : IsCoprime S N) (hB : (S*R).natDegree ≤ B) (hfit : B ≤ d)
    (hJ : R.natDegree ≤ J) (hN : (S*N).natDegree<n+2*(S*R).natDegree) :
    probMonicDegK K n (fun a => H+2*(r+J) < (sqfullPartK (axisD π ((S*R)^2*a+S*N))).natDegree) ≤
      squarefullError K d B H := by
  let P (W : K[X]) := H+2*(r+J) < (sqfullPartK W).natDegree
  apply (Part39x.odd_affine_projection hπm hπ hπd ho hsplit hn (S*R) (S*N) P).trans
  apply monic_AP_tail (H:=H) (L:=r+J) (c:=S*R) (v:=axisD π (S*N)) (hSm.mul hRm) hB hfit hd
    (Part39x.odd_intercept_lt hπd ho hd hN)
  have hg := conductor_gcd_degree hπ.ne_zero hSm hRm hS hc 0
  simp only [mul_zero,add_zero,hπd] at hg
  omega

/-- The same tail for a monic target one degree above the product, after the
even-axis correction to the projected AP intercept. -/
theorem moving_conductor_squarefull {n r d m B J H : ℕ} {π S R N : K[X]}
    (hπm : π.Monic) (hπ : Irreducible π) (hπd : π.natDegree=r) (he : n+r=2*d)
    (hsplit : d+m=n) (hd : 0<d) (hSm : S.Monic) (hRm : R.Monic)
    (hS : Squarefree S) (hc : IsCoprime S N) (hB : (S*R).natDegree ≤ B) (hfit : B ≤ d)
    (hJ : R.natDegree ≤ J) (hM : (S*N).Monic) (hN : (S*N).natDegree=n+2*(S*R).natDegree+1) :
    probMonicDegK K n (fun a => H+2*(r+J) < (sqfullPartK (axisD π ((S*R)^2*a+S*N))).natDegree) ≤
      squarefullError K d B H := by
  let P (W : K[X]) := H+2*(r+J)<(sqfullPartK W).natDegree
  apply (Part39q.prob_even_dilated_axis_le hπm hπ hπd he hsplit (S*R) (S*N) P).trans
  apply monic_AP_tail (H:=H) (L:=r+J) (c:=S*R) (v:=axisD π (S*N)+(S*R)*X^d) (hSm.mul hRm)
    hB hfit hd (Part39q.moving_intercept_lt hπm hπd he hd (hSm.mul hRm) hM hN)
  have hg := conductor_gcd_degree hπ.ne_zero hSm hRm hS hc (X^d)
  rw [hπd] at hg
  omega

/-- A linear cutoff for both the common divisor and the squarepart of a slope. -/
theorem exceptional_linear (L : ℕ) (hL : 0<L) :
    ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, ∀ h : K[X], h ≠ 0 → h.natDegree ≤ 2*n+2 →
      (((univ : Finset (MonicDegK K B)).filter (fun b => exceptSlope h (n/L) b.1)).card : ℝ)/(qK K:ℝ)^B ≤
        2*Real.exp (-(Real.log (9/8)/(4*(L:ℝ)))*n) :=
  Part42d.linear_exceptional_slope L hL

end SuperPolyChar2.Part42m
