import SuperPolyChar2.Part53RayNonrealBoundary
import SuperPolyChar2.Part53RayRootTransport

namespace SuperPolyChar2.Part53RayNonrealGap
open Polynomial Finset Char2Chowla.Part27a1
open Part53RayEuler Part53RaySeries Part53RayGap Part53RayLog
open Part53GeometricPage
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
/-- Nonreal reciprocal roots beyond the unit disk have a distinct conjugate
index in the actual ray factorization. The trace is fixed by conjugation;
bounded-power-sum uniqueness then detects the conjugate. -/
theorem real_ray_conjugate_index {M : K[X]} {k : ℕ}
    (chi : Ray M k →* ℂ) (real : ∀ g, chi g=1 ∨ chi g= -1)
    {d : ℕ} (a : Fin d → ℂ)
    (ta : ∀ n : ℕ, 1≤n → (rayWeight M k chi).trace n = -(∑ i,(a i)^n))
    (i : Fin d) (big : 1 < ‖a i‖) (nonreal : (a i).im ≠ 0) :
    ∃ j, j ≠ i ∧ a j = starRingEnd ℂ (a i) := by
  let c := starRingEnd ℂ
  let b (j : Fin d) := c (a j)
  have rayc (P : K[X]) (hp : P.Monic) :
      c (Part53RayPolynomial.rayValue M k chi P hp) =
        Part53RayPolynomial.rayValue M k chi P hp := by
    unfold Part53RayPolynomial.rayValue
    cases point M k P.natDegree ⟨P,hp,rfl⟩ with
    | none => exact map_zero c
    | some g =>
      change c (chi g)=chi g
      rcases real g with h|h <;> rw [h] <;> simp
  have trc (n : ℕ) : c ((rayWeight M k chi).trace n)=(rayWeight M k chi).trace n := by
    simp only [MonicWeight.trace,map_sum,map_mul,map_natCast,map_pow]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro P hP
    rw [dite_eq_left (mem_monicIrredFinsetK.mp hP).1]
    rw [show (rayWeight M k chi).value P (mem_monicIrredFinsetK.mp hP).1 =
      Part53RayPolynomial.rayValue M k chi P (mem_monicIrredFinsetK.mp hP).1 by rfl, rayc]
  have B (n : ℕ) (hn : 0<n) : ‖(∑ j,(a j)^n)-(∑ j,(b j)^n)‖ ≤ 0 := by
    have E := congrArg c (ta n hn)
    rw [trc,ta n hn,map_neg,map_sum] at E
    simp only [map_pow] at E
    change -(∑ j,(a j)^n) = -(∑ j,(b j)^n) at E
    rw [neg_inj.mp E,sub_self,norm_zero]
  obtain ⟨j,h⟩ := Part53RayRootTransport.root_mem_of_bounded_power_sum a b B i big
  have C : a j = c (a i) := by
    have V := congrArg c h
    simpa [b,c] using V
  refine ⟨j, ?_, C⟩
  intro ij
  subst j
  have E := congrArg Complex.im C
  change (a i).im = -(a i).im at E
  exact nonreal (by linarith)
private theorem H_radial (u : ℂ) (hu : ‖u‖=1) {x : ℝ}
    (x0 : 0≤x) (x1 : x<1) :
    H ((x:ℂ)*u) = (1-x*u.re)/((1-x)^2+x*(2-2*u.re))-1 := by
  let z := (x:ℂ)*u
  have zn : ‖z‖<1 := by simpa [z,hu,abs_of_nonneg x0] using x1
  have nz : 1-z ≠ 0 := by
    intro e
    have eq := (sub_eq_zero.mp e).symm
    simp [eq] at zn
  have U := Complex.sq_norm u
  rw [Complex.normSq_apply,hu] at U
  have eq : z/(1-z)=(1-z)⁻¹-1 := by field_simp; ring
  change (z/(1-z)).re = _
  rw [eq,Complex.sub_re,Complex.inv_re,Complex.normSq_apply]
  simp only [z,Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,zero_sub,
    neg_mul_neg,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero]
  congr 1
  congr 1
  nlinarith only [congrArg (fun y : ℝ => x^2*y) U]

private theorem rotated_geometric_wide (u : ℂ) (hu : ‖u‖=1) {s r : ℝ}
    (sp : 0<s) (hr : r=1-s) (rl : (999/1000:ℝ)≤r)
    (wide : s^2/10≤2-2*u.re) :
    H ((r:ℂ)*u) ≤ (92/100:ℝ)/s := by
  have r0 : 0≤r := by linarith
  have r1 : r<1 := by linarith
  have den : 0<s^2+r*(2-2*u.re) := by
    have cp : 0≤2-2*u.re := (by positivity : 0≤s^2/10).trans wide
    positivity
  rw [H_radial u hu r0 r1,show 1-r=s by linarith]
  have rewrite : (1-r*u.re)/(s^2+r*(2-2*u.re))-1 =
      ((1-r^2)/(s^2+r*(2-2*u.re))-1)/2 := by
    let B := s^2+r*(2-2*u.re)
    have Bn : B ≠ 0 := den.ne'
    change (1-r*u.re)/B-1=((1-r^2)/B-1)/2
    have N : 2*(1-r*u.re)-B=1-r^2 := by dsimp [B]; rw [hr]; ring
    rw [←N]
    simp only [sub_div,mul_div_assoc,div_self Bn]
    ring
  rw [rewrite]
  exact Part53ExceptionalGate.rotated_principal sp hr rl wide

private theorem rotated_geometric_near (u : ℂ) (hu : ‖u‖=1) {s x : ℝ}
    (sp : 0<s) (x0 : 0≤x) (x1 : x<1)
    (xl : s≤1-x) (xu : 1-x≤(101/100:ℝ)*s)
    (near : 2-2*u.re≤s^2/10) :
    (9/10:ℝ)/s-1 ≤ H ((x:ℂ)*u) := by
  have ur : u.re≤1 := (Complex.re_le_norm u).trans_eq hu
  have c0 : 0≤2-2*u.re := by linarith
  have den : 0<(1-x)^2+x*(2-2*u.re) := by positivity
  rw [H_radial u hu x0 x1,sub_le_sub_iff_right]
  apply (div_le_div_iff₀ sp den).mpr
  have D := mul_le_mul_of_nonneg_right xu (show 0≤1-x by linarith)
  have X : x*(2-2*u.re)≤s^2/10 := (mul_le_of_le_one_left c0 x1.le).trans near
  have P : 1-x≤1-x*u.re := by nlinarith only [mul_nonneg x0 (sub_nonneg.mpr ur)]
  nlinarith only [D,X,mul_le_mul_of_nonneg_right P sp.le,
    mul_le_mul_of_nonneg_right xl sp.le,sq_nonneg s,
    mul_nonneg sp.le (show 0≤1-x by linarith)]
/-- Degree-uniform window: a real ray can contribute only real roots here.
This statement uses the same 1/(100000 D) window as the nonprincipal-square
estimate; it needs no assumed spacing or Euler deletion error. -/
theorem near_boundary_root_real {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k →* ℂ) (real : ∀ g, chi g=1 ∨ chi g= -1)
    {d : ℕ} (a : Fin d → ℂ)
    (ta : ∀ n : ℕ, 1≤n → (rayWeight M k chi).trace n = -(∑ i,(a i)^n))
    {D : ℝ} (D1 : 1≤D) (dD : (d:ℝ)≤D) (i : Fin d)
    (hit : (qK K:ℝ)*(1-1/(100000*D))<‖a i‖) :
    (a i).im=0 := by
  by_contra ne
  let s : ℝ := 1/(1000*D)
  let r : ℝ := 1-s
  let q : ℝ := qK K
  have qp : 0<q := qK_cast_pos
  have sp : 0<s := by dsimp [s]; positivity
  have s1 : s≤1/1000 := by
    dsimp [s]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have rl : (999/1000:ℝ)≤r := by dsimp [r]; linarith
  have r0 : 0≤r := by linarith
  have r1 : r<1 := by dsimp [r]; linarith
  have s100 : 1/(100000*D)=s/100 := by dsimp [s]; ring
  rw [s100] at hit
  have qtwo : (2:ℝ)≤q := qK_cast_ge_two (K:=K)
  have big : 1<‖a i‖ := by
    have E := mul_le_mul_of_nonneg_right qtwo (show 0≤1-s/100 by linarith)
    linarith only [E,s1,hit]
  have ap : 0<‖a i‖ := by linarith
  have an : a i≠0 := norm_pos_iff.mp ap
  let w : ℂ := (‖a i‖:ℂ)/a i
  have hw : ‖w‖=1 := by simp [w,ap.ne']
  have wc : w*a i = (‖a i‖:ℂ) := div_mul_cancel₀ _ an
  let u : ℂ := w^2
  have hu : ‖u‖=1 := by simp [u,hw]
  let z (j : Fin d) := ((r/q:ℝ):ℂ)*w*a j
  let x := r/q*‖a i‖
  have rq0 : 0≤r/q := div_nonneg r0 qp.le
  have zr : z i = (x:ℂ) := by dsimp [z,x]; rw [mul_assoc,wc, ←Complex.ofReal_mul]
  have x0 : 0≤x := mul_nonneg rq0 (norm_nonneg _)
  have xr : x≤r := by
    dsimp only [x]
    exact (mul_le_mul_of_nonneg_left (ray_spectral_radius hm chi a ta i) rq0).trans_eq
      (div_mul_cancel₀ _ qp.ne')
  have x1 : x<1 := xr.trans_lt r1
  have xl : s≤1-x := by dsimp [r] at xr; linarith
  have xu : 1-x≤(101/100:ℝ)*s := by
    have h := mul_le_mul_of_nonneg_left hit.le rq0
    have E : r/q*(q*(1-s/100))=r*(1-s/100) := by field_simp
    rw [E] at h
    change r*(1-s/100)≤x at h
    dsimp [r] at h
    nlinarith only [h,sq_nonneg s]
  have L : (99/100:ℝ)/s-1≤H (z i) := by
    rw [zr]; unfold H
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re]
    have E : x/(1-x)=1/(1-x)-1 := by field_simp; ring
    rw [E,sub_le_sub_iff_right]
    apply (div_le_div_iff₀ sp (by linarith)).mpr
    nlinarith only [xu,sp]
  have inside (j : Fin d) : ‖z j‖<1 := by
    simp only [z,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg rq0,hw,mul_one]
    exact ((mul_le_mul_of_nonneg_left (ray_spectral_radius hm chi a ta j) rq0).trans_eq
      (div_mul_cancel₀ _ qp.ne')).trans_lt r1
  have log : 4*(∑ j,H (z j))≤3*r/(1-r)+H ((r:ℂ)*u) :=
    Part53RayNonrealBoundary.real_ray_completed_log hm chi real a ta w hw r0 r1
  have denR : 3*r/(1-r)=3/s-3 := by
    dsimp [r]; rw [show 1-(1-s)=s by ring]; field_simp
  rw [denR] at log
  by_cases wide : s^2/10≤2-2*u.re
  · have Hwide := rotated_geometric_wide u hu sp rfl rl wide
    have lo := sum_lower (univ.erase i) z (fun j _ => inside j)
    have sumI := sum_erase_add univ (fun j => H (z j)) (mem_univ i)
    have card : ((univ.erase i).card:ℝ) ≤ D := by
      exact (by exact_mod_cast (by simp : (univ.erase i).card≤d) : _ ≤ (d:ℝ)).trans dD
    have hpole : 4*H (z i)≤3/s+(92/100:ℝ)/s+3*D+1 :=
      by linarith only [log,Hwide,lo,sumI,card,D1]
    exact Part53ExceptionalGate.wide_root_impossible D1 rfl L hpole
  · obtain ⟨j,ji,jc⟩ := real_ray_conjugate_index chi real a ta i big ne
    have hcc := congrArg (starRingEnd ℂ) wc
    rw [map_mul] at hcc
    have WC : w * starRingEnd ℂ w=1 := by
      simp only [Complex.mul_conj',hw,one_pow,Complex.ofReal_one]
    have C : w*a j = (‖a i‖:ℂ)*u := by
      calc
        w*a j = w*(1*(starRingEnd ℂ (a i))) := by rw [jc,one_mul]
        _ = w^2*((starRingEnd ℂ w)*(starRingEnd ℂ (a i))) := by rw [←WC]; ring
        _ = _ := by rw [hcc]; simp [u]; ring
    have zj : z j=(x:ℂ)*u := by
      dsimp only [z,x]; rw [mul_assoc,C,←mul_assoc,←Complex.ofReal_mul]
    have J : (9/10:ℝ)/s-1≤H (z j) := by
      rw [zj]
      exact rotated_geometric_near u hu sp x0 x1 xl xu (le_of_not_ge wide)
    have zeta : H ((r:ℂ)*u) ≤ 1/s := by
      have Bn : ‖(r:ℂ)*u‖=r := by simp [hu,abs_of_nonneg r0]
      have S := norm_sub_norm_le (1:ℂ) ((r:ℂ)*u)
      rw [norm_one,Bn,show 1-r=s by dsimp [r]; ring] at S
      calc
        _ ≤ ‖(r:ℂ)*u/(1-(r:ℂ)*u)‖ := Complex.re_le_norm _
        _ = r/‖1-(r:ℂ)*u‖ := by rw [norm_div,Bn]
        _ ≤ 1/s := div_le_div₀ (by norm_num) r1.le sp S
    have jm : j ∈ (univ : Finset (Fin d)).erase i := mem_erase.mpr ⟨ji,mem_univ _⟩
    have lo := sum_lower ((univ.erase i).erase j) z (fun l _ => inside l)
    have sumI := sum_erase_add univ (fun l => H (z l)) (mem_univ i)
    have sumJ := sum_erase_add (univ.erase i) (fun l => H (z l)) jm
    have card : (((univ.erase i).erase j).card:ℝ) ≤ D := by
      have cc : ((univ.erase i).erase j).card≤d := by
        exact card_erase_le.trans (by simp)
      exact (by exact_mod_cast cc : _ ≤ (d:ℝ)).trans dD
    have h : (9/10:ℝ)/s-1≤H (z i) := by
      have hh : (0:ℝ)≤(9/100)/s := by positivity
      linarith only [L,hh,show (9/10:ℝ)/s+(9/100)/s=(99/100)/s by ring]
    have P : H (z i)+H (z j) ≤ 1/s+6*D+1 := by
      rw [show 3/s=3*(1/s) by ring] at log
      linarith only [lo,card,sumI,sumJ,log,zeta,D1]
    exact Part53ExceptionalGate.two_roots_impossible D1 rfl h J P
end
end SuperPolyChar2.Part53RayNonrealGap
#print axioms SuperPolyChar2.Part53RayNonrealGap.real_ray_conjugate_index


#print axioms SuperPolyChar2.Part53RayNonrealGap.near_boundary_root_real

