import SuperPolyChar2.Part53RayNonrealGap

/-! # One near-boundary real reciprocal root, counted with multiplicity

The even Newton traces are enough. Squaring the normalized inverse roots
identifies both degree signs, so no principal-square Euler factors or
signed deletions enter the argument.
-/
namespace SuperPolyChar2.Part53RayOneRoot
open Polynomial Finset Char2Chowla.Part27a1
open Part53RayEuler Part53RaySeries Part53RayGap
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private theorem even_log_bound {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k →* ℂ) {d : ℕ} (a : Fin d → ℂ)
    (ta : ∀ n : ℕ, 1≤n → (rayWeight M k chi).trace n = -(∑ i,(a i)^n))
    {r : ℝ} (r0 : 0≤r) (r1 : r<1) :
    let z := fun (i : Fin d) => ((r/(qK K:ℝ)^2:ℝ):ℂ)*(a i)^2
    4*(∑ i,H (z i)) ≤ 4*(r/(1-r)) := by
  let q : ℝ := qK K
  have qp : 0<q := qK_cast_pos
  let c := r/q^2
  have c0 : 0≤c := div_nonneg r0 (sq_nonneg q)
  have cq : c*q^2=r := div_mul_cancel₀ _ (pow_ne_zero _ qp.ne')
  let z (i : Fin d) := (c:ℂ)*(a i)^2
  have inside (i : Fin d) (_ : i ∈ univ) : ‖z i‖<1 := by
    have B := pow_le_pow_left₀ (norm_nonneg (a i)) (ray_spectral_radius hm chi a ta i) 2
    simp only [z,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg c0,norm_pow]
    exact ((mul_le_mul_of_nonneg_left B c0).trans_eq cq).trans_lt r1
  have positive (n : ℕ) : 0≤r^(n+1)+(0:ℝ)-(∑ i,((z i)^(n+1)).re) := by
    let j := n+1
    have E := norm_trace_le (rayWeight M k chi) (norm_rayValue_le hm k chi)
      (show 1≤2*j by dsimp [j]; omega)
    rw [ta _ (by dsimp [j]; omega),norm_neg] at E
    have B := (Complex.re_le_norm (∑ i,(a i)^(2*j))).trans E
    have H' := mul_le_mul_of_nonneg_left B (pow_nonneg c0 j)
    rw [pow_mul,←mul_pow,cq] at H'
    have E' : (∑ i,((z i)^j).re)=c^j*(∑ i,(a i)^(2*j)).re := by
      simp only [z,mul_pow,←pow_mul,←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero,←mul_sum,Complex.re_sum]
    rw [E']
    linarith only [H']
  have zeroSum : HasSum (fun _ : ℕ => (0:ℝ)) 0 := by simp
  have G := Part53GeometricPage.log_derivative_bound univ z inside r0 r1 _ zeroSum positive
  change 4*(∑ i,H (z i)) ≤ 4*(r/(1-r))
  unfold H
  linarith only [G]

private theorem real_sq_norm {a : ℂ} (r : a.im=0) : a^2=(‖a‖^2:ℝ) := by
  have h : a.re^2 + a.im^2 = ‖a‖^2 := by
    have hh := Complex.sq_norm a
    rw [Complex.normSq_apply] at hh
    simpa only [pow_two] using hh.symm
  apply Complex.ext <;> simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,r,mul_zero,zero_mul,sub_zero,add_zero]
  nlinarith only [h,r]

theorem two_near_real_roots_impossible {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k →* ℂ) {d : ℕ} (a : Fin d → ℂ)
    (ta : ∀ n : ℕ, 1≤n → (rayWeight M k chi).trace n = -(∑ i,(a i)^n))
    {D : ℝ} (D1 : 1≤D) (dD : (d:ℝ)≤D)
    {i j : Fin d} (ri : (a i).im=0) (rj : (a j).im=0)
    (hi : (qK K:ℝ)*(1-1/(100000*D))<‖a i‖)
    (hj : (qK K:ℝ)*(1-1/(100000*D))<‖a j‖) :
    i=j := by
  let s : ℝ := 1/(1000*D)
  let r : ℝ := 1-s
  let q : ℝ := qK K
  have qp : 0<q := qK_cast_pos
  have sp : 0<s := by dsimp [s]; positivity
  have s1 : s≤1/1000 := by
    dsimp [s]; apply one_div_le_one_div_of_le (by norm_num); linarith
  have r0 : 0≤r := by dsimp [r]; linarith
  have r1 : r<1 := by dsimp [r]; linarith
  have ss : 1/(100000*D)=s/100 := by dsimp [s]; ring
  rw [ss] at hi hj
  let c := r/q^2
  have c0 : 0≤c := div_nonneg r0 (sq_nonneg q)
  have cq : c*q^2=r := div_mul_cancel₀ _ (pow_ne_zero _ qp.ne')
  let z (l : Fin d) := (c:ℂ)*(a l)^2
  have inside (l : Fin d) : ‖z l‖<1 := by
    have B := pow_le_pow_left₀ (norm_nonneg (a l)) (ray_spectral_radius hm chi a ta l) 2
    simp only [z,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg c0,norm_pow]
    exact ((mul_le_mul_of_nonneg_left B c0).trans_eq cq).trans_lt r1
  have lower (l : Fin d) (rl : (a l).im=0) (hl : q*(1-s/100)<‖a l‖) :
      (9/10:ℝ)/s-1 ≤ H (z l) := by
    let x := c*‖a l‖^2
    have xc : z l=(x:ℂ) := by
      dsimp [z,x]; rw [real_sq_norm rl,Complex.ofReal_mul]
    have xr : x≤r := by
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg (a l)) (ray_spectral_radius hm chi a ta l) 2) c0).trans_eq cq
    have xl : 1-x≤(103/100:ℝ)*s := by
      have h := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (show 0≤q*(1-s/100) by apply mul_nonneg qp.le; linarith) hl.le 2) c0
      have E : c*(q*(1-s/100))^2=r*(1-s/100)^2 := by rw [mul_pow,←mul_assoc,cq]
      rw [E] at h
      change r*(1-s/100)^2≤x at h
      have HH : 1-s/50 ≤ (1-s/100)^2 := by nlinarith only [sq_nonneg s]
      have HH' := mul_le_mul_of_nonneg_left HH r0
      dsimp [r] at HH'
      nlinarith only [h,HH',sq_nonneg s,sp]
    rw [xc]; unfold H
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re]
    have xp : 0<1-x := by linarith
    rw [show x/(1-x)=1/(1-x)-1 by field_simp; ring,sub_le_sub_iff_right]
    apply (div_le_div_iff₀ sp xp).mpr
    nlinarith only [xl,sp]
  have log : 4*(∑ l,H (z l))≤4*(r/(1-r)) := even_log_bound hm chi a ta r0 r1
  have top : ∑ l,H (z l)≤1/s+2*D+1 := by
    have E : r/(1-r)=1/s-1 := by dsimp [r]; rw [show 1-(1-s)=s by ring]; field_simp
    rw [E] at log
    linarith only [log,D1]
  apply Part53GeometricPage.uniqueness univ (fun l => H (z l)) D1 rfl
    (by simpa only [card_univ,Fintype.card_fin] using (show (d:ℝ)≤8*D by linarith only [dD,D1]))
    (fun l _ => H_ge (inside l)) top (mem_univ _) (mem_univ _) (lower i ri hi) (lower j rj hj)

theorem actual_ray_one_near_root {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k →* ℂ) (real : ∀ g, chi g=1 ∨ chi g= -1)
    {d : ℕ} (a : Fin d → ℂ)
    (ta : ∀ n : ℕ, 1≤n → (rayWeight M k chi).trace n = -(∑ i,(a i)^n))
    {D : ℝ} (D1 : 1≤D) (dD : (d:ℝ)≤D) {i j : Fin d}
    (hi : (qK K:ℝ)*(1-1/(100000*D))<‖a i‖)
    (hj : (qK K:ℝ)*(1-1/(100000*D))<‖a j‖) : i=j :=
  two_near_real_roots_impossible hm chi a ta D1 dD
    (Part53RayNonrealGap.near_boundary_root_real hm chi real a ta D1 dD i hi)
    (Part53RayNonrealGap.near_boundary_root_real hm chi real a ta D1 dD j hj) hi hj

end
end SuperPolyChar2.Part53RayOneRoot
#print axioms SuperPolyChar2.Part53RayOneRoot.actual_ray_one_near_root

