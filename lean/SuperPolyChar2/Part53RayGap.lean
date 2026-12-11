import SuperPolyChar2.Part53RayLog

/-! # Quantitative exclusion of exceptional roots when the ray square is nonprincipal -/
namespace SuperPolyChar2.Part53RayGap
open Polynomial Finset Char2Chowla.Part27a1
open Part53RayEuler Part53RaySeries
open scoped Classical
noncomputable section

def H (z : ℂ) : ℝ := (z/(1-z)).re

theorem H_ge {z : ℂ} (inside : ‖z‖ < 1) : -(1/2:ℝ) ≤ H z := by
  have zn : (1:ℂ)-z ≠ 0 := by
    intro hz
    have hz' : z=1 := (sub_eq_zero.mp hz).symm
    simp [hz'] at inside
  have rep : z/(1-z)=(1-z)⁻¹-1 := by field_simp; ring
  have norm2 := Complex.sq_norm z
  rw [Complex.normSq_apply] at norm2
  have h : z.re^2+z.im^2<1 := by
    rw [pow_two,pow_two,←norm2]
    nlinarith only [inside,norm_nonneg z]
  have eq : H z=(1-z.re)/((1-z.re)^2+z.im^2)-1 := by
    unfold H
    rw [rep,Complex.sub_re,Complex.inv_re,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,zero_sub,neg_mul_neg,pow_two]
  rw [eq]
  exact Part53ExceptionalGate.half_lower h

theorem sum_lower {I : Type*} (S : Finset I) (z : I → ℂ)
    (inside : ∀ i∈S, ‖z i‖<1) :
    -(S.card:ℝ)/2 ≤ ∑ i∈S,H (z i) := by
  calc
    _ = ∑ _i∈S, (-(1/2:ℝ)) := by simp [div_eq_mul_inv]
    _ ≤ _ := sum_le_sum fun i hi => H_ge (inside i hi)

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Degree-uniform zero-free window for the actual nonprincipal square
case. No character with nonprincipal square can contribute the real
exception. The factor counts d,e can use the joint conductor bound. -/
theorem no_exception_of_square_nonprincipal {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k →* ℂ) {d e : ℕ} (a : Fin d → ℂ) (b : Fin e → ℂ)
    (ta : ∀ n : ℕ, 1 ≤ n → (rayWeight M k chi).trace n = -(∑ i, (a i)^n))
    (tb : ∀ n : ℕ, 1 ≤ n → (rayWeight M k (chi^2)).trace n = -(∑ i, (b i)^n))
    {D : ℝ} (D1 : 1≤D) (dD : (d:ℝ)≤D) (eD : (e:ℝ)≤D) (i : Fin d) :
    ‖a i‖ ≤ (qK K:ℝ)*(1-1/(100000*D)) := by
  let s : ℝ := 1/(1000*D)
  let r : ℝ := 1-s
  let q : ℝ := qK K
  have qp : 0<q := qK_cast_pos
  have sp : 0<s := by dsimp [s]; positivity
  have ssm : s≤1/1000 := by
    dsimp [s]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have rp : 0<r := by dsimp [r]; linarith
  have r1 : r<1 := by dsimp [r]; linarith
  have s100 : 1/(100000*D) = s/100 := by dsimp [s]; ring
  rw [s100]
  by_contra! gap
  have ap : 0<‖a i‖ := (mul_pos qp (by linarith)).trans gap
  have an : a i ≠ 0 := norm_pos_iff.mp ap
  let w : ℂ := (‖a i‖:ℂ)/a i
  have hw : ‖w‖=1 := by simp [w,ap.ne']
  have wcancel : w*a i=(‖a i‖:ℂ) := div_mul_cancel₀ _ an
  let z (j : Fin d) := ((r/q:ℝ):ℂ)*w*a j
  let u (j : Fin e) := ((r/q:ℝ):ℂ)*(w^2)*b j
  have rq0 : 0≤r/q := div_nonneg rp.le qp.le
  have inside (c : ℂ) (hc : ‖c‖=1) (x : ℂ) (hx : ‖x‖≤q) :
      ‖((r/q:ℝ):ℂ)*c*x‖<1 := by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg rq0,hc,mul_one]
    exact ((mul_le_mul_of_nonneg_left hx rq0).trans_eq (div_mul_cancel₀ _ qp.ne')).trans_lt r1
  have hz (j : Fin d) : ‖z j‖<1 := inside w hw _ (ray_spectral_radius hm chi a ta j)
  have hw2 : ‖w^2‖=1 := by rw [norm_pow,hw,one_pow]
  have hu (j : Fin e) : ‖u j‖<1 := inside (w^2) hw2 _ (ray_spectral_radius hm (chi^2) b tb j)
  have log : 4*(∑ j,H (z j))+(∑ j,H (u j))≤3*r/(1-r) :=
    Part53RayLog.actual_three_four_one_log hm chi a b ta tb w hw rp.le r1
  have S2 : -(e:ℝ)/2 ≤ ∑ j,H (u j) := by
    simpa using sum_lower univ u (fun j _ => hu j)
  have S1 := sum_lower (univ.erase i) z (fun j _ => hz j)
  have C1 : ((univ.erase i).card:ℝ) ≤ d := by
    exact_mod_cast (by simp : (univ.erase i).card≤d)
  have main := sum_erase_add univ (fun j => H (z j)) (mem_univ i)
  have zr : z i = ((r/q*‖a i‖:ℝ):ℂ) := by
    dsimp only [z]
    rw [mul_assoc,wcancel,Complex.ofReal_mul]
  let x := r/q*‖a i‖
  have x0 : 0≤x := mul_nonneg rq0 (norm_nonneg _)
  have x1 : x<1 := by simpa only [zr,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤r/q*‖a i‖ from x0)] using hz i
  have xbound : 1-x≤(101/100:ℝ)*s := by
    have tmp := mul_le_mul_of_nonneg_left gap.le rq0
    have eq : r/q*(q*(1-s/100))=r*(1-s/100) := by field_simp
    rw [eq] at tmp
    dsimp [x] at *
    rw [show r=1-s by rfl] at tmp
    nlinarith only [tmp,sq_nonneg s]
  have lower : (99/100:ℝ)/s-1≤H (z i) := by
    unfold H
    rw [zr,←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re]
    change (99/100:ℝ)/s-1≤x/(1-x)
    have E : x/(1-x)=1/(1-x)-1 := by field_simp; ring
    rw [E,sub_le_sub_iff_right]
    apply (div_le_div_iff₀ sp (by linarith : 0<1-x)).mpr
    nlinarith only [xbound,sp]
  have rden : 3*r/(1-r)=3/s-3 := by
    have hr : r=1-s := rfl
    rw [hr,show 1-(1-s)=s by ring]
    field_simp
  rw [rden] at log
  have size : 4*H (z i)≤3/s+(92/100:ℝ)/s+3*D+1 := by
    have sx : 0≤(92/100:ℝ)/s := by positivity
    linarith only [log,main,S1,S2,C1,dD,eD,sx]
  exact Part53ExceptionalGate.wide_root_impossible D1 rfl lower size

end
end SuperPolyChar2.Part53RayGap
#print axioms SuperPolyChar2.Part53RayGap.no_exception_of_square_nonprincipal