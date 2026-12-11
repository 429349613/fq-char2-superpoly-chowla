import SuperPolyChar2.Part53FiniteGaussSupport
import SuperPolyChar2.Part53HayesParseval

/-! # Fourth mass of the actual finite primitive Gauss factor -/
namespace SuperPolyChar2.Part53FiniteGaussMass
open Polynomial Finset Part47c Part48b Part53FiniteGaussSupport
open scoped Classical
noncomputable section

private theorem raw_parseval {I X : Type*} [Fintype I] [Fintype X]
    (w : I→X→ℝ) (f : X→ℂ) (C : ℝ)
    (orth : ∀ x y,(∑ i,w i x*w i y)=if x=y then C else 0) :
    (∑ i,‖∑ x,f x*(w i x:ℂ)‖^2)=C*∑ x,‖f x‖^2 := by
  have re (i : I) : (∑ x,f x*(w i x:ℂ)).re=∑ x,(f x).re*w i x := by
    simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have im (i : I) : (∑ x,f x*(w i x:ℂ)).im=∑ x,(f x).im*w i x := by
    simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
  simp_rw [Complex.sq_norm,Complex.normSq_apply,re,im,←pow_two]
  rw [sum_add_distrib,Part53HayesParseval.real_parseval w (fun x => (f x).re) C orth,
    Part53HayesParseval.real_parseval w (fun x => (f x).im) C orth,←mul_add,←sum_add_distrib]

variable {R : Type*} [CommRing R] [Fintype R]

/-- Translate along a pairing witness to give exact additive
orthogonality over any binary finite residue ring. -/
theorem sign_orth (two : (2:R)=0) (psi : R→ℝ) (p0 : psi 0=1) (add : ∀ x y,psi (x+y)=psi x*psi y)
    (detect : ∀ x≠0, ∃ z,psi (z*x)= -1) (x y : R) :
    (∑ i,psi (i*x)*psi (i*y))=if x=y then (Fintype.card R:ℝ) else 0 := by
  classical
  simp_rw [←add,←mul_add]
  by_cases h : x=y
  · subst y
    have hz : x+x=0 := by
      rw [←two_mul,two,zero_mul]
    simp [hz,p0]
  · rw [ite_eq_right h]
    have nz : x+y≠0 := by
      intro xy
      have yy : y+y=0 := by
          rw [←two_mul,two,zero_mul]
      exact h (by calc
        x = x+(y+y) := by rw [yy,add_zero]
        _ = (x+y)+y := by rw [add_assoc]
        _ = y := by simp [xy])
    obtain ⟨z,hz⟩ := detect (x+y) nz
    have E : (∑ i,psi ((i+z)*(x+y)))=∑ i,psi (i*(x+y)) :=
      Fintype.sum_equiv (Equiv.addRight z) _ _ (fun _ => rfl)
    simp only [add_mul,add,hz,mul_neg,mul_one,sum_neg_distrib] at E
    linarith only [E]

variable {K : Type*} [Field K] [CharP K 2]

/-- Exact primitive finite Gauss fourth mass with normalization by the
unit count. Only the perfect additive pairing of the residue phase
must be supplied. No analytic inequality is used. -/
theorem primitive_fourth_mass {m : K[X]} [Fintype (AdjoinRoot m)] (hm : m.Monic)
    (chi : PolynomialCharacter m) (prim : Primitive chi) (psi : AdjoinRoot m→ℝ)
    (p0 : psi 0=1) (add : ∀ x y,psi (x+y)=psi x*psi y)
    (detect : ∀ x≠0,∃ z,psi (z*x)= -1) :
    let phi := ((univ : Finset (AdjoinRoot m)).filter IsUnit).card
    (∑ x,‖transform (residueCharacter chi) (fun u => (psi u:ℂ)) x/(phi:ℂ)‖^4)
      = (Fintype.card (AdjoinRoot m):ℝ)^2/(phi:ℝ)^3 := by
  classical
  intro phi
  let g := transform (residueCharacter chi) (fun u => (psi u:ℂ))
  have phip : 0<phi := card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,isUnit_one⟩⟩
  have phir : (0:ℝ)<phi := by exact_mod_cast phip
  have input (x : AdjoinRoot m) : ‖residueCharacter chi x‖=if IsUnit x then 1 else 0 := by
    obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
    change ‖val chi (AdjoinRoot.mk m a)‖=_
    rw [val_mk,chi.norm_eq]
    by_cases h : IsCoprime a m
    · rw [ite_eq_left h,ite_eq_left ((Part46l4.unit_mk_iff m a).mpr h)]
    · rw [ite_eq_right h,ite_eq_right (fun hh => h ((Part46l4.unit_mk_iff m a).mp hh))]
  have flat (x : AdjoinRoot m) : ‖g x‖ = if IsUnit x then ‖g 1‖ else 0 := by
    by_cases hx : IsUnit x
    · have E := unit_reindex (residueCharacter chi) (fun u => (psi u:ℂ)) 1 hx.unit
      simp only [one_mul,hx.unit_spec] at E
      have eq := congrArg norm E
      change ‖residueCharacter chi x*g x‖=‖g 1‖ at eq
      rw [ite_eq_left hx]
      simpa only [norm_mul,input,ite_eq_left hx,one_mul] using eq
    · have E := primitive_transform_support hm chi prim (fun u => (psi u:ℂ)) hx
      change g x=0 at E
      rw [E,norm_zero,ite_eq_right hx]
  have scale (n : ℕ) (hn : n≠0) :
      (∑ x : AdjoinRoot m,‖g x‖^n)=(phi:ℝ)*‖g 1‖^n := by
    rw [sum_congr rfl (fun x _ => congrArg (fun t : ℝ => t^n) (flat x))]
    simp only [ite_pow,zero_pow hn]
    rw [←sum_filter]
    rw [sum_const,nsmul_eq_mul]
  have inp : (∑ x : AdjoinRoot m,‖residueCharacter chi x‖^2)=(phi:ℝ) := by
    simp_rw [input,ite_pow,one_pow,zero_pow (by decide : (2:ℕ)≠0)]
    exact sum_boole IsUnit _
  have two : (2:AdjoinRoot m)=0 := by
    change (↑(2:ℕ):AdjoinRoot m)=0
    rw [←map_natCast (AdjoinRoot.of m) 2,CharP.cast_eq_zero K 2,map_zero]
  have E := raw_parseval (fun i x : AdjoinRoot m => psi (i*x))
    (fun x => residueCharacter chi x) (Fintype.card (AdjoinRoot m):ℝ) (sign_orth two psi p0 add detect)
  change (∑ x : AdjoinRoot m,‖g x‖^2)=_ at E
  rw [inp,scale 2 (by decide),mul_comm (Fintype.card (AdjoinRoot m):ℝ)] at E
  have N : ‖g 1‖^2=(Fintype.card (AdjoinRoot m):ℝ) := mul_left_cancel₀ phir.ne' E
  change (∑ x : AdjoinRoot m,‖g x/(phi:ℂ)‖^4)=_
  simp only [norm_div,Complex.norm_natCast,div_pow,←sum_div]
  rw [scale 4 (by decide),show ‖g 1‖^4=(‖g 1‖^2)^2 by ring,N]
  field_simp

end
end SuperPolyChar2.Part53FiniteGaussMass
#print axioms SuperPolyChar2.Part53FiniteGaussMass.primitive_fourth_mass