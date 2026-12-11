import SuperPolyChar2.Part53HayesMass

/-! # Exact square mass of a normalized binary digit transform -/
namespace SuperPolyChar2.Part53HayesParseval
open Finset
open scoped Classical
noncomputable section

theorem real_parseval {X I : Type*} [Fintype X] [Fintype I]
    (w : I→X→ℝ) (f : X→ℝ) (C : ℝ)
    (orth : ∀ x y, (∑ i,w i x*w i y)=if x=y then C else 0) :
    (∑ i,(∑ x,f x*w i x)^2)=C*∑ x,(f x)^2 := by
  classical
  have one (i : I) :
      (∑ x,f x*w i x)^2 = ∑ x,∑ y,(f x*f y)*(w i x*w i y) := by
    rw [pow_two,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    ring
  simp_rw [one]
  rw [sum_comm]
  calc
    _ = ∑ x, ∑ y, (f x*f y)*(∑ i,w i x*w i y) := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      simp_rw [mul_sum]
    _ = _ := by
      simp_rw [orth,mul_ite,mul_zero]
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      rw [sum_eq_single x]
      · simp only [ite_true]
        ring
      · intro y _ hn
        simp [Ne.symm hn]
      · simp

/-- Phase values may be complex although the binary Walsh signs are
real. The diagonal requires precisely the cardinality of the digit
space; normalization is by that same cardinality. -/
theorem complex_parseval_norm_one {X I : Type*} [Fintype X] [Nonempty X] [Fintype I]
    (w : I→X→ℝ) (f : X→ℂ) (unit : ∀ x,‖f x‖=1)
    (orth : ∀ x y, (∑ i,w i x*w i y)=if x=y then (Fintype.card X:ℝ) else 0) :
    (∑ i,‖(∑ x,f x*(w i x:ℂ))/(Fintype.card X:ℂ)‖^2)=1 := by
  let q : ℝ := Fintype.card X
  have qp : 0<q := by dsimp [q]; exact_mod_cast Fintype.card_pos (α:=X)
  have re (i : I) : (∑ x,f x*(w i x:ℂ)).re=∑ x,(f x).re*w i x := by
    simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have im (i : I) : (∑ x,f x*(w i x:ℂ)).im=∑ x,(f x).im*w i x := by
    simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
  have H : (∑ i,‖∑ x,f x*(w i x:ℂ)‖^2)=q^2 := by
    simp_rw [Complex.sq_norm,Complex.normSq_apply,re,im,←pow_two]
    rw [sum_add_distrib,real_parseval w (fun x => (f x).re) q orth,
      real_parseval w (fun x => (f x).im) q orth,←mul_add,←sum_add_distrib]
    have ht (x : X) : (f x).re^2+(f x).im^2=1 := by
      have E := Complex.sq_norm (f x)
      rw [unit x,one_pow,Complex.normSq_apply] at E
      rw [pow_two,pow_two,←E]
    simp_rw [ht]
    simp [q,pow_two]
  simp only [norm_div,Complex.norm_natCast,div_pow,←sum_div]
  change (∑ i,‖∑ x,f x*(w i x:ℂ)‖^2)/q^2=1
  rw [H,div_self (pow_ne_zero 2 qp.ne')]

end
end SuperPolyChar2.Part53HayesParseval
#print axioms SuperPolyChar2.Part53HayesParseval.complex_parseval_norm_one