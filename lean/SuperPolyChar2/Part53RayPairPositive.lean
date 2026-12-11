import SuperPolyChar2.Part53RayPrincipal

/-! # Coefficientwise Landau–Page positivity on a common joint ray modulus -/
namespace SuperPolyChar2.Part53RayPairPositive
open Polynomial Finset Char2Chowla.Part27a1
open Part53RayEuler Part53RayPolynomial Part53RaySeries
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

omit [Fintype K] in
private theorem ray_real_value (M : K[X]) (k : ℕ) (chi : Ray M k →* ℂ)
    (real : ∀ g, chi g=1 ∨ chi g= -1) (P : K[X]) (pm : P.Monic) :
    rayValue M k chi P pm=0 ∨ rayValue M k chi P pm=1 ∨ rayValue M k chi P pm= -1 := by
  unfold rayValue
  cases point M k P.natDegree ⟨P,pm,rfl⟩ with
  | none => exact Or.inl rfl
  | some g => exact Or.inr (real g)

omit [Fintype K] in
private theorem ray_point_mul (M : K[X]) (k : ℕ) (chi eta : Ray M k →* ℂ)
    (P : K[X]) (pm : P.Monic) :
    rayValue M k (chi*eta) P pm = rayValue M k chi P pm * rayValue M k eta P pm := by
  unfold rayValue
  cases point M k P.natDegree ⟨P,pm,rfl⟩ with
  | none => simp
  | some g => rfl

private theorem norm_pow_of_real {z : ℂ} (alt : z=0 ∨ z=1 ∨ z= -1) (n : ℕ) :
    -1≤(z^n).re ∧ (z^n).im=0 := by
  rcases alt with rfl|rfl|rfl
  · cases n <;> norm_num
  · simp
  · have E : ((-1:ℂ)^n).im=0 := by
      rw [show (-1:ℂ)=((-1:ℝ):ℂ) by norm_num,←Complex.ofReal_pow,Complex.ofReal_im]
    have H : ‖(-1:ℂ)^n‖=1 := by simp
    have F := Complex.abs_re_le_norm ((-1:ℂ)^n)
    rw [H] at F
    exact ⟨(abs_le.mp F).1,E⟩

/-- Actual zero-extended real rays on the same joint group give
the coefficientwise 1+a+b+ab inequality. The degree signs allow
positive- and negative-axis roots to be compared in the same test.
No coprimality assumption on the primes being summed is imposed. -/
theorem actual_pair_trace_positive [CharP K 2] (M : K[X]) (k : ℕ)
    (chi eta : Ray M k →* ℂ) (hc : ∀ g, chi g=1 ∨ chi g= -1)
    (he : ∀ g, eta g=1 ∨ eta g= -1)
    (s t : ℂ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) {n : ℕ} (hn : 0<n) :
    0≤(qK K:ℝ)^n+(s^n*(rayWeight M k chi).trace n).re+
      (t^n*(rayWeight M k eta).trace n).re+
        ((s*t)^n*(rayWeight M k (chi*eta)).trace n).re := by
  classical
  let x (P : K[X]) := if m : P.Monic then rayValue M k chi P m else 0
  let y (P : K[X]) := if m : P.Monic then rayValue M k eta P m else 0
  have pmul (P : K[X]) :
      (if m : P.Monic then (rayWeight M k (chi*eta)).value P m else 0) = x P*y P := by
    by_cases H : P.Monic
    · simp only [x,y,dite_eq_left H]
      exact ray_point_mul M k chi eta P H
    · simp [x,y,H]
  have xt (P : K[X]) : x P=0 ∨ x P=1 ∨ x P= -1 := by
    by_cases hP : P.Monic
    · simpa only [x,dite_eq_left hP] using ray_real_value M k chi hc P hP
    · simp [x,hP]
  have yt (P : K[X]) : y P=0 ∨ y P=1 ∨ y P= -1 := by
    by_cases hP : P.Monic
    · simpa only [y,dite_eq_left hP] using ray_real_value M k eta he P hP
    · simp [y,hP]
  have signed_pow {w z : ℂ} (hw : w=1 ∨ w= -1) (hz : z=0 ∨ z=1 ∨ z= -1) (e : ℕ) :
      -1≤(w^n*z^e).re ∧ (w^n*z^e).im=0 := by
    have hreal : (w^n*z^e).im=0 := by
      rw [Complex.mul_im,(norm_pow_of_real (Or.inr hw) n).2,(norm_pow_of_real hz e).2]
      ring
    have hn' : ‖w^n*z^e‖≤1 := by
      have w1 : ‖w‖=1 := by rcases hw with rfl|rfl <;> simp
      have z1 : ‖z‖≤1 := by rcases hz with rfl|rfl|rfl <;> simp
      rw [norm_mul,norm_pow,norm_pow,w1,one_pow,one_mul]
      exact pow_le_one₀ (norm_nonneg _) z1
    exact ⟨(abs_le.mp ((Complex.abs_re_le_norm _).trans hn')).1,hreal⟩
  have term (d : ℕ) (P : K[X]) :
      0 ≤ (d:ℝ)+(s^n*((d:ℂ)*(x P)^(n/d))).re+
        (t^n*((d:ℂ)*(y P)^(n/d))).re+
          ((s*t)^n*((d:ℂ)*(x P*y P)^(n/d))).re := by
    let a := s^n*(x P)^(n/d)
    let b := t^n*(y P)^(n/d)
    have ha := signed_pow hs (xt P) (n/d)
    have hb := signed_pow ht (yt P) (n/d)
    change -1≤a.re ∧ a.im=0 at ha
    change -1≤b.re ∧ b.im=0 at hb
    rw [show s^n*((d:ℂ)*(x P)^(n/d))=(d:ℂ)*a by dsimp [a];ring,
      show t^n*((d:ℂ)*(y P)^(n/d))=(d:ℂ)*b by dsimp [b];ring,
      show (s*t)^n*((d:ℂ)*(x P*y P)^(n/d))=(d:ℂ)*(a*b) by
        dsimp [a,b]; rw [mul_pow,mul_pow]; ring]
    simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,ha.2,hb.2,zero_mul,sub_zero]
    have p : 0≤(1+a.re)*(1+b.re) := mul_nonneg (by linarith [ha.1]) (by linarith [hb.1])
    nlinarith only [mul_nonneg (Nat.cast_nonneg d) p]
  have total : (∑ d ∈ n.divisors,∑ _P ∈ monicIrredFinsetK K d,(d:ℝ))=(qK K:ℝ)^n := by
    simp only [sum_const,nsmul_eq_mul]
    change ∑ d ∈ n.divisors,(Iq K d:ℝ)*d=_
    exact_mod_cast (by simpa only [mul_comm] using sum_divisors_mul_Iq_eq_pow (K:=K) n hn :
      ∑ d ∈ n.divisors,Iq K d*d=qK K^n)
  rw [←total]
  unfold MonicWeight.trace
  simp_rw [pmul]
  have H := sum_nonneg (s:=n.divisors) (fun d _ => sum_nonneg (s:=monicIrredFinsetK K d)
    (fun P _ => term d P))
  simpa only [x,y,rayWeight,Finset.mul_sum,Complex.re_sum,Finset.sum_add_distrib] using H

end
end SuperPolyChar2.Part53RayPairPositive
#print axioms SuperPolyChar2.Part53RayPairPositive.actual_pair_trace_positive