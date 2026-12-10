import SuperPolyChar2.Part46lFixedPrimeProgressions
import SuperPolyChar2.Part47iEulerIdentity

/-! # Nonvanishing at the two real boundary points for quadratic characters

The coefficients of the zeta product are reconstructed from the actual
prime-power traces. On every positive even degree the contribution from a
linear prime makes the logarithmic coefficient strictly positive.
-/

namespace SuperPolyChar2.Part46l

open Finset Polynomial Char2Chowla.Part27a1 Part47c
open scoped Classical
attribute [local instance] fintypeMonicDegK

private def convolution (q : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), q^(n-j)*a j

private theorem convolution_succ (q : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    convolution q a (n+1) = q * convolution q a n + a (n+1) := by
  unfold convolution
  rw [sum_range_succ,mul_sum]
  simp only [Nat.sub_self,pow_zero,one_mul]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [show n+1-j=(n-j)+1 by have := mem_range.mp hj; omega,pow_succ]; ring

private theorem geom_part (q : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Icc 1 (n+1), q^j*a (n+1-j)) = q * convolution q a n := by
  have hset : Icc 1 (n+1) = Ico 1 (n+2) := by ext i; simp; omega
  rw [hset,sum_Ico_eq_sum_range,convolution,mul_sum]
  simp only [show n+2-1=n+1 by omega]
  rw [←sum_range_reflect (fun j => q*(q^(n-j)*a j)) (n+1)]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  simp only [show n+1-1=n by omega,show n+1-(1+j)=n-j by omega,
    show n-(n-j)=j by omega,pow_add,pow_one]
  ring

/-- The finite Newton recurrence for the convolution with the geometric
sequence. All coefficients and all index ranges are exact. -/
private theorem zeta_recurrence (q : ℝ) (a t : ℕ → ℝ)
    (H : ∀ n : ℕ, (n:ℝ)*a n=∑ j ∈ Icc 1 n, t j*a (n-j)) (n : ℕ) :
    (n:ℝ)*convolution q a n =
      ∑ j ∈ Icc 1 n, (q^j+t j)*convolution q a (n-j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (∑ j ∈ Icc 1 (n+1), (q^j+t j)*convolution q a (n+1-j)) =
      q * (∑ j ∈ Icc 1 n, (q^j+t j)*convolution q a (n-j)) +
        ∑ j ∈ Icc 1 (n+1), (q^j+t j)*a (n+1-j) := by
      rw [sum_Icc_succ_top (by omega : 1≤n+1),sum_Icc_succ_top (by omega : 1≤n+1),
        mul_sum,←add_assoc,←sum_add_distrib]
      simp only [Nat.sub_self]
      have const : convolution q a 0 = a 0 := by simp [convolution]
      rw [const]
      congr 1
      apply sum_congr rfl
      intro j hj
      have := (mem_Icc.mp hj).2
      rw [show n+1-j=(n-j)+1 by omega,convolution_succ]
      ring
    rw [hsplit, ←ih]
    simp_rw [add_mul]
    rw [sum_add_distrib,geom_part,←H,convolution_succ,Nat.cast_succ]
    ring

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {m : K[X]}

omit [Fintype K] [CharP K 2] in
private theorem real_values (χ : PolynomialCharacter m) (hχ : (sqChar χ).IsPrincipal) (f : K[X]) :
    χ.value f=0 ∨ χ.value f=1 ∨ χ.value f= -1 := by
  by_cases h : IsCoprime f m
  · exact Or.inr (sq_eq_one_iff.mp (hχ f h))
  · left
    exact norm_eq_zero.mp (by rw [χ.norm_eq,ite_eq_right h])

omit [CharP K 2] in
private theorem real_trace (χ : PolynomialCharacter m) (hχ : (sqChar χ).IsPrincipal) (n : ℕ) :
    (χ.eulerTrace n).im=0 := by
  classical
  unfold PolynomialCharacter.eulerTrace
  simp only [Complex.im_sum]
  apply sum_eq_zero
  intro d _
  apply sum_eq_zero
  intro P _
  rcases real_values χ hχ P with hv|hv|hv
  · by_cases hk : n/d=0 <;> simp [hv,hk]
  · simp [hv]
  · rw [hv,show (-1:ℂ) = ((-1:ℝ):ℂ) by norm_num, ←Complex.ofReal_pow,
      ←Complex.ofReal_natCast,←Complex.ofReal_mul,Complex.ofReal_im]

omit [CharP K 2] in
private theorem base_one (χ : PolynomialCharacter m) : χ.monicSum 0=1 := by
  have hF (F : MonicDegK K 0) : F.1=1 := by
    have he := Polynomial.eq_C_of_natDegree_eq_zero F.2.2
    rw [he] at *
    simpa using congrArg Polynomial.C (show (F.1.coeff 0)=1 by
      have := F.2.1.coeff_natDegree; rwa [F.2.2] at this)
  simp [PolynomialCharacter.monicSum,hF,card_monicDegK]

private theorem even_trace_positive (χ : PolynomialCharacter m) (hχ : (sqChar χ).IsPrincipal)
    (k : ℕ) (hk : 0<k) : 0 < (qK K : ℝ)^(2*k)+(χ.eulerTrace (2*k)).re := by
  classical
  let n := 2*k
  have hn : 0<n := by dsimp [n]; omega
  let v (d : ℕ) (P : K[X]) := (d:ℝ)+((d:ℂ)*χ.value P^(n/d)).re
  have term (d : ℕ) (P : K[X]) : 0≤v d P := by
    have h : ‖χ.value P‖ ≤ 1 := by rw [χ.norm_eq]; split <;> norm_num
    have hnorm : ‖(d:ℂ)*χ.value P^(n/d)‖ ≤ d := by
      rw [norm_mul,Complex.norm_natCast,norm_pow]
      exact mul_le_of_le_one_right (Nat.cast_nonneg d) (pow_le_one₀ (norm_nonneg _) h)
    have low := (abs_le.mp (Complex.abs_re_le_norm ((d:ℂ)*χ.value P^(n/d)))).1
    dsimp [v]; linarith
  have one : 0 < v 1 X := by
    dsimp [v,n]
    rcases real_values χ hχ X with e|e|e
    · simp [e,show 2*k ≠ 0 by omega]
    · simp [e]
    · simp [e,pow_mul]
  have hpos : 0 < ∑ d ∈ n.divisors, ∑ P ∈ monicIrredFinsetK K d, v d P := by
    apply sum_pos' (fun d _ => sum_nonneg (fun P _ => term d P))
    refine ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩,sum_pos' (fun P _ => term 1 P) ?_⟩
    exact ⟨X,mem_monicIrredFinsetK.mpr ⟨monic_X,natDegree_X,irreducible_X⟩,one⟩
  have total : (∑ d ∈ n.divisors, ∑ _P ∈ monicIrredFinsetK K d,(d:ℝ)) = (qK K:ℝ)^n := by
    simp only [sum_const,nsmul_eq_mul]
    change (∑ d ∈ n.divisors, (Iq K d:ℝ)*d) = _
    exact_mod_cast (by simpa only [mul_comm] using sum_divisors_mul_Iq_eq_pow (K:=K) n hn :
      ∑ d ∈ n.divisors,Iq K d*d = qK K^n)
  change 0 < (qK K:ℝ)^n+(χ.eulerTrace n).re
  rw [←total]
  simpa only [v,sum_add_distrib,PolynomialCharacter.eulerTrace,Complex.re_sum] using hpos

private theorem twist_edge_nonzero (χ : PolynomialCharacter m) (hm : m.Monic)
    (hprincipal : ¬χ.IsPrincipal) (hχ : (sqChar χ).IsPrincipal)
    (e : ℝ) (he : e^2=1) :
    χ.lPolynomial.eval ((e:ℂ)/(qK K:ℂ)) ≠ 0 := by
  classical
  let q : ℝ := qK K
  let a (n : ℕ) := e^n*(χ.monicSum n).re
  let t (n : ℕ) := e^n*(χ.eulerTrace n).re
  have qa : 0<q := qK_cast_pos (K:=K)
  have eabs : |e|=1 := by rcases sq_eq_one_iff.mp he with ee|ee <;> simp [ee]
  have a0 : a 0=1 := by simp [a,base_one]
  have recur (n : ℕ) : (n:ℝ)*a n=∑ j ∈ Icc 1 n,t j*a (n-j) := by
    have c := congrArg Complex.re (Part47i.monicSum_recurrence χ n)
    simp only [Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
      real_trace χ hχ,zero_mul,sub_zero] at c
    calc
      _ = e^n*((n:ℝ)*(χ.monicSum n).re) := by dsimp [a]; ring
      _ = _ := by rw [c,mul_sum]
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        dsimp [a,t]
        rw [show e^n = e^j*e^(n-j) by rw [←pow_add,Nat.add_sub_of_le (mem_Icc.mp hj).2]]
        ring
  have Dnonneg (j : ℕ) (hj : 0<j) : 0≤q^j+t j := by
    have ht : |t j|≤q^j := by
      rw [show |t j|=|(χ.eulerTrace j).re| by simp [t,abs_mul,abs_pow,eabs]]
      exact (Complex.abs_re_le_norm _).trans (χ.norm_eulerTrace_le hj)
    linarith [(abs_le.mp ht).1]
  have C0 : convolution q a 0=1 := by simp [convolution,a0]
  have Cnonneg (n : ℕ) : 0≤convolution q a n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n=0
      · rw [hn,C0]; norm_num
      have pos : 0<(n:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      apply nonneg_of_mul_nonneg_right _ pos
      rw [zeta_recurrence q a t recur]
      exact sum_nonneg fun j hj => mul_nonneg (Dnonneg j (mem_Icc.mp hj).1)
        (ih (n-j) (by have := mem_Icc.mp hj; omega))
  let N := 2*(m.natDegree+1)
  have large : m.natDegree≤N := by dsimp [N]; omega
  have npos : 0<N := by dsimp [N]; omega
  have strict : 0<convolution q a N := by
    have even := even_trace_positive χ hχ (m.natDegree+1) (by omega)
    have eN : e^N=1 := by simp [N,pow_mul,he]
    have dN : 0<q^N+t N := by simpa [q,t,eN,N] using even
    have pos : 0 < (N:ℝ)*convolution q a N := by
      rw [zeta_recurrence q a t recur]
      apply sum_pos' (fun j hj => mul_nonneg (Dnonneg j (mem_Icc.mp hj).1) (Cnonneg _))
      refine ⟨N,mem_Icc.mpr ⟨npos,le_rfl⟩,?_⟩
      simpa [C0] using dN
    exact pos_of_mul_pos_right pos (by positivity)
  intro hroot
  have eL : (∑ j ∈ range m.natDegree, (χ.monicSum j).re * (e/q)^j) = 0 := by
    rw [PolynomialCharacter.lPolynomial, eval_finsetSum] at hroot
    have eq := congrArg Complex.re hroot
    simp only [Complex.re_sum,eval_monomial,Complex.zero_re] at eq
    convert eq using 1
    apply sum_congr rfl
    intro j _
    have hc : (((e/q)^j:ℝ):ℂ) = ((e:ℂ)/(qK K:ℂ))^j := by simp [q]
    rw [←hc]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have poly : convolution q a N = q^N * ∑ j ∈ range m.natDegree, (χ.monicSum j).re*(e/q)^j := by
    unfold convolution
    rw [mul_sum]
    calc
      _ = ∑ j ∈ range m.natDegree, q^(N-j)*a j := by
        apply sum_subset_zero_on_sdiff (range_mono (by omega : m.natDegree ≤ N+1))
          ?_ (fun _ _ => rfl) |>.symm
        intro j hj
        have hd := mem_sdiff.mp hj
        have hj' : m.natDegree≤j := by have := hd.2; simp at this; omega
        simp [a,monic_sum_zero hm χ hprincipal hj']
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        have le : j≤N := by have := mem_range.mp hj; omega
        rw [show q^N=q^(N-j)*q^j by rw [←pow_add,Nat.sub_add_cancel le],div_pow]
        dsimp [a]
        field_simp
  rw [poly,eL,mul_zero] at strict
  exact lt_irrefl _ strict

/-- Both real boundary points are excluded for every nonprincipal quadratic
polynomial character, with no Riemann hypothesis for its L polynomial. -/
theorem quadratic_edge_nonzero (χ : PolynomialCharacter m) (hm : m.Monic)
    (hn : ¬χ.IsPrincipal) (hq : (sqChar χ).IsPrincipal) :
    χ.lPolynomial.eval ((qK K:ℂ)⁻¹) ≠ 0 ∧ χ.lPolynomial.eval (-((qK K:ℂ)⁻¹)) ≠ 0 := by
  constructor
  · simpa using twist_edge_nonzero χ hm hn hq 1 (by norm_num)
  · simpa [neg_div] using twist_edge_nonzero χ hm hn hq (-1) (by norm_num)

end SuperPolyChar2.Part46l
