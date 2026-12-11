import SuperPolyChar2.Part53RayEuler

/-! # Real rays have no signed reciprocal root on the boundary

The formal Newton recurrence gives the nonnegative coefficients of the
zeta-times-signed-character product. Keeping the linear prime term makes
every positive even coefficient strictly positive; hence cancellation of
the zeta denominator cannot leave a polynomial.
-/
namespace SuperPolyChar2.Part53RayRealBoundary
open Polynomial Finset Char2Chowla.Part27a1
open Part53RayEuler Part53RaySeries
open scoped Classical

noncomputable section
set_option maxHeartbeats 850000

private theorem recurrent_poly_impossible {d : ℕ} (a : Fin d → ℂ)
    (p : ℂ[X]) (hp : p = ∏ i, (1-C (a i)*X))
    (h0 : p.coeff 0 = 1) (T : ℕ → ℂ)
    (trace : ∀ n, 0 < n → T n = -(∑ i, (a i)^n))
    (ti : ∀ n, 0 < n → (T n).im = 0)
    (tn : ∀ n, 0 < n → 0 ≤ (T n).re)
    (tp : ∀ n, 0 < n → Even n → 0 < (T n).re) : False := by
  have step (n : ℕ) :
      (n+1:ℝ)*(p.coeff (n+1)).re =
        ∑ i ∈ range (n+1), (T (i+1)).re*(p.coeff (n-i)).re := by
    have E := Part47i.root_recurrence a p hp n
    have H := congrArg Complex.re E
    simp only [Complex.re_sum, ←trace _ (Nat.succ_pos _), Complex.mul_re, ti _ (Nat.succ_pos _),
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at H
    push_cast at H
    exact H
  have nonneg (n : ℕ) : 0 ≤ (p.coeff n).re := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp [h0]
      | succ n =>
        have RHS : 0 ≤ ∑ i ∈ range (n+1), (T (i+1)).re*(p.coeff (n-i)).re :=
          sum_nonneg (fun i _ => mul_nonneg (tn _ (by omega))
            (ih _ (by omega)))
        rw [←step] at RHS
        exact nonneg_of_mul_nonneg_right RHS (by positivity)
  let n := 2 * (p.natDegree+1) - 1
  have npos : 0 < n+1 := by omega
  have ev : Even (n+1) := ⟨p.natDegree+1, by dsimp [n]; omega⟩
  have Tpos := tp (n+1) npos ev
  have H : (T (n+1)).re ≤ ∑ i ∈ range (n+1), (T (i+1)).re*(p.coeff (n-i)).re := by
    have E := single_le_sum (f := fun i => (T (i+1)).re*(p.coeff (n-i)).re)
      (fun i _ => mul_nonneg (tn _ (by omega)) (nonneg _)) (show n ∈ range (n+1) from mem_range.mpr (by omega))
    simpa only [Nat.sub_self,h0,Complex.one_re,mul_one] using E
  rw [←step,coeff_eq_zero_of_natDegree_lt (show p.natDegree < n+1 by dsimp [n]; omega),
    Complex.zero_re,mul_zero] at H
  exact (not_lt_of_ge H) Tpos

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

private theorem sign_mul_closed {x y : ℂ} (hx : x=1 ∨ x= -1)
    (hy : y=0 ∨ y=1 ∨ y= -1) : x*y=0 ∨ x*y=1 ∨ x*y= -1 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> norm_num

private theorem sign_pow {x : ℂ} (h : x=1 ∨ x= -1) (n : ℕ) :
    x^n=1 ∨ x^n= -1 := by
  rcases h with rfl|rfl
  · simp
  · exact neg_one_pow_eq_or ℂ n

private theorem sign_pow_re {x : ℂ} (hx : x=0 ∨ x=1 ∨ x= -1) (n : ℕ) :
    0 ≤ (1+x^n).re ∧ (1+x^n).im = 0 := by
  cases n with
  | zero => norm_num
  | succ n =>
    rcases hx with rfl|rfl|rfl
    · simp
    · simp
    · rcases sign_pow (Or.inr (rfl : (-1:ℂ) = -1)) (n+1) with h|h <;> rw [h] <;> norm_num

private theorem sign_pow_even_pos {x : ℂ} (hx : x=0 ∨ x=1 ∨ x= -1) {n : ℕ}
    (hn : 0 < n) (ev : Even n) : 0 < (1+x^n).re := by
  rcases hx with rfl|rfl|rfl
  · simp [zero_pow hn.ne']
  · norm_num
  · rw [Even.neg_one_pow ev]; norm_num

private theorem trace_nonnegative (v : MonicWeight K)
    (vr : ∀ P hp, v.value P hp=0 ∨ v.value P hp=1 ∨ v.value P hp= -1)
    (s : ℂ) (hs : s=1 ∨ s= -1) (n : ℕ) (hn : 0 < n) :
    let T := (qK K:ℂ)^n+s^n*v.trace n
    T.im=0 ∧ 0 ≤ T.re ∧ (Even n → 0 < T.re) := by
  classical
  let x (P : K[X]) := if pm : P.Monic then v.value P pm else 0
  let term (d : ℕ) (P : K[X]) := (d:ℂ)*(1+((s^d)*x P)^(n/d))
  have xt (P : K[X]) : x P=0 ∨ x P=1 ∨ x P= -1 := by
    by_cases pm : P.Monic
    · simpa only [x,dite_eq_left pm] using vr P pm
    · simp [x,pm]
  have tr (d : ℕ) (P : K[X]) :
      0 ≤ (term d P).re ∧ (term d P).im = 0 := by
    have h := sign_pow_re (sign_mul_closed (sign_pow hs d) (xt P)) (n/d)
    constructor
    · simp only [term,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
      exact mul_nonneg (Nat.cast_nonneg d) h.1
    · simp [term, Complex.mul_im,h.2]
  have total : (∑ d ∈ n.divisors,∑ _P ∈ monicIrredFinsetK K d,(d:ℂ))=(qK K:ℂ)^n := by
    simp only [sum_const,nsmul_eq_mul]
    change ∑ d ∈ n.divisors,(Iq K d:ℂ)*d=_
    exact_mod_cast (by simpa only [mul_comm] using sum_divisors_mul_Iq_eq_pow (K:=K) n hn :
      ∑ d ∈ n.divisors,Iq K d*d=qK K^n)
  have decomp : (qK K:ℂ)^n+s^n*v.trace n =
      ∑ d ∈ n.divisors, ∑ P ∈ monicIrredFinsetK K d,term d P := by
    rw [←total,MonicWeight.trace,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro P _
    dsimp [term,x]
    rw [mul_add,mul_one,mul_pow,←pow_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    ring
  dsimp only
  rw [decomp, Complex.im_sum, Complex.re_sum]
  simp_rw [Complex.im_sum, Complex.re_sum]
  refine ⟨by simp [fun d P => (tr d P).2],sum_nonneg (fun d _ => sum_nonneg (fun P _ => (tr d P).1)),?_⟩
  intro ev
  have one : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n,hn.ne'⟩
  have Xmem : (X:K[X]) ∈ monicIrredFinsetK K 1 :=
    mem_monicIrredFinsetK.mpr ⟨monic_X,natDegree_X,irreducible_X⟩
  have xp : 0 < (term 1 X).re := by
    simpa [term] using sign_pow_even_pos (sign_mul_closed hs (xt X)) hn ev
  exact xp.trans_le <| (single_le_sum (f:=fun P : K[X] => (term 1 P).re)
    (fun P _ => (tr 1 P).1) Xmem).trans <|
    single_le_sum (f:=fun d => ∑ P ∈ monicIrredFinsetK K d,(term d P).re)
      (fun d _ => sum_nonneg (fun P _ => (tr d P).1)) one


/-- No ±q reciprocal root for any real monic weight with a polynomial
degree series. This concludes via positivity, not a Weil bound. -/
theorem no_signed_boundary_root (v : MonicWeight K)
    (vr : ∀ P hp, v.value P hp=0 ∨ v.value P hp=1 ∨ v.value P hp= -1)
    (p : ℂ[X]) (hc : ∀ n, p.coeff n = v.coeff n)
    {d : ℕ} (a : Fin d → ℂ) (ha : p=∏ i, (1-C (a i)*X))
    (s : ℂ) (hs : s=1 ∨ s= -1) (i0 : Fin d) :
    a i0 ≠ s*(qK K:ℂ) := by
  intro hit
  let b (i : Fin d) := if i=i0 then 0 else s*a i
  let p' : ℂ[X] := ∏ i, (1-C (b i)*X)
  let T (n : ℕ) := (qK K:ℂ)^n+s^n*v.trace n
  have h0 : p'.coeff 0=1 := by simp [p', coeff_zero_eq_eval_zero, eval_prod]
  have sum_eq (n : ℕ) (hn : 0<n) :
      (∑ i, (s*a i)^n) = (qK K:ℂ)^n + ∑ i, (b i)^n := by
    have ht (i : Fin d) : (s*a i)^n = (if i=i0 then (qK K:ℂ)^n else 0)+(b i)^n := by
      by_cases he : i=i0
      · subst i
        have ss : s*s=1 := by rcases hs with rfl|rfl <;> norm_num
        rw [hit,←mul_assoc,ss,one_mul,ite_eq_left rfl,show b i0=0 by simp [b],
          zero_pow hn.ne',add_zero]
      · simp [b,he]
    simp_rw [ht, sum_add_distrib]
    simp
  have eq_tr (n : ℕ) (hn : 0<n) : T n = -(∑ i, (b i)^n) := by
    dsimp [T]
    rw [trace_from_polynomial v p hc a ha n (by omega),mul_neg,mul_sum]
    simp_rw [←mul_pow]
    rw [sum_eq n hn]
    ring
  exact recurrent_poly_impossible b p' rfl h0 T eq_tr
    (fun n hn => (trace_nonnegative v vr s hs n hn).1)
    (fun n hn => (trace_nonnegative v vr s hs n hn).2.1)
    (fun n hn => (trace_nonnegative v vr s hs n hn).2.2)

theorem actual_ray_no_signed_boundary {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k →* ℂ) (non : ∃ g, chi g ≠ 1)
    (real : ∀ g, chi g=1 ∨ chi g= -1)
    {d : ℕ} (a : Fin d → ℂ)
    (ha : Part53RayPolynomial.rayPolynomial M k chi=∏ i, (1-C (a i)*X))
    (s : ℂ) (hs : s=1 ∨ s= -1) (i : Fin d) :
    a i ≠ s*(qK K:ℂ) := by
  apply no_signed_boundary_root (rayWeight M k chi) ?_ _ ?_ a ha s hs i
  · intro P hp
    change Part53RayPolynomial.rayValue M k chi P hp=0 ∨
      Part53RayPolynomial.rayValue M k chi P hp=1 ∨
      Part53RayPolynomial.rayValue M k chi P hp= -1
    unfold Part53RayPolynomial.rayValue
    cases point M k P.natDegree ⟨P,hp,rfl⟩ with
    | none => exact Or.inl rfl
    | some g => exact Or.inr (real g)
  · intro n
    exact (Part53RayPolynomial.coeff_rayPolynomial hm chi non n).trans (ray_coeff M k chi n).symm

end
end SuperPolyChar2.Part53RayRealBoundary
#print axioms SuperPolyChar2.Part53RayRealBoundary.actual_ray_no_signed_boundary


