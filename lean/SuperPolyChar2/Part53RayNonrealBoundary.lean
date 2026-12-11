import SuperPolyChar2.Part53RayGap
import SuperPolyChar2.Part53RayRealBoundary

/-! # The fixed-ray strict spectral gap

For a real weight the last cosine can be summed over *all* primes, including
those deleted from its own Euler factors: a deleted prime contributes
(3 + Re(w^{2n}) ge 2). Thus the rotated principal pole has no deletion error.
-/
namespace SuperPolyChar2.Part53RayNonrealBoundary
open Polynomial Finset Char2Chowla.Part27a1
open Part53RayEuler Part53RaySeries Part53RayGap Part53RayLog
open Part53GeometricPage
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private theorem completed_trace_positive (v : MonicWeight K)
    (real : ∀ P hp, v.value P hp=0 ∨ v.value P hp=1 ∨ v.value P hp= -1)
    (w : ℂ) (hw : ‖w‖=1) {n : ℕ} (hn : 0<n) :
    0 ≤ 3*(qK K:ℝ)^n + 4*(w^n*v.trace n).re +
      ((w^2)^n).re*(qK K:ℝ)^n := by
  let a (P : K[X]) := if pm : P.Monic then v.value P pm else 0
  have alt (P : K[X]) : a P = 0 ∨ a P = 1 ∨ a P = -1 := by
    by_cases pm : P.Monic
    · simpa only [a,dite_eq_left pm] using real P pm
    · simp [a,pm]
  let z := w^n
  have zn : ‖z‖=1 := by simp [z,hw]
  have zn2 : z.re^2+z.im^2=1 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply,zn] at h
    nlinarith
  have wp : (w^2)^n=z^2 := by dsimp [z]; rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have term (d : ℕ) (P : K[X]) (hd : d ∈ n.divisors) :
      0 ≤ 3*(d:ℝ) + 4*(w^n*((d:ℂ)*(a P)^(n/d))).re +
        ((w^2)^n).re*d := by
    have pos : 0<n/d := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd))
      (Nat.pos_of_mem_divisors hd)
    have power : (a P)^(n/d)=0 ∨ (a P)^(n/d)=1 ∨ (a P)^(n/d)= -1 := by
      rcases alt P with hh|hh|hh
      · rw [hh,zero_pow pos.ne']; simp
      · simp [hh]
      · rw [hh]
        exact Or.inr (neg_one_pow_eq_or ℂ _)
    rw [show w^n*((d:ℂ)*(a P)^(n/d))=(d:ℂ)*(z*(a P)^(n/d)) by dsimp [z]; ring,wp]
    simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
    have zr : (z^2).re = 2*z.re^2-1 := by
      rw [pow_two,Complex.mul_re]
      nlinarith only [zn2]
    rw [zr]
    have dn : 0 ≤ (d:ℝ) := Nat.cast_nonneg d
    rcases power with h|h|h <;> rw [h]
    · simp only [Complex.zero_re,Complex.zero_im,mul_zero,sub_zero,add_zero]
      nlinarith only [dn,mul_nonneg dn (sq_nonneg z.re)]
    · simp only [Complex.one_re,Complex.one_im,mul_one,mul_zero,sub_zero]
      nlinarith only [mul_nonneg dn (sq_nonneg (z.re+1))]
    · simp only [Complex.neg_re,Complex.neg_im,Complex.one_re,Complex.one_im,neg_zero,
        mul_neg,mul_one,mul_zero,sub_zero]
      nlinarith only [mul_nonneg dn (sq_nonneg (z.re-1))]
  have total : (∑ d ∈ n.divisors,∑ _P ∈ monicIrredFinsetK K d,(d:ℝ))=(qK K:ℝ)^n := by
    simp only [sum_const,nsmul_eq_mul]
    change ∑ d ∈ n.divisors,(Iq K d:ℝ)*d=_
    exact_mod_cast (by simpa only [mul_comm] using sum_divisors_mul_Iq_eq_pow (K:=K) n hn :
      ∑ d ∈ n.divisors,Iq K d*d=qK K^n)
  rw [←total,MonicWeight.trace]
  have B := sum_nonneg (s:=n.divisors) (fun d hd =>
    sum_nonneg (s:=monicIrredFinsetK K d) (fun P _ => term d P hd))
  simpa only [a,Finset.mul_sum,Complex.re_sum,Finset.sum_add_distrib] using B

theorem real_ray_completed_log {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k →* ℂ) (real : ∀ g, chi g=1 ∨ chi g= -1)
    {d : ℕ} (a : Fin d → ℂ)
    (ta : ∀ n : ℕ, 1≤n → (rayWeight M k chi).trace n = -(∑ i,(a i)^n))
    (w : ℂ) (hw : ‖w‖=1) {r : ℝ} (r0 : 0≤r) (r1 : r<1) :
    4*(∑ i,H (((r/(qK K:ℝ):ℝ):ℂ)*w*a i)) ≤ 3*r/(1-r)+H ((r:ℂ)*w^2) := by
  let q : ℝ := qK K
  have qp : 0 < q := qK_cast_pos
  let s := r/q
  have sn : 0≤s := div_nonneg r0 qp.le
  have sq : s*q = r := div_mul_cancel₀ _ qp.ne'
  let z (i : Fin d) := (s:ℂ)*w*a i
  let B := (r:ℂ)*w^2
  have wz : ‖w^2‖=1 := by simp [hw]
  have ins (i : Fin d) (_ : i ∈ univ) : ‖z i‖<1 := by
    simp only [z,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg sn,hw,mul_one]
    exact ((mul_le_mul_of_nonneg_left (ray_spectral_radius hm chi a ta i) sn).trans_eq sq).trans_lt r1
  have Bin : ‖B‖<1 := by simpa [B,norm_mul,wz,abs_of_nonneg r0] using r1
  let v := rayWeight M k chi
  have vr (P) (hp : P.Monic) : v.value P hp=0 ∨ v.value P hp=1 ∨ v.value P hp= -1 := by
    change Part53RayPolynomial.rayValue M k chi P hp=0 ∨
      Part53RayPolynomial.rayValue M k chi P hp=1 ∨ Part53RayPolynomial.rayValue M k chi P hp= -1
    unfold Part53RayPolynomial.rayValue
    cases point M k P.natDegree ⟨P,hp,rfl⟩ with
    | none => exact Or.inl rfl
    | some g => exact Or.inr (real g)
  have pos (n : ℕ) : 0 ≤ 3*r^(n+1)+(B^(n+1)).re-
      4*(∑ i,((z i)^(n+1)).re) := by
    let j := n+1
    have base := completed_trace_positive v vr w hw (Nat.succ_pos n)
    change 0≤3*q^j+4*(w^j*(rayWeight M k chi).trace j).re+((w^2)^j).re*q^j at base
    rw [ta j (Nat.succ_pos n),mul_neg,Complex.neg_re] at base
    have L := mul_nonneg (pow_nonneg sn j) base
    have S : s^j*q^j=r^j := by rw [←mul_pow,sq]
    have BR : (B^j).re = r^j*((w^2)^j).re := by
      rw [show B=(r:ℂ)*w^2 by rfl,mul_pow,←Complex.ofReal_pow]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change 0 ≤ 3*r^j+(B^j).re-4*(∑ i,((z i)^j).re)
    rw [BR,←sum_rotated a w s j]
    rw [mul_add,mul_add,show s^j*(3*q^j)=3*(s^j*q^j) by ring,
        show s^j*(((w^2)^j).re*q^j)=(s^j*q^j)*((w^2)^j).re by ring,S] at L
    linarith only [L]
  have C : HasSum (fun n : ℕ => ((B)^(n+1)).re) (H B) := by
    unfold H
    simpa only [pow_succ',div_eq_mul_inv] using
      Complex.hasSum_re ((hasSum_geometric_of_norm_lt_one Bin).mul_left B)
  have R : HasSum (fun n : ℕ => r^(n+1)) (r/(1-r)) := by
    simpa only [pow_succ',div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one r0 r1).mul_left r
  have P : 0 ≤ ∑' n : ℕ, (3*r^(n+1)+(B^(n+1)).re-4*(∑ i,((z i)^(n+1)).re)) :=
    tsum_nonneg pos
  rw [(((R.mul_left 3).add C).sub ((hasSum_block univ z ins).mul_left 4)).tsum_eq] at P
  change 4*(∑ i,H (z i)) ≤ 3*r/(1-r)+H B
  change 0 ≤ 3*(r/(1-r))+H B-4*(∑ i,H (z i)) at P
  rw [show 3*r/(1-r)=3*(r/(1-r)) by ring]
  linarith only [P]


/-- Any actual boundary reciprocal root of a real ray lies at ±q. -/
theorem real_ray_boundary_axis {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k →* ℂ) (real : ∀ g, chi g=1 ∨ chi g= -1)
    {d : ℕ} (a : Fin d → ℂ)
    (ta : ∀ n : ℕ, 1≤n → (rayWeight M k chi).trace n = -(∑ i,(a i)^n))
    (i : Fin d) (edge : ‖a i‖=(qK K:ℝ)) :
    a i=(qK K:ℂ) ∨ a i= -(qK K:ℂ) := by
  let q : ℝ := qK K
  have qp : 0<q := qK_cast_pos
  have an : a i ≠ 0 := norm_pos_iff.mp (edge ▸ qp)
  let w : ℂ := (q:ℂ)/a i
  have hw : ‖w‖=1 := by
    simp [w,edge,abs_of_nonneg qp.le,show (qK K:ℝ)=q by rfl,qp.ne']
  have wc : w*a i = (q:ℂ) := div_mul_cancel₀ _ an
  by_contra! ax
  have wn : w^2 ≠ 1 := by
    intro hh
    rcases (sq_eq_one_iff.mp hh) with hw1|hw1
    · exact ax.1 (by simpa [hw1,q] using wc)
    · rw [hw1,neg_one_mul] at wc
      exact ax.2 (by simpa [q] using (neg_eq_iff_eq_neg.mp wc))
  let c : ℝ := ‖(1:ℂ)-w^2‖
  have cp : 0<c := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm wn))
  let A : ℝ := 2*d+2/c+2
  have Ap : 0<A := by dsimp [A]; positivity
  have A2 : 2≤A := by
    have H : 0≤2/c := by positivity
    dsimp [A]; linarith [Nat.cast_nonneg (α:=ℝ) d]
  let s := min (c/2) (1/A)
  have sp : 0<s := lt_min (by positivity) (by positivity)
  have sc : s≤c/2 := min_le_left _ _
  have sA : s≤1/A := min_le_right _ _
  have s2 : s≤(1/2:ℝ) := sA.trans (one_div_le_one_div_of_le (by norm_num) A2)
  let r := 1-s
  have r0 : 0≤r := by dsimp [r]; linarith
  have r1 : r<1 := by dsimp [r]; linarith
  let z (j : Fin d) := ((r/q:ℝ):ℂ)*w*a j
  let B := (r:ℂ)*w^2
  have rq0 : 0≤r/q := div_nonneg r0 qp.le
  have inside (j : Fin d) : ‖z j‖<1 := by
    simp only [z,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg rq0,hw,mul_one]
    exact ((mul_le_mul_of_nonneg_left (ray_spectral_radius hm chi a ta j) rq0).trans_eq
      (div_mul_cancel₀ _ qp.ne')).trans_lt r1
  have zz : z i = (r:ℂ) := by
    dsimp [z]
    rw [mul_assoc,wc,←Complex.ofReal_mul,div_mul_cancel₀ _ qp.ne']
  have hz : H (z i)=r/(1-r) := by
    rw [zz]; unfold H
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re]
  have lo := sum_lower (univ.erase i) z (fun j _ => inside j)
  have split := sum_erase_add univ (fun j => H (z j)) (mem_univ i)
  have card : ((univ.erase i).card:ℝ) ≤ d := by
    exact_mod_cast (by simp : (univ.erase i).card≤d)
  have log : 4*(∑ j,H (z j)) ≤ 3*r/(1-r)+H B :=
    real_ray_completed_log hm chi real a ta w hw r0 r1
  have wn2 : ‖w^2‖=1 := by simp [hw]
  have triangle : c ≤ ‖(1:ℂ)-B‖+s := by
    have decomp : (1:ℂ)-w^2 = (1-B)+(B-w^2) := by ring
    have hsB : ‖B-w^2‖=s := by
      have E : B-w^2 = -((s:ℂ)*w^2) := by
        dsimp [B,r]; push_cast; ring
      rw [E,norm_neg,norm_mul,wn2,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp]
    dsimp only [c]
    rw [decomp]
    have E := norm_add_le ((1:ℂ)-B) (B-w^2)
    rw [hsB] at E
    exact E
  have dl : c/2≤‖(1:ℂ)-B‖ := by linarith
  have Bn : ‖B‖=r := by simp [B,wn2,abs_of_nonneg r0]
  have Bu : H B≤2/c := by
    calc
      H B ≤ ‖B/(1-B)‖ := Complex.re_le_norm _
      _ = r/‖(1:ℂ)-B‖ := by rw [norm_div,Bn]
      _ ≤ 1/(c/2) := div_le_div₀ (by norm_num) r1.le (by positivity) dl
      _ = 2/c := by ring
  rw [show 3*r/(1-r)=3*(r/(1-r)) by ring] at log
  have L : r/(1-r) ≤ 2*d+2/c := by linarith only [lo,split,card,log,hz,Bu]
  have lower : A ≤ 1/s := by
    have t := one_div_le_one_div_of_le sp sA
    have E : 1/(1/A)=A := by simp [one_div]
    simpa only [E] using t
  have E : r/(1-r)=1/s-1 := by
    dsimp [r]; rw [show 1-(1-s)=s by ring]; field_simp
  rw [E] at L
  dsimp [A] at lower
  linarith

/-- For any fixed nonprincipal real ray, the actual reciprocal roots all
lie strictly inside |z| = q. This is qualitative, not a conductor-uniform gap. -/
theorem actual_real_ray_strict_radius {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k →* ℂ) (non : ∃ g, chi g ≠ 1)
    (real : ∀ g, chi g=1 ∨ chi g= -1)
    {d : ℕ} (a : Fin d → ℂ)
    (ha : Part53RayPolynomial.rayPolynomial M k chi=∏ i, (1-C (a i)*X))
    (i : Fin d) : ‖a i‖ < (qK K:ℝ) := by
  have hc (n : ℕ) : (Part53RayPolynomial.rayPolynomial M k chi).coeff n =
      (rayWeight M k chi).coeff n :=
    (Part53RayPolynomial.coeff_rayPolynomial hm chi non n).trans (ray_coeff M k chi n).symm
  have ta := trace_from_polynomial (rayWeight M k chi) _ hc a ha
  refine lt_of_le_of_ne (ray_spectral_radius hm chi a ta i) ?_
  intro e
  rcases real_ray_boundary_axis hm chi real a ta i e with pos|neg
  · apply Part53RayRealBoundary.actual_ray_no_signed_boundary hm chi non real a ha 1 (Or.inl rfl) i
    simpa using pos
  · apply Part53RayRealBoundary.actual_ray_no_signed_boundary hm chi non real a ha (-1) (Or.inr rfl) i
    simpa using neg


end
end SuperPolyChar2.Part53RayNonrealBoundary
#print axioms SuperPolyChar2.Part53RayNonrealBoundary.real_ray_completed_log
#print axioms SuperPolyChar2.Part53RayNonrealBoundary.actual_real_ray_strict_radius


