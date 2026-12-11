import SuperPolyChar2.Part53PrimeWindow

/-! # A uniform normalized error for all nonexceptional rough-layer prime factors -/
namespace SuperPolyChar2.Part53PrimeWindowDecay
open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part53RaySeries Part53RayPolynomial Part53RayEuler Part53RayPrime
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- No exceptional reciprocal root at this character means a uniform
exponential error at each prime layer j>=m in the window. -/
theorem nonexceptional_rough_prime_cap {M : K[X]} (hm : M.Monic) {k D m j n : ℕ}
    (D1 : 1≤D) (mJ : m≤j) (jN : j≤n) (jp : 0<j)
    (chi : Ray M k→*ℂ) {d : ℕ} (a : Fin d→ℂ) (dD : d≤D)
    (ta : ∀ t : ℕ, 1≤t → (rayWeight M k chi).trace t=-(∑ i,(a i)^t))
    (none : ∀ i, ‖a i‖≤(qK K:ℝ)*(1-1/(100000*(D:ℝ)))) :
    ‖∑ P∈monicIrredFinsetK K j,valueOnMonics (rayWeight M k chi) P‖ ≤
      ((qK K:ℝ)^j/(j:ℝ)) *
        ((D:ℝ)*Real.exp (-(m:ℝ)/(100000*(D:ℝ))) +
          (n:ℝ)*(Real.sqrt (qK K:ℝ)/(qK K:ℝ))^m) := by
  let q : ℝ := qK K
  let eps : ℝ := 1/(100000*(D:ℝ))
  let z : ℝ := Real.sqrt q/q
  have qp : 0<q := qK_cast_pos
  have q2 : 2≤q := by dsimp [q]; exact_mod_cast two_le_qK (K:=K)
  have Dp : 0<(D:ℝ) := by exact_mod_cast (zero_lt_one.trans_le D1)
  have den : 0<100000*(D:ℝ) := by positivity
  have e0 : 0≤eps := by dsimp [eps]; positivity
  have e1 : eps≤1 := by
    dsimp [eps]
    apply (div_le_iff₀ den).mpr
    have Dreal : (1:ℝ)≤D := by exact_mod_cast D1
    linarith
  have z0 : 0≤z := div_nonneg (Real.sqrt_nonneg _) qp.le
  have z1 : z≤1 := by
    apply (div_le_iff₀ qp).mpr
    rw [one_mul]
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact qp.le
    · nlinarith only [q2]
  let R := q*(1-eps)
  have B := ray_prime_exceptional_error hm chi a ∅ ta
    (fun i _=>none i) jp
  simp only [sum_empty,add_zero,sdiff_empty,card_univ,Fintype.card_fin,norm_mul,Complex.norm_natCast] at B
  let A := ‖∑ P∈monicIrredFinsetK K j,valueOnMonics (rayWeight M k chi) P‖
  change (j:ℝ)*A ≤ (d:ℝ)*R^j+(j:ℝ)*(Real.sqrt q)^j at B
  have E : (1-eps)^j ≤ Real.exp (-(m:ℝ)/(100000*(D:ℝ))) := by
    calc
      _ ≤ (Real.exp (-eps))^j :=
        pow_le_pow_left₀ (sub_nonneg.mpr e1) (by
          simpa only [add_comm,←sub_eq_add_neg] using Real.add_one_le_exp (-eps)) j
      _ = Real.exp (-(j:ℝ)*eps) := by rw [←Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have C : (m:ℝ)≤j := by exact_mod_cast mJ
        dsimp [eps]
        simp only [div_eq_mul_inv,one_mul]
        exact mul_le_mul_of_nonneg_right (neg_le_neg C) (inv_nonneg.mpr den.le))
  have Z : z^j ≤ z^m := pow_le_pow_of_le_one z0 z1 mJ
  have mono1 : (d:ℝ)*(1-eps)^j ≤ (D:ℝ)*Real.exp (-(m:ℝ)/(100000*(D:ℝ))) :=
    mul_le_mul (by exact_mod_cast dD) E (pow_nonneg (sub_nonneg.mpr e1) _) Dp.le
  have mono2 : (j:ℝ)*z^j ≤ (n:ℝ)*z^m :=
    mul_le_mul (by exact_mod_cast jN) Z (pow_nonneg z0 _) (Nat.cast_nonneg _)
  change A ≤ _
  have Bj : A ≤ ((d:ℝ)*R^j+(j:ℝ)*(Real.sqrt q)^j)/(j:ℝ) :=
    (le_div_iff₀ (by exact_mod_cast jp : (0:ℝ)<j)).mpr (by simpa only [mul_comm A] using B)
  calc
    _ ≤ ((d:ℝ)*R^j+(j:ℝ)*(Real.sqrt q)^j)/(j:ℝ) := Bj
    _ = (q^j/(j:ℝ))*((d:ℝ)*(1-eps)^j+(j:ℝ)*z^j) := by
      have H : Real.sqrt q=q*z := by dsimp [z]; field_simp [qp.ne']
      rw [show R=q*(1-eps) from rfl,H,mul_pow,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add mono1 mono2) (by positivity)

end
end SuperPolyChar2.Part53PrimeWindowDecay
#print axioms SuperPolyChar2.Part53PrimeWindowDecay.nonexceptional_rough_prime_cap

