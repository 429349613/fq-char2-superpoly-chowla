import SuperPolyChar2.Part48dSmallConductor
import SuperPolyChar2.Part36b2bLiouvilleOffDiag

/-! # Single progression and the affine Liouville square tail -/

namespace SuperPolyChar2.Part48d3
open Finset Filter Polynomial Char2Chowla.Part27a1 Part46j2 Part36b2b
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

/-- The original progression sum saves eight thousandths of the degree
relative to its own size whenever the modulus has degree at most n/200. -/
theorem single_class :
    ∀ᶠ n : ℕ in atTop, ∀ (M r : K[X]), M.Monic → 200*M.natDegree≤n →
      ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
      |(classSum f n M r 0:ℝ)| ≤ (qK K:ℝ)^((n:ℝ)-M.natDegree-(n:ℝ)/125) := by
  filter_upwards [Part48d.class_cancellation (K:=K) (δ:=13/1000) (by norm_num)
    (by norm_num)] with n hc
  intro M r hm dm f hf
  apply (hc M r hm f hf).trans
  rw [←Real.rpow_natCast (qK K:ℝ) n,←Real.rpow_add qK_cast_pos]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [qK_cast_ge_two (K:=K)])
  have h : 200*(M.natDegree:ℝ)≤n := by exact_mod_cast dm
  linarith

/-- In the class M*a+r, the normalized L¹ cost of discarding square
divisors of degree greater than floor(n/200) is at most four times
q^(-floor(n/200)). The counting theorem includes the range where the
square modulus exceeds the number of free coefficients. -/
theorem progression_square_tail {n : ℕ} {M r : K[X]} (hn : 10≤n)
    (hm : M.Monic) (dm : 200*M.natDegree≤n) (hr : r.natDegree≤M.natDegree)
    (hc : IsCoprime M r) :
    (∑ a : MonicDegK K (n-M.natDegree),
      |(lambdaK (M*a.1+r):ℝ)-(lambdaHeadK K (n/200) (M*a.1+r):ℝ)|) /
      (qK K:ℝ)^(n-M.natDegree) ≤ 4*((qK K:ℝ)^(n/200))⁻¹ := by
  classical
  let A := n-M.natDegree
  let H := n/200
  let q := (qK K:ℝ)
  have qp : 0<q := qK_cast_pos
  have q1 : 1≤q := by dsimp [q];linarith [qK_cast_ge_two (K:=K)]
  have ab : A+M.natDegree=n := by dsimp [A];omega
  have inc := density_lambdaTailK_ap_le (K:=K) (A:=A) (B:=M.natDegree) (k₀:=H)
    (by dsimp [A];omega) (by dsimp [A];omega) hm le_rfl hc (by omega)
  let bad := univ.filter (fun a : MonicDegK K A => lambdaTailK K H (M*a.1+r)≠0)
  have mass : (∑ a : MonicDegK K A, |(lambdaTailK K H (M*a.1+r):ℝ)|) ≤ (bad.card:ℝ) := by
    calc
      _ ≤ ∑ a : MonicDegK K A, if lambdaTailK K H (M*a.1+r)≠0 then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro a _
        split_ifs with neq
        · exact_mod_cast (abs_lambdaHeadK_and_tail_le_one H (M*a.1+r)).2
        · simp [not_ne_iff.mp neq]
      _ = _ := by simp only [bad,sum_boole]
  have exponent : (A+M.natDegree+1)/2+H ≤ A := by dsimp [A,H];omega
  have large : q^((A+M.natDegree+1)/2) / q^A ≤ (q^H)⁻¹ := by
    rw [div_le_iff₀ (pow_pos qp A),inv_mul_eq_div,le_div_iff₀ (pow_pos qp H),←pow_add]
    exact pow_le_pow_right₀ q1 exponent
  change (∑ a : MonicDegK K A, |(lambdaK (M*a.1+r):ℝ)-(lambdaHeadK K H (M*a.1+r):ℝ)|) /
    q^A ≤ _
  simp_rw [←Int.cast_sub]
  apply (div_le_div_of_nonneg_right mass (pow_nonneg qp.le A)).trans
  change (bad.card:ℝ)/q^A ≤ 2*(q^H)⁻¹+2*q^(((A+M.natDegree+1)/2:ℕ):ℝ)/q^A at inc
  rw [Real.rpow_natCast] at inc
  linarith only [inc,mul_le_mul_of_nonneg_left large (by norm_num : (0:ℝ)≤2),
    show 2*q^((A+M.natDegree+1)/2)/q^A = 2*(q^((A+M.natDegree+1)/2)/q^A) by ring]

end SuperPolyChar2.Part48d3
