import SuperPolyChar2.Part64AxisOneSource
import SuperPolyChar2.Part64AxisOneWeight
import SuperPolyChar2.Part63CompactAxisCoupled

/-!
# Orientation 1: full-weight pruning and restoration

The physical normalizer is `q^(n+1)` (the target degree is `n+2`).
All shifted-divisor moments charge the actual larger layer.
A fixed field factor is absorbed only after requiring `q ≤ n`.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Part63 Part36b1b Part34
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {d a n l : ℕ} {h : K[X]}

omit [CharP K 2] in
theorem axisOne_weight_second_moment (c : ℕ)
    (hh : IsMonicOfDegree h (d+a+1))
    (w : MonicDegK K d → MonicDegK K a → ℂ)
    (hw : ∀ D A, ‖w D A‖ ≤
      (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    (∑ D, ∑ A, ‖w D A‖^2) ≤
      ((↑(d+a:ℕ):ℝ)+2)^compactAxisMassExponent c * (qK K:ℝ)^(d+a+1) := by
  refine le_trans ?_ (axisOne_shifted_product_moment d a (c*2) hh)
  refine sum_le_sum fun D _ => sum_le_sum fun A _ => ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hw D A) 2


/-- Numeric budget for trimming the D squarepart across the full
original weighted box. The extra field factor costs one power of n. -/
def axisOneSquareBudget (B C : ℕ) : ℕ :=
  2^(2*(2*(compactAxisMassExponent C+1)+1+2*B)+1)

omit [CharP K 2] in
theorem axisOne_bad_square_power (B c : ℕ)
    (ha : d+a=n+1) (hh : IsMonicOfDegree h (d+a+1))
    (hn : 3≤n) (hqN : qK K≤n) (hbig : axisOneSquareBudget B c≤n)
    (w : MonicDegK K d → MonicDegK K a → ℂ)
    (hw : ∀ D A, ‖w D A‖ ≤
      (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    ‖∑ D ∈ compactAxisBadSquare K d ((Nat.clog 2 n)^2), ∑ A, w D A‖ *
      (n:ℝ)^B ≤ (qK K:ℝ)^(n+1) := by
  let E := compactAxisMassExponent c+1
  let q : ℝ := qK K
  let t := (Nat.clog 2 n)^2
  let Y := ‖∑ D ∈ compactAxisBadSquare K d t, ∑ A, w D A‖
  have hq : 0<q := by unfold q; exact_mod_cast (Fintype.card_pos (α:=K))
  have hN : (3:ℝ)≤n := by exact_mod_cast hn
  have hQN : q≤(n:ℝ) := by unfold q; exact_mod_cast hqN
  have hds : (d:ℝ)+1≤(n:ℝ)+3 := by
    have hd : d≤n+1 := by omega
    have hd' : (d:ℝ)≤(n:ℝ)+1 := by exact_mod_cast hd
    linarith
  have hw' := axisOne_weight_second_moment c hh w hw
  rw [ha,Nat.cast_add,Nat.cast_one] at hw'
  have hf : Y^2*q^t ≤ ((n:ℝ)+3)^E*(q^(n+1))^2*q := by
    refine (compact_axis_bad_square_cauchy d a t w).trans ?_
    rw [ha]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hds (by positivity)) hw'
      (by positivity) (by positivity)).trans_eq ?_
    rw [show (n:ℝ)+1+2=(n:ℝ)+3 by ring,pow_succ q (n+1)]
    unfold E
    rw [pow_succ]
    ring
  have hpol : ((n:ℝ)+3)^E * q * ((n:ℝ)^B)^2 ≤ q^t := by
    have hp : (↑n:ℝ)+3≤((n:ℝ)+1)^2 := by nlinarith
    have hpol' := compact_axis_clog_square_absorb (p:=2*E+1+2*B)
      (show 2≤qK K from Fintype.one_lt_card) hbig
    have hpolR : ((n:ℝ)+1)^(2*E+1+2*B) ≤ q^t := by
      unfold q t
      exact_mod_cast hpol'
    refine le_trans ?_ hpolR
    rw [pow_add ((n:ℝ)+1) (2*E+1),pow_succ ((n:ℝ)+1) (2*E),
      pow_mul ((n:ℝ)+1) 2 E,show 2*B=B*2 by omega,pow_mul ((n:ℝ)+1) B 2]
    have hqq : q≤(n:ℝ)+1 := by linarith
    gcongr
    linarith
  change Y*(n:ℝ)^B ≤ q^(n+1)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  apply le_of_mul_le_mul_right _ (pow_pos hq t)
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hf (by positivity)).trans ?_
  calc
    _ = (q^(n+1))^2 * (((n:ℝ)+3)^E * q * ((n:ℝ)^B)^2) := by ring
    _ ≤ _ := by
      exact (mul_le_mul_of_nonneg_left hpol (by positivity)).trans_eq (by ring)

omit [CharP K 2] in
theorem axisOne_bad_alpha (B c C : ℕ)
    (hh : IsMonicOfDegree h (d+a+1)) (hn : 2 ≤ d+a) (hqN : qK K≤d+a)
    (R : Finset (MonicDegK K d)) (α : MonicDegK K a → ℂ)
    (hα : ∀ A, ‖α A‖ ≤ compactDivisorMass A.val ^ C)
    (w : MonicDegK K d → MonicDegK K a → ℂ)
    (hw : ∀ D A, ‖w D A‖ ≤
      (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    ‖∑ D ∈ R, ∑ A ∈ univ.filter (fun A => (↑(d+a:ℕ):ℝ)^compactAxisAlphaCut (B+1) c C < ‖α A‖),
      w D A‖ * (↑(d+a:ℕ):ℝ)^B ≤ (qK K:ℝ)^(d+a) := by
  let n := d+a
  let H := 2^((c+C+1)*2)-1
  let S := univ.filter (fun A => (n:ℝ)^compactAxisAlphaCut (B+1) c C < ‖α A‖)
  let T := fun (D : MonicDegK K d) (A : MonicDegK K a) =>
    compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h)
  have hi (D A) (hA : A ∈ S) : ‖w D A‖ * (n:ℝ)^(2*H+B+1) ≤ T D A^(c+C) := by
    have hX := D.property.1.mul A.property.1
    have hY := axisOne_shift_degree
      ((show IsMonicOfDegree D.val d from ⟨D.property.2,D.property.1⟩).mul
        (show IsMonicOfDegree A.val a from ⟨A.property.2,A.property.1⟩)) hh
    have ha : compactDivisorMass A.val ≤ T D A :=
      (compactDivisorMass_mono (dvd_mul_left A.val D.val) hX.ne_zero).trans
        (le_mul_of_one_le_right (compactDivisorMass_nonneg _)
          (compactDivisorMass_one_le hY.ne_zero))
    have hb : (n:ℝ)^(2*H+B+1) ≤ T D A ^ C :=
      ((mem_filter.mp hA).2.le.trans (hα A)).trans
        (pow_le_pow_left₀ (compactDivisorMass_nonneg _) ha _)
    rw [pow_add (T D A)]
    exact mul_le_mul (hw D A) hb (by positivity) ((norm_nonneg _).trans (hw D A))
  have ht (D A) : 0 ≤ T D A^(c+C) :=
    pow_nonneg (mul_nonneg (compactDivisorMass_nonneg _) (compactDivisorMass_nonneg _)) _
  have hw' : ‖∑ D ∈ R, ∑ A ∈ S, w D A‖ * (n:ℝ)^(2*H+B+1) ≤
      ((n:ℝ)+2)^H * (qK K:ℝ)^(n+1) := by
    refine le_trans ?_ (axisOne_shifted_product_moment d a (c+C) hh)
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ R)
      (fun D _ _ => sum_nonneg fun A _ => ht D A))
    refine sum_le_sum fun D _ => ?_
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [sum_mul]
    exact (sum_le_sum (hi D)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun A _ _ => ht D A))
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hpoly : ((n:ℝ)+2)^H ≤ (n:ℝ)^(2*H) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  change ‖∑ D ∈ R, ∑ A ∈ S, w D A‖ * (n:ℝ)^B ≤ (qK K:ℝ)^n
  have hpos : (0:ℝ) < n := by linarith
  have hqN' : (qK K:ℝ)≤n := by unfold n; exact_mod_cast hqN
  have hpay : ((n:ℝ)+2)^H * (qK K:ℝ)^(n+1) ≤
      (qK K:ℝ)^n * (n:ℝ)^(2*H+1) := by
    rw [pow_succ _ n,pow_succ _ (2*H)]
    calc
      _ = (qK K:ℝ)^n * (((n:ℝ)+2)^H*(qK K:ℝ)) := by ring
      _ ≤ _ := by gcongr
  apply le_of_mul_le_mul_right _ (pow_pos hpos (2*H+1))
  rw [mul_assoc,←pow_add,show B+(2*H+1)=2*H+B+1 by omega]
  exact hw'.trans hpay


omit [CharP K 2] in
theorem axisOne_coupled_bounds {d b : ℕ}
    (C l : ℕ) (α β : K[X] → ℂ) (T : K[X] → K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) {h : K[X]} (hh : IsMonicOfDegree h (d+b+1))
    (D : MonicDegK K d) (A : MonicDegK K b)
    (hα : ‖α A.val‖ ≤ compactDivisorMass A.val ^ C)
    (hβ : ‖β D.val‖ ≤ compactDivisorMass D.val ^ C)
    (hT : ∀ M F, T M F ⊆ monicDivisorsK F)
    (hγ : ∀ M F, ∀ E ∈ T M F,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) :
    let w := compactAxisCoupled h α β (compactAxisTag T γ)
    let Y := D.val*A.val+h
    let P := (compactDivisorMass (D.val*A.val)*compactDivisorMass Y)^(2*C+2)
    ‖∑ M ∈ compactAxisInnerSet D.val A.val h l, w D.val A.val M (Y /ₘ M)‖ ≤ P ∧
      ∀ M ∈ compactAxisInnerSet D.val A.val h l, ‖w D.val A.val M (Y /ₘ M)‖ ≤ P := by
  have hX := D.property.1.mul A.property.1
  have hY := (axisOne_shift_degree
    ((show IsMonicOfDegree D.val d from ⟨D.property.2,D.property.1⟩).mul
      (show IsMonicOfDegree A.val b from ⟨A.property.2,A.property.1⟩)) hh).ne_zero
  have H := compact_axis_coupled_subset_bound C α β T γ hX.ne_zero hY hα hβ hT hγ
  intro w Y P
  refine ⟨H _ (filter_subset _ _),?_⟩
  intro M hM
  have hI : M ∈ monicDivisorsK Y := (mem_filter.mp hM).1
  have hb := H {M} (singleton_subset_iff.mpr hI)
  rw [sum_singleton] at hb
  exact hb


/-- Pay the normalization and the full weight after the strict W
mean-square estimate is inserted. -/
theorem axisOne_insert_power {J : ℕ} (R : Finset (MonicDegK K d))
    (r c B : ℕ) (ρ : Fin J → ℕ) (hbase : d+(l+a)=n+1)
    (hh : IsMonicOfDegree h (d+(l+a)+1)) (hn : 3≤n) (hqN : qK K≤n)
    (C : ℝ) (hC : C≤(n:ℝ))
    (hW : ∀ D ∈ R, compactWError ρ (sqPartK D.val) (sqfCoreK D.val) h l a r /
      ((qK K:ℝ)^a*(qK K:ℝ)^l) ≤ C/(n:ℝ)^(2*compactAxisLiftExponent c+2*B+2))
    (w : K[X]→K[X]→K[X]→K[X]→ℂ)
    (hw : ∀ D ∈ R, ∀ A : MonicDegK K (l+a), ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖w D.val A.val M ((D.val*A.val+h)/ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    ‖compactAxisInsertedSum h R l a r ρ w-compactAxisSourceSum h R l a w‖*(n:ℝ)^B ≤
      (qK K:ℝ)^(n+1) := by
  let q : ℝ := qK K
  let N : ℝ := n
  let E := compactAxisLiftExponent c
  let p := 2*E+2*B+1
  let V (D : MonicDegK K d) := compactWError ρ (sqPartK D.val) (sqfCoreK D.val) h l a r
  let Y := ‖compactAxisInsertedSum h R l a r ρ w-compactAxisSourceSum h R l a w‖
  have hq : 0<q := by unfold q; exact_mod_cast (Fintype.card_pos (α:=K))
  have hN : 3≤N := by unfold N; exact_mod_cast hn
  have hN0 : 0<N := by linarith
  have hQN : q≤N := by unfold q N; exact_mod_cast hqN
  have hf := axisOne_insert_weight R l a r c ρ hh w hw
  rw [hbase,Nat.cast_add,Nat.cast_one] at hf
  have hf' : Y^2 ≤ (N^(2*E+1)*q^(n+1))*∑ D ∈ R,V D := by
    refine hf.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => by unfold compactWError; positivity))
    change (N+1+2)^E*q^(n+1+1) ≤ N^(2*E+1)*q^(n+1)
    rw [pow_succ q (n+1),pow_succ N (2*E),pow_mul N 2 E]
    have hp : N+1+2≤N^2 := by nlinarith
    calc
      _ = ((N+1+2)^E*q)*q^(n+1) := by ring
      _ ≤ _ := by gcongr
  have hVD (D : MonicDegK K d) (hd : D∈R) : V D*N^p ≤ q^a*q^l := by
    have hD : V D/(q^a*q^l) ≤ C/N^(p+1) := hW D hd
    rw [div_le_div_iff₀ (by positivity) (by positivity),pow_succ,← mul_assoc] at hD
    apply le_of_mul_le_mul_right _ hN0
    exact hD.trans ((mul_le_mul_of_nonneg_right hC (by positivity)).trans_eq (mul_comm _ _))
  have hV : (∑ D ∈ R,V D) * N^p ≤ q^(n+1) := by
    rw [sum_mul]
    refine (sum_le_sum hVD).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hc : (R.card:ℝ)≤q^d := by
      unfold q
      exact_mod_cast ((card_le_univ R).trans_eq (card_monicDegK d))
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    rw [mul_comm (q^a),←pow_add,←pow_add,hbase]
  change Y*N^B ≤ q^(n+1)
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (pow_pos hN0 (2*E+1))
  calc
    (Y*N^B)^2*N^(2*E+1) = Y^2*N^p := by
      rw [mul_pow,←pow_mul,mul_assoc,←pow_add]
      congr 2
      unfold p
      omega
    _ ≤ (N^(2*E+1)*q^(n+1))*(∑ D ∈ R,V D)*N^p :=
      mul_le_mul_of_nonneg_right hf' (by positivity)
    _ ≤ (N^(2*E+1)*q^(n+1))*q^(n+1) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hV (by positivity)
    _ = _ := by ring


end
end SuperPolyChar2.Part64
