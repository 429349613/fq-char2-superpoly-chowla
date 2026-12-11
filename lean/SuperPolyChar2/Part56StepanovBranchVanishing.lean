import SuperPolyChar2.Part56StepanovJetNumerators
import Mathlib.FieldTheory.Finite.Basic

/-! # Auxiliary low-jet vanishing at actual rational branches

The q-power factors are frozen below T^q. The two polynomial row
identities then force the true specialized auxiliary jet to vanish.
-/ 
namespace SuperPolyChar2.Part56StepanovBranchVanishing

open Finset Polynomial Part56StepanovRows Part56StepanovLinearSystem
open Part56StepanovJetNumerators Char2Chowla.Part56StepanovASJet
open scoped Classical
variable {K : Type*} [Field K] [CharP K 2]

theorem coeff_frobenius_window (f : PowerSeries K) (r m : ℕ) (hm : m<2^r) :
    PowerSeries.coeff m (f^(2^r)) =
      if m=0 then (PowerSeries.coeff 0 f)^(2^r) else 0 := by
  induction r generalizing m with
  | zero =>
    have h : m=0 := by simpa using hm
    simp [h]
  | succ r ih =>
    rw [pow_succ (2:ℕ) r, pow_mul]
    have hm' : m/2 < 2^r := by
      rw [pow_succ] at hm
      omega
    by_cases E : m % 2=0
    · have P : PowerSeries.coeff m ((f^(2^r))^2) =
          PowerSeries.coeff (m/2) (f^(2^r))^2 := by
        have H := coeff_even_sq (f^(2^r)) (m/2)
        have eq : 2*(m/2)=m := by omega
        simpa only [eq] using H
      rw [P,ih (m/2) hm']
      by_cases m0 : m=0
      · subst m
        simp [pow_mul]
      · have m2 : m/2≠0 := by omega
        simp [m0,m2]
    · have P : PowerSeries.coeff m ((f^(2^r))^2) = 0 := by
        have H := coeff_odd_sq (f^(2^r)) (m/2)
        have eq : 2*(m/2)+1=m := by omega
        simpa only [eq] using H
      rw [P,ite_eq_right (by omega)]

omit [CharP K 2] in
theorem coeff_mul_frozen {F G : PowerSeries K} (m : ℕ)
    (h : ∀ n : ℕ, 0<n → n≤m → PowerSeries.coeff n G=0) :
    PowerSeries.coeff m (F*G) = PowerSeries.coeff m F * PowerSeries.coeff 0 G := by
  rw [mul_comm F G,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ']
  have H : (∑ n∈range m, PowerSeries.coeff (n+1) G *
        PowerSeries.coeff (m-(n+1)) F) = 0 := by
    apply sum_eq_zero
    intro n hn
    have hnm := mem_range.mp hn
    rw [h (n+1) (by omega) (by omega),zero_mul]
  rw [H,zero_add,Nat.sub_zero,mul_comm]

theorem branch_coefficient_frozen [Fintype K] (u z : K) (f : PowerSeries K)
    (r m i j : ℕ) (k l : Fin 2)
    (hq : Fintype.card K=2^r) (hm : m<2^r) :
    let x := PowerSeries.C u+PowerSeries.X
    let y := lift f z
    PowerSeries.coeff m ((x^i*y^k.val)*((x^j*y^l.val)^(2^r))) =
      PowerSeries.coeff m (x^i*y^k.val) * (u^j*z^l.val) := by
  dsimp only
  let x := PowerSeries.C u+PowerSeries.X
  let y := lift f z
  change PowerSeries.coeff m ((x^i*y^k.val)*((x^j*y^l.val)^(2^r))) = _
  rw [coeff_mul_frozen m (fun n hn hnm => by
    rw [coeff_frobenius_window _ r n (lt_of_le_of_lt hnm hm),
      ite_eq_right (by omega)])]
  rw [coeff_frobenius_window _ r 0 (by omega),ite_eq_left rfl,←hq,
    FiniteField.pow_card]
  have Hx : PowerSeries.constantCoeff x=u := by simp [x]
  have Hy : PowerSeries.constantCoeff y=z := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [y]
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,map_pow,Hx,Hy]
  rfl

/-- Evaluation of the actual auxiliary expression in a formal branch. -/
noncomputable def branch_auxiliary (A B : ℕ) (w : UnknownIndex A B→K)
    (x y : PowerSeries K) (q : ℕ) : PowerSeries K :=
  ∑ t : UnknownIndex A B,
    PowerSeries.C (w t) *
      ((x^t.1.val*y^t.2.2.1.val)*((x^t.2.1.val*y^t.2.2.2.val)^q))

theorem branch_auxiliary_coeff_zero [Fintype K] (a b c e u z : K)
    (f : PowerSeries K) (A B D r : ℕ)
    (w : UnknownIndex A B→K)
    (hq : Fintype.card K=2^r)
    (hu : (denominator K).eval u≠0)
    (h0 : (clearedPhase a b c e).eval u=(denominator K).eval u*PowerSeries.coeff 0 f)
    (hz : z^2+z=PowerSeries.coeff 0 f)
    (hj : ∀ v : ℕ, 0<v →
      (denominator K).eval u ^ (2*v) * PowerSeries.coeff v f =
        (clearedF a b c v).eval u)
    (rows : ∀ (m : Fin D) (tag : Fin 2),
      (∑ t : UnknownIndex A B, C (w t) *
        clearedRow a b c e m.val t.1.val t.2.1.val t.2.2.1 t.2.2.2 tag)=0)
    (m : Fin D) (hm : m.val<2^r) :
    PowerSeries.coeff m.val
      (branch_auxiliary A B w (PowerSeries.C u+PowerSeries.X) (lift f z) (2^r))=0 := by
  let d := (denominator K).eval u
  have dn : d^(2*m.val+1)≠0 := pow_ne_zero _ hu
  apply (mul_right_inj' dn).mp
  rw [mul_zero,branch_auxiliary,map_sum,mul_sum]
  let V (tag : Fin 2) (t : UnknownIndex A B) :=
    (clearedRow a b c e m.val t.1.val t.2.1.val t.2.2.1 t.2.2.2 tag).eval u
  have E (tag : Fin 2) : (∑ t : UnknownIndex A B,w t * V tag t)=0 := by
    have H := congrArg (Polynomial.eval u) (rows m tag)
    simpa only [V,eval_finsetSum,eval_mul,eval_C,eval_zero] using H
  calc
    _ = ∑ t : UnknownIndex A B,w t*(V 0 t+z*V 1 t) := by
      refine sum_congr rfl (fun t _ => ?_)
      rw [PowerSeries.coeff_C_mul,branch_coefficient_frozen u z f r m.val t.1.val
        t.2.1.val t.2.2.1 t.2.2.2 hq hm]
      rw [show V 0 t+z*V 1 t =
        d^(2*m.val+1)*u^t.2.1.val*z^t.2.2.2.val *
          PowerSeries.coeff m.val ((PowerSeries.C u+PowerSeries.X)^t.1.val *
            (lift f z)^t.2.2.1.val) from
          clearedRow_matches_monomial a b c e u z f m.val t.1.val t.2.1.val
            t.2.2.1 t.2.2.2 h0 hz hj]
      ring
    _ = 0 := by
      simp_rw [mul_add,sum_add_distrib]
      rw [E 0,zero_add]
      simp_rw [mul_left_comm _ z,←mul_sum,E 1,mul_zero]

end SuperPolyChar2.Part56StepanovBranchVanishing
#print axioms SuperPolyChar2.Part56StepanovBranchVanishing.branch_auxiliary_coeff_zero