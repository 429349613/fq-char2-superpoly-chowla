import SuperPolyChar2.Part56StepanovRows
import SuperPolyChar2.Part56StepanovASJet

/-! # Exact specialization of cleared ordinate-jet numerators -/
namespace SuperPolyChar2.Part56StepanovJetNumerators

open Polynomial Finset Part56StepanovRows
open Char2Chowla.Part56StepanovASJet
open scoped Classical
variable {K : Type*} [Field K]

/-- Once the rational phase's Taylor coefficients have their explicit
cleared values, the recursive polynomial numerator agrees with the
actual positive AS lift coefficient, on either branch. -/
theorem clearedG_matches_jet (a b c u y : K) (f : PowerSeries K)
    (hF : ∀ j : ℕ, 0<j →
      (denominator K).eval u ^ (2*j) * PowerSeries.coeff j f =
        (clearedF a b c j).eval u) :
    ∀ j : ℕ, 0<j →
      (denominator K).eval u ^ (2*j) * jetCoeff f y j =
        (clearedG a b c j).eval u := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have j0 : j≠0 := by omega
    rw [jetCoeff,clearedG,ite_eq_right j0,ite_eq_right j0]
    by_cases hE : j % 2=0
    · rw [ite_eq_left hE,ite_eq_left hE,mul_add,hF j hj,eval_add,eval_pow]
      have H := ih (j/2) (by omega) (by omega)
      have e : 2*j = (2*(j/2))*2 := by omega
      rw [e,pow_mul,←mul_pow,H]
    · rw [ite_eq_right hE,ite_eq_right hE,hF j hj]

/-- The local explicit Hasse-binomial coefficient is the actual
coefficient of the shifted x-power in the series ring. -/
theorem lowH_matches_series (u : K) (i m : ℕ) :
    (lowH K i m).eval u = PowerSeries.coeff m ((PowerSeries.C u+PowerSeries.X)^i) := by
  rw [lowH,eval_mul,eval_C,eval_pow,eval_X]
  rw [add_comm]
  have H : ((PowerSeries.X+PowerSeries.C u)^i : PowerSeries K) =
      (((X+C u)^i : K[X]) : PowerSeries K) := by simp
  rw [H,Polynomial.coeff_coe,coeff_X_add_C_pow,mul_comm]


theorem clearedTail_evaluation (a b c u : K) (m i j : ℕ) (g : ℕ → K)
    (H : ∀ v : ℕ, 0<v →
      (clearedG a b c v).eval u=((denominator K).eval u)^(2*v)*g v) :
    (clearedTail a b c m i j).eval u =
      ((denominator K).eval u)^(2*m+1)*u^j*
        (∑ v∈range m,(lowH K i (m-(v+1))).eval u * g (v+1)) := by
  rw [clearedTail,eval_finsetSum,mul_sum]
  refine sum_congr rfl (fun v hv => ?_)
  simp only [eval_mul,eval_X,eval_pow]
  rw [H (v+1) (by omega)]
  have hm : v<m := mem_range.mp hv
  have E : 2*(v+1)+(2*m+1-2*(v+1))=2*m+1 := by omega
  let w := (denominator K).eval u
  have P : w^(2*(v+1))*w^(2*m+1-2*(v+1))=w^(2*m+1) := by rw [←pow_add,E]
  calc _ = (w^(2*(v+1))*w^(2*m+1-2*(v+1)))*u^j*((lowH K i (m-(v+1))).eval u*g (v+1)) := by
           dsimp [w]
           ring
       _ = _ := by rw [P]

/-- Cleared specialized coefficient for all four y-exponent choices.
The inputs record only the actual AS root relation and the coefficient
normalizations, not an assumed row-equality or cancellation. -/
theorem clearedRow_eval (a b c e u z f0 : K) (m i j : ℕ) (k l : Fin 2)
    (g : ℕ → K)
    (h0 : (clearedPhase a b c e).eval u=(denominator K).eval u*f0)
    (hz : z^2=z+f0)
    (H : ∀ v : ℕ, 0<v →
      (clearedG a b c v).eval u=((denominator K).eval u)^(2*v)*g v) :
    (clearedRow a b c e m i j k l 0).eval u + z*(clearedRow a b c e m i j k l 1).eval u =
      ((denominator K).eval u)^(2*m+1)*u^j * z^l.val *
        ((lowH K i m).eval u*z^k.val+
          if k=1 then ∑ v∈range m,(lowH K i (m-(v+1))).eval u*g (v+1) else 0) := by
  obtain ⟨⟨h000,h001⟩,⟨h010,h011⟩,⟨h100,h101⟩,⟨h110,h111⟩⟩ :=
    row_cases a b c e m i j
  let d := (denominator K).eval u
  let L := (lowH K i m).eval u
  let S := ∑ v∈range m,(lowH K i (m-(v+1))).eval u*g (v+1)
  have t : (clearedTail a b c m i j).eval u=d^(2*m+1)*u^j*S :=
    clearedTail_evaluation a b c u m i j g H
  fin_cases k <;> fin_cases l
  · change (clearedRow a b c e m i j 0 0 0).eval u +
      z*(clearedRow a b c e m i j 0 0 1).eval u =
      d^(2*m+1)*u^j*z^0*(L*z^0+(if (0:Fin 2)=1 then S else 0))
    rw [h000,h001]
    simp only [eval_mul,eval_pow,eval_X,eval_zero,mul_zero,add_zero,pow_zero,mul_one,show (0:Fin 2)≠1 by decide,
      ite_false]
    change L*u^j*d^(2*m+1)=d^(2*m+1)*u^j*L
    ring
  · change (clearedRow a b c e m i j 0 1 0).eval u +
      z*(clearedRow a b c e m i j 0 1 1).eval u =
      d^(2*m+1)*u^j*z^1*(L*z^0+(if (0:Fin 2)=1 then S else 0))
    rw [h010,h011]
    simp only [eval_mul,eval_pow,eval_X,eval_zero,zero_add,add_zero,pow_zero,pow_one,mul_one,show (0:Fin 2)≠1 by decide,
      ite_false]
    change z*(L*u^j*d^(2*m+1))=d^(2*m+1)*u^j*z*L
    ring
  · change (clearedRow a b c e m i j 1 0 0).eval u +
      z*(clearedRow a b c e m i j 1 0 1).eval u =
      d^(2*m+1)*u^j*z^0*(L*z^1+(if (1:Fin 2)=1 then S else 0))
    rw [h100,h101,t]
    simp only [ite_true,eval_mul,eval_pow,eval_X,pow_zero,pow_one,mul_one]
    change d^(2*m+1)*u^j*S+z*(L*u^j*d^(2*m+1)) = _
    ring
  · change (clearedRow a b c e m i j 1 1 0).eval u +
      z*(clearedRow a b c e m i j 1 1 1).eval u =
      d^(2*m+1)*u^j*z^1*(L*z^1+(if (1:Fin 2)=1 then S else 0))
    rw [h110,h111,eval_add,t]
    simp only [ite_true,eval_mul,eval_pow,eval_X,pow_one,h0]
    change L*u^j*d^(2*m)*(d*f0)+z*(L*u^j*d^(2*m+1)+d^(2*m+1)*u^j*S) = _
    rw [show d^(2*m+1)=d^(2*m)*d by rw [pow_succ]]
    linear_combination -(d^(2*m)*d*u^j*L)*hz


theorem low_monomial_coeff (u z : K) (f : PowerSeries K) (m i : ℕ) (k : Fin 2) :
    PowerSeries.coeff m ((PowerSeries.C u+PowerSeries.X)^i * (lift f z)^k.val) =
      (lowH K i m).eval u*z^k.val+
        if k=1 then ∑ v∈range m, (lowH K i (m-(v+1))).eval u*jetCoeff f z (v+1)
        else 0 := by
  fin_cases k
  · change PowerSeries.coeff m ((PowerSeries.C u+PowerSeries.X)^i*(lift f z)^0) =
      (lowH K i m).eval u*z^0+
        if (0:Fin 2)=1 then _ else 0
    simp [←lowH_matches_series]
  · change PowerSeries.coeff m ((PowerSeries.C u+PowerSeries.X)^i*(lift f z)^1) =
      (lowH K i m).eval u*z^1+
        if (1:Fin 2)=1 then _ else 0
    rw [pow_one,mul_comm,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ']
    have H (n : ℕ) : PowerSeries.coeff n ((PowerSeries.X+PowerSeries.C u)^i) =
        (lowH K i n).eval u := by rw [add_comm,←lowH_matches_series]
    simp only [coeff_lift,jetCoeff_zero,Nat.sub_zero,pow_one,ite_true,mul_comm,add_comm,H]

section CharTwo
variable [CharP K 2]

/-- Actual specialized row identity for a true AS branch, provided
the incoming phase series is the explicitly cleared rational phase. -/
theorem clearedRow_matches_monomial (a b c e u z : K) (f : PowerSeries K) (m i j : ℕ)
    (k l : Fin 2)
    (h0 : (clearedPhase a b c e).eval u=(denominator K).eval u*PowerSeries.coeff 0 f)
    (hz : z^2+z=PowerSeries.coeff 0 f)
    (hj : ∀ v : ℕ, 0<v →
      (denominator K).eval u ^ (2*v) * PowerSeries.coeff v f =
        (clearedF a b c v).eval u) :
    (clearedRow a b c e m i j k l 0).eval u+z*(clearedRow a b c e m i j k l 1).eval u =
      ((denominator K).eval u)^(2*m+1)*u^j*z^l.val *
        PowerSeries.coeff m ((PowerSeries.C u+PowerSeries.X)^i*(lift f z)^k.val) := by
  have H : z^2=z+PowerSeries.coeff 0 f := by
    linear_combination hz-(CharP.cast_eq_zero K 2)*z
  rw [low_monomial_coeff]
  exact clearedRow_eval a b c e u z _ m i j k l (jetCoeff f z) h0 H
    (fun v hv => (clearedG_matches_jet a b c u z f hj v hv).symm)

end CharTwo

end SuperPolyChar2.Part56StepanovJetNumerators
#print axioms SuperPolyChar2.Part56StepanovJetNumerators.clearedG_matches_jet
#print axioms SuperPolyChar2.Part56StepanovJetNumerators.lowH_matches_series


#print axioms SuperPolyChar2.Part56StepanovJetNumerators.clearedRow_eval

#print axioms SuperPolyChar2.Part56StepanovJetNumerators.clearedRow_matches_monomial
