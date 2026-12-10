import SuperPolyChar2.Part41kExponentialAbsorption
import SuperPolyChar2.Part40fChangeVariable
import SuperPolyChar2.Part39tFixedShiftTypeII

/-! # Normalization and rate conversion for complex bilinear correlations -/

namespace SuperPolyChar2.Part42q

open Polynomial Filter
open Char2Chowla.Part27a1 SuperPolyChar2.Part39s SuperPolyChar2.Part40d SuperPolyChar2.Part40f
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n

/-- The previously defined binary bilinear form is precisely the complete
monic-space average. This equality applies to moving shifts as well. -/
theorem binary_bilinear_eq (h : (ZMod 2)[X]) (A B : ℕ) (α β : (ZMod 2)[X] → ℂ) :
    Part39t.complexBilinearMu h A B α β = weightedShift muK h A B α β := by
  unfold Part39t.complexBilinearMu weightedShift
  rw [complex_bilinear_eq_sum]
  have hs (x : MonicDegK (ZMod 2) A) (y : MonicDegK (ZMod 2) B) :
      muK (y.1*x.1+h)=muK (x.1*y.1+h) := by rw [mul_comm y.1 x.1]
  simp only [card_monicDegK, Nat.cast_pow, qK, ZMod.card, Nat.cast_ofNat, Complex.ofReal_intCast,hs]

/-- Give an integer schedule for every prescribed real interior bandwidth. -/
theorem schedule_divisor {ε : ℝ} (hε : 0<ε) :
    ∃ S : ℕ, 40000≤S ∧ ∀ n B : ℕ, (B:ℝ) ≤ (1/4-ε)*n → 2000*n ≤ S*(n-4*B) := by
  let S := max 40000 ⌈500/ε⌉₊
  refine ⟨S,Nat.le_max_left ..,?_⟩
  intro n B hb
  have hs : 500/ε ≤ (S:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_max_right 40000 ⌈500/ε⌉₊)
  have hse := (div_le_iff₀ hε).mp hs
  have hg : 4*(B:ℝ) ≤ n := by nlinarith only [hb,mul_nonneg hε.le (Nat.cast_nonneg n : 0≤(n:ℝ))]
  have hgn : 4*B ≤ n := by exact_mod_cast hg
  have hh : ((n-4*B:ℕ):ℝ) = (n:ℝ)-4*B := by rw [Nat.cast_sub hgn];push_cast;rfl
  have hgap : 4*ε*n ≤ (n:ℝ)-4*B := by linarith only [hb]
  exact_mod_cast (show (2000:ℝ)*n ≤ (S:ℝ)*((n-4*B:ℕ):ℝ) by
    rw [hh]; nlinarith only [mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg (α:=ℝ) S),
      mul_le_mul_of_nonneg_right hse (Nat.cast_nonneg (α:=ℝ) n)])

/-- Taking the Cauchy--Schwarz square root keeps the exact short diagonal.
The caller can give any integrated error, including an average over exceptional pairs. -/
theorem sqrt_gram_bound {q x E : ℝ} (hq : 0<q) (_hx : 0≤x) (hE : 0≤E) (B : ℕ)
    (h : x^2 ≤ 1/q^B+E) : x ≤ q^(-(B:ℝ)/2)+Real.sqrt E := by
  rw [←Part41k.inv_sqrt_nat_pow q hq B]
  have hD : (1/Real.sqrt (q^B))^2 = 1/q^B := by
    rw [div_pow,Real.sq_sqrt (pow_nonneg hq.le _),one_pow]
  nlinarith only [h,hD,Real.sq_sqrt hE,Real.sqrt_nonneg E,
    mul_nonneg (by positivity : 0≤1/Real.sqrt (q^B)) (Real.sqrt_nonneg E),
    show 0≤1/Real.sqrt (q^B) by positivity]

/-- A polynomial loss in the averaged squared off-diagonal costs no fixed
interior exponent below half its rate. The bound is uniform in the short degree. -/
theorem absorb_gram_eventually {q C u c : ℝ} (hq : 1<q) (hC : 0<C) (hc : 2*c<u) (P : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, ∀ x : ℝ, 0≤x →
      x^2 ≤ 1/q^B+C*(n:ℝ)^P*q^(-u*n) → x ≤ q^(-(B:ℝ)/2)+q^(-c*n) := by
  have hqp := zero_lt_one.trans hq
  filter_upwards [Part41k.absorb_q_polynomial hq hc hC P] with n hpoly B x hx h
  have hb := sqrt_gram_bound hqp hx (Real.rpow_nonneg hqp.le _) B (h.trans (add_le_add_right hpoly _))
  have hs : Real.sqrt (q^(-(2*c)*(n:ℝ))) = q^(-c*n) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hqp.le];congr 1;ring
  rwa [hs] at hb

/-- A short-degree range where the exact square-root diagonal already
dominates the long-variable error, uniformly in the full moving height. -/
theorem short_diagonal_of_typeII (f : K[X] → ℤ) (hf : FullShiftTypeII f) :
    ∃ κ C : ℝ, 0<κ ∧ 0<C ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, (B:ℝ) ≤ κ*Real.sqrt A →
      ∀ h : K[X], h≠0 → h.natDegree≤A+B+1 → ∀ α β : K[X] → ℂ,
      (∀ x, ‖α x‖≤1) → (∀ x, ‖β x‖≤1) →
      ‖weightedShift f h A B α β‖ ≤ C*(qK K:ℝ)^(-(B:ℝ)/2) := by
  obtain ⟨C,hC,c,hc,H⟩ := hf
  let q : ℝ := qK K
  have hq : 1<q := by dsimp only [q]; exact_mod_cast two_le_qK (K:=K)
  have hqp := zero_lt_one.trans hq
  have hlog := Real.log_pos hq
  let κ := c/Real.log q
  have hκ : 0<κ := div_pos hc hlog
  let D := 80000*(Part37h.effectiveRows K 2+1)
  have hD : 0 < D := by dsimp [D]; positivity
  have hDr : 0<(D:ℝ) := by exact_mod_cast hD
  refine ⟨κ,2*C,hκ,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop ⌈(κ*(D:ℝ))^2⌉₊] with A hA hbound B hB h hn hd α β hα hβ
  have ht : κ*(D:ℝ) ≤ Real.sqrt A := Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast hbound))
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) A)
  have hi := mul_le_mul_of_nonneg_right hB hDr.le
  have hsq := mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg A)
  have hfit : B ≤ A/D := (Nat.le_div_iff_mul_le hD).mpr (by
    exact_mod_cast (show (B:ℝ)*(D:ℝ) ≤ A by nlinarith only [hs,hi,hsq]))
  have hb := hA B hfit h hn hd α β hα hβ
  have hexp : Real.exp (-c*Real.sqrt A) ≤ q^(-(B:ℝ)/2) := by
    rw [Real.rpow_def_of_pos hqp]
    apply Real.exp_le_exp.mpr
    have he := mul_le_mul_of_nonneg_left hB hlog.le
    have hκc : Real.log q*κ=c := by dsimp only [κ]; field_simp
    rw [←mul_assoc,hκc] at he
    nlinarith only [he,mul_nonneg hc.le (Real.sqrt_nonneg A)]
  change ‖weightedShift f h A B α β‖ ≤ C*(1/Real.sqrt (q^B)+_) at hb
  rw [Part41k.inv_sqrt_nat_pow q hqp B] at hb
  exact hb.trans (by change C*(_+_) ≤ 2*C*q^(-(B:ℝ)/2);nlinarith only [mul_le_mul_of_nonneg_left hexp hC.le])

end SuperPolyChar2.Part42q
