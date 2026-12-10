import SuperPolyChar2.Part41kExponentialAbsorption
import SuperPolyChar2.Part45qFibrePacking

/-! # A common integer schedule for the two target heights -/

namespace SuperPolyChar2.Part45w

open Filter
open scoped Topology

/-- The coefficient box for the odd-axis lower branch or the even-axis
upper branch is chosen by adjusting the axis degree by at most one. -/
def axis (upper : Bool) (A g : ℕ) : ℕ :=
  g/20 + (A+g/20+(if upper then 0 else 1)) % 2

def subcut (g : ℕ) := g/33554432

def gcdCut (g : ℕ) := subcut g/1024

/-- After removing a small common divisor, the primitive degrees remain
above the one-fifth splice and the distance to the one-third endpoint grows. -/
theorem primitive_band {A B n g e : ℕ} (hn : A+B=n) (hg : 3*B+g=n)
    (hwide : 2*n ≤ 9*B) (he : e ≤ subcut g) :
    e ≤ B ∧ A+(B-e) = n-e ∧ 3*(B-e)+(g+2*e)=n-e ∧ n-e ≤ 5*(B-e) ∧
      subcut g ≤ subcut (g+2*e) := by
  unfold subcut at *
  omega

/-- Both conventions for the total degree give the strict v0.4 quarter
bound in the lower branch; the one-step shift in n is absorbed explicitly. -/
theorem lower_splice {A B n : ℕ} (hn : A+B=n ∨ A+B+1=n) (hsmall : 9*B ≤ 2*n)
    (hlarge : 17 ≤ n) : 72*B ≤ 17*n ∧ 5*B ≤ 2*A := by
  rcases hn with hn|hn <;> omega

structure Margins (upper : Bool) (A B g r d m t J L v : ℕ) : Prop where
  parity : if upper then A+r=2*d else A+r=2*d+1
  split : d+m=A
  axis_bounds : r=g/20 ∨ r=g/20+1
  label_box : 0 < t ∧ t ≤ d ∧ d ≤ 2*t ∧ r ≤ d
  prime_height : d+B < 3*t
  slope_width : 0 < J ∧ J < r ∧ 2*r < t ∧ B+J ≤ t
  label_saving : 2*t+r+3*J+g/10 ≤ d+B
  diagonal_saving : 16*J ≤ r
  squarefull : 4*J ≤ g/100 ∧ 2*J ≤ d-B
  slice_range : 4 ≤ A ∧ 2*B+2 ≤ A ∧ L+(A+B+1)/2 ≤ A
  slice_cost : 2*L+v ≤ J ∧ 4*v ≤ J ∧ 2*L < t ∧ L ≤ J
  absorption : 1536*L+10 ≤ J ∧ 3072*L+20 ≤ J
  freeze : ∀ R, R ≤ 2+2*J+4*(g/100) →
    2*R+J ≤ m ∧ t+J ≤ m-R ∧ m ≤ 2*t ∧ d+B+J ≤ m-R+t

/-- The same natural parameters furnish the label saving, prime height,
squarefull margin and loss from two square-divisor slices. The large explicit
threshold accommodates the additive constants in the sliced estimate. -/
theorem global_margins (upper : Bool) {A B g : ℕ} (hg : A+B=3*B+g)
    (hwide : A+B ≤ 5*B) (hgmin : 33554432 ≤ g) :
    let r := axis upper A g
    let d := (A+r)/2
    let m := A-d
    let t := B+3*g/20
    let J := g/400
    let L := subcut g
    let v := 8192*L+4096
    Margins upper A B g r d m t J L v := by
  dsimp only [axis,subcut]
  cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    Nat.add_zero] <;> constructor <;> intros <;> (try dsimp) <;> omega

/-- The label and slope matrices use all cores of one degree. On a
sqrt-distance window the marker overshoot dominates the factor t. -/
theorem marker_size {q B n g t k : ℕ} (hq : 2 ≤ q) (hn : n.sqrt ≤ g)
    (ht : t=B+3*g/20) (hk : k ≤ B) (htn : t ≤ n) (hg : 10000 ≤ g) :
    t*q^k ≤ q^t := by
  let j := 3*g/20
  have hj : 100 ≤ j := by dsimp [j]; omega
  have gbound : g+1 ≤ 8*j := by dsimp [j]; omega
  have nbound : n ≤ (g+1)^2 := (Nat.lt_succ_sqrt' n).le.trans
    (Nat.pow_le_pow_left (by omega) 2)
  have cubic : ∀ l : ℕ, 16 ≤ l → l^3 ≤ 2^l := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => decide
    | succ l hl ih =>
      rw [pow_succ]
      calc (l+1)^3 ≤ l^3*2 := by nlinarith [sq_nonneg ((l:ℤ)-4), Nat.mul_le_mul_right (l*l) hl]
           _ ≤ _ := Nat.mul_le_mul_right 2 ih
  have nle : n ≤ 2^j := calc
    n ≤ (g+1)^2 := nbound
    _ ≤ (8*j)^2 := Nat.pow_le_pow_left gbound 2
    _ ≤ j^3 := by nlinarith [Nat.mul_le_mul_right (j*j) hj]
    _ ≤ _ := cubic j (by omega)
  calc t*q^k ≤ q^j*q^B := Nat.mul_le_mul ((htn.trans nle).trans (Nat.pow_le_pow_left hq j))
          (Nat.pow_le_pow_right (by omega) hk)
       _ = q^t := by rw [←pow_add]; congr 1; dsimp [j]; omega

/-- The gcd residue-class loss is charged after square-root losses and is
smaller than the square-divisor cutoff. -/
theorem gcd_class_margin (g : ℕ) :
    1024*gcdCut g ≤ subcut g ∧ g < 34359738368*(gcdCut g+1) := by
  unfold gcdCut subcut
  omega

/-- The cardinality ratio in the label error has a saving even after a
common divisor of degree e and a square-part root of degree j are removed.
The number of samples is q^(B-2j-e) and the label count is at most q^r. -/
theorem label_power_saving {Q : ℝ} (hQ : 1 ≤ Q) {r d B t j e J g : ℕ}
    (hmargin : 2*t+r+3*J+g/10 ≤ d+B)
    (hj : j ≤ J) (he : e ≤ J) :
    Q^(2*t)*Q^r / (Q^d * Q^(B-2*j-e)) ≤ (Q^(g/10))⁻¹ := by
  have pos : 0 < Q := by linarith
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  simp only [←pow_add]
  exact pow_le_pow_right₀ hQ (by omega)

open Char2Chowla.Part27a1 in
/-- Cost of choosing a single prime axis, in the normalization needed for
the diagonal in the axis mean square. -/
theorem inverse_axis_count {K : Type*} [Field K] [Fintype K] [CharP K 2] {r : ℕ} (hr : 0<r) :
    ((Iq K r : ℝ))⁻¹ ≤ 2*r / (qK K:ℝ)^r := by
  have hq : (0:ℝ)<qK K := qK_cast_pos
  have hl : (qK K:ℝ)^r ≤ 2*((r:ℝ)*Iq K r) := by exact_mod_cast Iq_lower_bound (K:=K) hr
  have hpos : (0:ℝ)<Iq K r := by
    by_contra! h
    nlinarith [pow_pos hq r,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) h]
  rw [le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ hpos]
  linarith

/-- A single polynomial absorption statement, uniform in the bandwidth.
The only comparison between n and the gap used here is floor(sqrt n) ≤ g. -/
theorem polynomial_paid_by_gap {Q C : ℝ} (hQ : 1<Q) (hC : 0<C) (p D : ℕ) (hD : 0<D) :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℕ, n.sqrt ≤ g → C*(n:ℝ)^p ≤ Q^(g/D) := by
  let c := C * (2*(D:ℝ))^(2*p)
  have hc : 0<c := by dsimp [c]; positivity
  have H := Part41k.absorb_q_polynomial (q:=Q) (a:=0) (δ:= -1) hQ (by norm_num) hc (2*p)
  simp only [neg_zero, zero_mul, Real.rpow_zero, mul_one, neg_neg, one_mul, Real.rpow_natCast] at H
  obtain ⟨k,hk⟩ := eventually_atTop.mp H
  filter_upwards [eventually_ge_atTop ((D*(k+1))^2)] with n hn
  intro g hgap
  have hlarge : D*(k+1) ≤ n.sqrt := Nat.le_sqrt'.mpr hn
  let u := g/D
  have hu : k+1 ≤ u := (Nat.le_div_iff_mul_le hD).mpr (by
    rw [Nat.mul_comm]; exact hlarge.trans hgap)
  have hmod := Nat.mod_lt g hD
  have hg := Nat.div_add_mod g D
  have gbound : g+1 ≤ 2*D*u := by
    have : D ≤ D*u := Nat.le_mul_of_pos_right D (by omega)
    dsimp only [u] at *
    nlinarith
  have nbound : n ≤ (2*D*u)^2 :=
    (Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left (by omega) 2)
  have nr : (n:ℝ) ≤ (2*(D:ℝ)*u)^2 := by exact_mod_cast nbound
  calc C*(n:ℝ)^p ≤ C*((2*(D:ℝ)*u)^2)^p :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) nr p) hC.le
       _ = c*(u:ℝ)^(2*p) := by dsimp [c]; rw [←pow_mul, mul_pow]; ring
       _ ≤ _ := hk u (by omega)

/-- Converts any finite error of polynomial times inverse gap power into a
smaller inverse gap power, uniformly down to square-root distance. -/
theorem uniform_gap_error {Q C : ℝ} (hQ : 1<Q) (hC : 0<C) (p D : ℕ) (hD : 0<D) :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℕ, n.sqrt ≤ g →
      C*(n:ℝ)^p / Q^(g/D) ≤ (Q^(g/(2*D)))⁻¹ := by
  filter_upwards [polynomial_paid_by_gap hQ hC p (2*D) (by omega)] with n hn
  intro g hg
  have h := hn g hg
  have pos : 0<Q := by linarith
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [←pow_add]
  apply pow_le_pow_right₀ hQ.le
  rw [Nat.mul_comm 2 D, ← Nat.div_div_eq_div_mul]
  omega

/-- For fixed relative gap ρ, a floor costs only one factor Q.
Apply with ρ=3ε in the usual total-degree normalization. -/
theorem fixed_gap_rate {Q ρ : ℝ} (hQ : 1 < Q) {n g D : ℕ} (hD : 0 < D)
    (hg : ρ*(n:ℝ) ≤ g) :
    (Q^(g/D))⁻¹ ≤ Q * Q^(-(ρ/(D:ℝ))*(n:ℝ)) := by
  have pos : 0<Q := by linarith
  have hmod := Nat.mod_lt g hD
  have hg' := Nat.div_add_mod g D
  have cut : g ≤ D*(g/D+1) := by nlinarith
  have cut' : (g:ℝ) ≤ (D:ℝ)*((g/D:ℕ)+1) := by exact_mod_cast cut
  have dp : (0:ℝ)<D := by exact_mod_cast hD
  have hfrac : ρ*(n:ℝ)/(D:ℝ) ≤ (g/D:ℕ)+1 := (div_le_iff₀ dp).mpr (by linarith [hg.trans cut'])
  rw [←Real.rpow_natCast, ← Real.rpow_neg pos.le]
  calc Q^(-(g/D:ℕ):ℝ) ≤ Q^(1 + (-(ρ/(D:ℝ))*(n:ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le hQ.le (by linarith [show ρ*(n:ℝ)/D=ρ/D*n by ring])
       _ = _ := by rw [Real.rpow_add pos, Real.rpow_one]

/-- The stated square-root window uses the natural integer square root.
Rounding twice costs at most Q² in the real exponential bound. -/
theorem sqrt_gap_rate {Q : ℝ} (hQ : 1<Q) {n g D : ℕ} (hD : 0<D) (hg : n.sqrt ≤ g) :
    (Q^(g/D))⁻¹ ≤ Q^2 * Q^(-Real.sqrt n/(D:ℝ)) := by
  have pos : 0<Q := by linarith
  have sm : (n:ℝ) ≤ ((n.sqrt:ℝ)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' n).le
  have small : Real.sqrt n ≤ (n.sqrt:ℝ)+1 := (Real.sqrt_le_iff.mpr ⟨by positivity, sm⟩)
  have hmod := Nat.mod_lt g hD
  have hex := Nat.div_add_mod g D
  have cut : g+1 ≤ D*(g/D+1) := by nlinarith
  have cut' : (g:ℝ)+1 ≤ (D:ℝ)*((g/D:ℕ)+1) := by exact_mod_cast cut
  have hgg : (n.sqrt:ℝ) ≤ g := by exact_mod_cast hg
  have dp : (0:ℝ)<D := by exact_mod_cast hD
  have hfrac : Real.sqrt n/(D:ℝ) ≤ (g/D:ℕ)+1 := (div_le_iff₀ dp).mpr (by linarith)
  rw [←Real.rpow_natCast, ←Real.rpow_neg pos.le]
  calc Q^(-(g/D:ℕ):ℝ) ≤ Q^((2:ℝ) + (-Real.sqrt n/(D:ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le hQ.le (by rw [neg_div]; linarith)
       _ = _ := by rw [Real.rpow_add pos, Real.rpow_two]

set_option maxRecDepth 8000 in
/-- Absorb the actual nine-difference fibre error, including its factor four.
The exponent left over is much larger than either square or gcd cutoff. -/
theorem good_fibre_rate {Q : ℝ} (hQ : 2 ≤ Q) {g width : ℕ} (hg : 33554432 ≤ g)
    (hm : g/400 ≤ width) :
    4*(33/Real.sqrt (Q^width)+511*(Q^(g/400))⁻¹)^((512:ℝ)⁻¹) ≤
      (Q^(32*subcut g))⁻¹ := by
  set L := subcut g with hL
  set e := 512*(32*L+2)+10 with he
  clear_value e L
  have h1 : 1 ≤ Q := by linarith
  have pos : 0 < Q := by linarith
  have room : 2*e ≤ g/400 := by rw [he,hL]; unfold subcut; omega
  have hrt : Q^e ≤ Real.sqrt (Q^width) := by
    apply Real.le_sqrt_of_sq_le
    rw [←pow_mul]
    exact pow_le_pow_right₀ h1 (by omega)
  have hfull : Q^e ≤ Q^(g/400) := pow_le_pow_right₀ h1 (by omega)
  have h544 : 544 ≤ Q^10 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hQ 10
    norm_num at h; linarith
  have hsum : 33/Real.sqrt (Q^width)+511*(Q^(g/400))⁻¹ ≤ 544/Q^e := by
    have a := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤33) (pow_pos pos e) hrt
    have b := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤511) (pow_pos pos e) hfull
    simp only [div_eq_mul_inv] at a b ⊢
    linarith
  have hroot : (33/Real.sqrt (Q^width)+511*(Q^(g/400))⁻¹)^((512:ℝ)⁻¹) ≤
      (Q^(32*L+2))⁻¹ := by
    apply (Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num : (0:ℝ)<512)).mpr
    refine hsum.trans ?_
    rw [show (512:ℝ)=(512:ℕ) by norm_num, Real.rpow_natCast, inv_pow, ←pow_mul,
      div_le_iff₀ (pow_pos pos e)]
    rw [he, Nat.mul_comm 512 (32*L+2),pow_add,←mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
    exact h544
  refine (mul_le_mul_of_nonneg_left hroot (by norm_num : (0:ℝ)≤4)).trans ?_
  rw [pow_add,mul_inv_rev]
  have base : 4*(Q^2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith [sq_nonneg (Q-2)]
  simpa only [mul_assoc,one_mul] using mul_le_mul_of_nonneg_right base (inv_nonneg.mpr (pow_nonneg pos.le (32*L)))

/-- A fixed relative gap eventually lies in the same uniform window as the
shrinking gap; one unit of total degree is allowed for the upper target. -/
theorem fixed_band_window {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A B g : ℕ, (A+B=n ∨ A+B+1=n) → A+B=3*B+g →
      (B:ℝ) ≤ (1/3-ε)*n → n.sqrt ≤ g ∧ ε*(n:ℝ) ≤ g := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2/ε)
  filter_upwards [eventually_ge_atTop (N^2)] with n hn
  intro A B g he hg hb
  have root : N ≤ n.sqrt := Nat.le_sqrt'.mpr hn
  have hNε : 2 ≤ ε*(N:ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp hN).le
  have hrε : 2 ≤ ε*(n.sqrt:ℝ) := hNε.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast root) hε.le)
  have hs : (n.sqrt:ℝ)*(n.sqrt:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.sqrt_le n
  have ht := (mul_le_mul_of_nonneg_left hs hε.le)
  have hroot : 1 ≤ n.sqrt := by
    by_contra! h
    have hr0 : n.sqrt=0 := by omega
    norm_num [hr0] at hrε
  have hr1 : (1:ℝ) ≤ n.sqrt := by exact_mod_cast hroot
  have hrn : (n.sqrt:ℝ) ≤ ε*(n:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right hrε (Nat.cast_nonneg n.sqrt)]
  have eq : n ≤ 3*B+g+1 := by rcases he with he|he <;> omega
  have eqr : (n:ℝ) ≤ 3*(B:ℝ)+g+1 := by exact_mod_cast eq
  have hεg : ε*(n:ℝ) ≤ g := by linarith
  exact ⟨by exact_mod_cast hrn.trans hεg, hεg⟩

/-- Even two Cauchy--Schwarz square roots leave enough room to sum over
the moving-gcd residue classes and retain one full copy of their cutoff. -/
theorem pay_residue_classes {Q x : ℝ} (hQ : 1 ≤ Q) (g : ℕ)
    (herr : x^4 ≤ (Q^(subcut g))⁻¹) :
    Q^(gcdCut g)*x ≤ (Q^(gcdCut g))⁻¹ := by
  have pos : 0 < Q := by linarith
  have hh := (gcd_class_margin g).1
  have hcut : 8*gcdCut g ≤ subcut g := by omega
  have p := pow_le_pow_right₀ hQ hcut
  have hpow : x^4 ≤ ((Q^(2*gcdCut g))⁻¹)^4 := by
    apply herr.trans
    rw [inv_pow, ←pow_mul, show 2*gcdCut g*4=8*gcdCut g by omega]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr p
  have h := le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0)
      (by positivity : 0 ≤ (Q^(2*gcdCut g))⁻¹) hpow
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0≤Q^gcdCut g)).trans_eq ?_
  rw [two_mul (gcdCut g),pow_add,mul_inv_rev,←mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ pos.ne'),one_mul]

end SuperPolyChar2.Part45w
