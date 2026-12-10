import SuperPolyChar2.Part49c3FastSchedule

/-! # Degree costs in the large-prime conductor split

The short-modulus count is charged before choosing a bound for the three
large-sieve branches. The total-degree constraint pays for the half-degree
branch. Separation of the mark from the short modulus pays for the last
branch even after a fixed common divisor has been extracted.
-/

namespace SuperPolyChar2.Part48h

open Finset Filter Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part49c
open scoped Classical Topology

theorem margin_eventually (q : ℕ) (hq : 2≤q) :
    ∀ᶠ n : ℕ in atTop, 1000*bvMargin q n ≤ n := by
  let Q := Real.log (q:ℝ)
  have pos : 0<Q := Real.log_pos (by exact_mod_cast (show 1<q by omega))
  have hsmall := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1)).bound
    (show 0<Q/24000 by positivity)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hsmall,
    eventually_ge_atTop 2000] with n hn nlarge
  have npos : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have L := Real.log_nonneg npos
  change ‖(Real.log (n:ℝ))^(1:ℝ)‖ ≤ Q/24000 * ‖(n:ℝ)^(1:ℝ)‖ at hn
  simp only [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg L,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n)] at hn
  have hc := Nat.ceil_lt_add_one (show 0≤12*Real.log (n:ℝ)/Q by positivity)
  change (bvMargin q n:ℝ)<12*Real.log (n:ℝ)/Q+1 at hc
  have hs := (div_le_iff₀ pos).mpr (by nlinarith only [hn] :
    12*Real.log (n:ℝ) ≤ ((n:ℝ)/2000)*Q)
  have nbig : (2000:ℝ)≤n := by exact_mod_cast nlarge
  exact_mod_cast (show 1000*(bvMargin q n:ℝ) ≤ n by linarith)

/-- The logarithmic ceiling gives exactly the required inverse twelfth power. -/
theorem margin_saving {q n : ℕ} (hq : 2≤q) (hn : 0<n) :
    (n:ℝ)^12 ≤ (q:ℝ)^(bvMargin q n) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have lp : 0 < Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast (show 1<q by omega))
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have he : 12*Real.log (n:ℝ)/Real.log (q:ℝ) ≤ bvMargin q n := Nat.le_ceil _
  apply (Real.log_le_log_iff (pow_pos np _) (pow_pos hp _)).mp
  simp only [Real.log_pow]
  exact (div_le_iff₀ lp).mp he

noncomputable def branchExponent (N D : ℕ) : ℝ :=
  max ((N:ℝ)/2 + D) (max (7*(N:ℝ)/8) ((N:ℝ)-D))

/-- The three distinct exponents after the factor q^l from summing over
degree-l small moduli. N may be reduced from n by the degree of the gcd. -/
theorem large_degree_budget {n N D l Δ H : ℕ} (hN : N≤n)
    (hM : D+l+Δ+H≤n/2) (hshort : 200*l≤n)
    (hmark : 3*n≤500*D) (hΔ : 1000*Δ≤n) :
    (l:ℝ) + branchExponent N D ≤ (n-Δ:ℕ) := by
  have hdn : Δ≤n := by omega
  rw [Nat.cast_sub hdn]
  have a : 2*(D:ℝ)+2*l+2*Δ≤n := by exact_mod_cast (show 2*D+2*l+2*Δ≤n by omega)
  have b : (N:ℝ)≤n := by exact_mod_cast hN
  have c : 200*(l:ℝ)≤n := by exact_mod_cast hshort
  have d : 3*(n:ℝ)≤500*D := by exact_mod_cast hmark
  have e : 1000*(Δ:ℝ)≤n := by exact_mod_cast hΔ
  unfold branchExponent
  rw [add_max,add_max, max_le_iff,max_le_iff]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Multiplying the fixed-modulus cap by the number of short moduli.
The constant C contains all fixed-shift factors and does not grow with n. -/
theorem vaughan_block_numeric {q C : ℝ} {n N D l Δ H : ℕ} (q1 : 1≤q) (C0 : 0≤C)
    (hn : 1≤n) (hN : N≤n) (hM : D+l+Δ+H≤n/2) (hshort : 200*l≤n)
    (hmark : 3*n≤500*D) (hΔ : 1000*Δ≤n) :
    q^l*(C*((N:ℝ)+1)^3*q^(branchExponent N D)) ≤ 8*C*(n:ℝ)^3*q^(n-Δ) := by
  have qp : 0<q := by linarith
  have p := large_degree_budget hN hM hshort hmark hΔ
  have hp := Real.rpow_le_rpow_of_exponent_le q1 p
  rw [Real.rpow_add qp,Real.rpow_natCast,Real.rpow_natCast] at hp
  have hpoly : ((N:ℝ)+1)^3 ≤ 8*(n:ℝ)^3 := by
    have B : (N:ℝ)+1 ≤ 2*(n:ℝ) := by exact_mod_cast (show N+1≤2*n by omega)
    calc _ ≤ (2*(n:ℝ))^3 := pow_le_pow_left₀ (by positivity) B _
         _ = _ := by ring
  calc
    _ = C*(((N:ℝ)+1)^3*(q^l*q^(branchExponent N D))) := by ring
    _ ≤ C*((8*(n:ℝ)^3)*q^(n-Δ)) := by gcongr
    _ = _ := by ring

/-- Sum over a fixed short degree while allowing the extracted degree N
to vary with the individual cofactor. -/
theorem degree_block_sum {ι : Type*} (S : Finset ι) (N : ι→ℕ) (v : ι→ℝ)
    {q n D l Δ H : ℕ} (hq : 2≤q) {C : ℝ} (hC : 0≤C)
    (card : S.card≤q^l) (hn : 1≤n) (hM : D+l+Δ+H≤n/2) (hshort : 200*l≤n)
    (hmark : 3*n≤500*D) (hΔ : 1000*Δ≤n)
    (lower : ∀ i∈S, N i≤n)
    (bound : ∀ i∈S, |v i|≤C*((N i:ℝ)+1)^3*(q:ℝ)^(branchExponent (N i) D)) :
    |∑ i ∈ S,v i| ≤ 8*C*(n:ℝ)^3*(q:ℝ)^(n-Δ) := by
  have q1 : 1≤(q:ℝ) := by exact_mod_cast (show 1≤q by omega)
  have qp : 0<(q:ℝ) := by linarith
  let V := 8*C*(n:ℝ)^3*(q:ℝ)^(n-Δ)
  have vp : 0≤V := by dsimp [V]; positivity
  have H (i) (hi : i∈S) : |v i|≤V/(q:ℝ)^l := by
    apply (le_div_iff₀ (pow_pos qp _)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (bound i hi) (by positivity)).trans
      (vaughan_block_numeric q1 hC hn (lower i hi) hM hshort hmark hΔ)
  calc
    _ ≤ ∑ i ∈ S, |v i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ S, V/(q:ℝ)^l := sum_le_sum H
    _ = (S.card:ℝ)*(V/(q:ℝ)^l) := by simp [nsmul_eq_mul]
    _ ≤ (q:ℝ)^l*(V/(q:ℝ)^l) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
    _ = _ := by dsimp [V];field_simp

/-- The principal local character costs only its own two terms. The
degree-l cofactor count is charged twice in the first one. -/
theorem principal_block_numeric {q : ℝ} {n N D l Δ : ℕ} (q1 : 1≤q)
    (hn : 1≤n) (hN : N≤n) (hshort : 200*l≤n)
    (hmark : 3*n≤500*D) (hΔ : 1000*Δ≤n) (hDN : D≤N) :
    q^l*((2/(D:ℝ))*(q^l*q^((1-(13/1000:ℝ))*(N:ℝ))+q^(N-D))) ≤ 4*q^(n-Δ) := by
  have qpos : 0<q := by linarith
  have dpos : (1:ℝ)≤D := by exact_mod_cast (show 1≤D by omega)
  have two : 2/(D:ℝ) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have a : (N:ℝ)≤n := by exact_mod_cast hN
  have b : 200*(l:ℝ)≤n := by exact_mod_cast hshort
  have c : 3*(n:ℝ)≤500*D := by exact_mod_cast hmark
  have d : 1000*(Δ:ℝ)≤n := by exact_mod_cast hΔ
  have leq : Δ≤n := by omega
  have hi : (l:ℝ)+(l:ℝ)+(1-(13/1000:ℝ))*(N:ℝ)≤(n-Δ:ℕ) := by
    rw [Nat.cast_sub leq]; linarith
  have hi' : l+(N-D)≤n-Δ := by omega
  have u := Real.rpow_le_rpow_of_exponent_le q1 hi
  rw [Real.rpow_add qpos,Real.rpow_add qpos,Real.rpow_natCast,Real.rpow_natCast] at u
  have v := pow_le_pow_right₀ q1 hi'
  rw [pow_add] at v
  have hq : 0 ≤ q^l := pow_nonneg qpos.le _
  calc
    _ ≤ q^l*(2*(q^l*q^((1-(13/1000:ℝ))*(N:ℝ))+q^(N-D))) := by gcongr
    _ = 2 * ((q^l*q^l)*q^((1-(13/1000:ℝ))*(N:ℝ))+ q^l*q^(N-D)) := by ring
    _ ≤ _ := by linarith only [u,v]

noncomputable def fixedModulusCap (q : ℝ) (N D l : ℕ) : ℝ :=
  (2/(D:ℝ))*(q^l*q^((1-(13/1000:ℝ))*(N:ℝ))+q^(N-D)) +
    3*((N:ℝ)+1)^3*q^(branchExponent N D)

/-- Per-modulus character decomposition followed by summation over the
actual signed support of the fixed short degree. -/
theorem fixed_degree_block {ι κ : Type*} (ps : Finset ι) (S : Finset κ)
    (N : κ→ℕ) (w : κ→ℝ) (row : ι→κ→ℝ) {q n D l Δ H : ℕ} (hq : 2≤q)
    (card : S.card≤q^l) (hn : 1≤n) (hM : D+l+Δ+H≤n/2) (hshort : 200*l≤n)
    (hmark : 3*n≤500*D) (hΔ : 1000*Δ≤n)
    (degree : ∀ d∈S, n-H≤N d ∧ N d≤n) (hw : ∀ d∈S, |w d|≤1)
    (perMod : ∀ d∈S, (∑ P ∈ ps, |row P d|) ≤ fixedModulusCap q (N d) D l) :
    |∑ P ∈ ps, ∑ d ∈ S,w d*row P d| ≤ 28*(n:ℝ)^3*(q:ℝ)^(n-Δ) := by
  have qp : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have q1 : 1≤(q:ℝ) := by exact_mod_cast (show 1≤q by omega)
  let V := 28*(n:ℝ)^3*(q:ℝ)^(n-Δ)
  have hV : 0≤V := by dsimp [V];positivity
  have bound (d) (hd : d∈S) : |∑ P ∈ ps,w d*row P d|≤V/(q:ℝ)^l := by
    obtain ⟨lower,upper⟩ := degree d hd
    have dn : D≤N d := by omega
    have hp := principal_block_numeric q1 hn upper hshort hmark hΔ dn
    have hnp := vaughan_block_numeric q1 (by norm_num : (0:ℝ)≤3) hn upper hM hshort hmark hΔ
    have one : (1:ℝ)≤(n:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hn)
    have per := perMod d hd
    apply (le_div_iff₀ (pow_pos qp _)).mpr
    have hs : |∑ P ∈ ps,w d*row P d| ≤ fixedModulusCap q (N d) D l :=
      (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun P _ => by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hw d hd)).trans per)
    apply (mul_le_mul_of_nonneg_right hs (pow_nonneg qp.le _)).trans
    dsimp only [fixedModulusCap,V]
    have zz := mul_le_mul_of_nonneg_right one (pow_nonneg qp.le (n-Δ))
    linarith only [hp,hnp,zz]
  rw [sum_comm]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _d ∈ S,V/(q:ℝ)^l := sum_le_sum bound
    _ = (S.card:ℝ)*(V/(q:ℝ)^l) := by simp [nsmul_eq_mul]
    _ ≤ (q:ℝ)^l*(V/(q:ℝ)^l) := mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
    _ = _ := by dsimp [V];field_simp

/-- At the scheduled ceiling the cost of the two large-sieve degree
indices and all constants still leaves seven inverse powers of n. -/
theorem polynomial_block_absorption {q : ℕ} (hq : 2≤q) :
    ∀ᶠ n : ℕ in atTop, 28*(n:ℝ)^3*(q:ℝ)^(n-bvMargin q n) ≤ (q:ℝ)^n/(n:ℝ)^7 := by
  filter_upwards [margin_eventually q hq,eventually_ge_atTop 6] with n hm hn
  have hd : bvMargin q n≤n := by omega
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have qp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hpow := margin_saving hq (show 0<n by omega)
  have n₆ : (6:ℝ)≤n := by exact_mod_cast hn
  have sq : (28:ℝ)≤(n:ℝ)^2 := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤6) n₆]
  have c : 28*(n:ℝ)^10 ≤ (q:ℝ)^(bvMargin q n) := by
    calc
      _ ≤ (n:ℝ)^2*(n:ℝ)^10 := mul_le_mul_of_nonneg_right sq (by positivity)
      _ = (n:ℝ)^12 := by ring
      _ ≤ _ := hpow
  apply (le_div_iff₀ (pow_pos hp _)).mpr
  calc
    _ = 28*(n:ℝ)^10*(q:ℝ)^(n-bvMargin q n) := by ring
    _ ≤ (q:ℝ)^(bvMargin q n)*(q:ℝ)^(n-bvMargin q n) :=
      mul_le_mul_of_nonneg_right c (pow_nonneg qp.le _)
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le hd]

end SuperPolyChar2.Part48h
