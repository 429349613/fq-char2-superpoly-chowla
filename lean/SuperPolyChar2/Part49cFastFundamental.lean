import SuperPolyChar2.Part46iSmallPrimeSieve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Fast Bonferroni truncation on the logarithmic prime cutoff

The depth is rounded up. The degree budget below includes that rounding:
each retained product has at most depth factors, all of degree below the
small-prime cutoff.
-/

namespace SuperPolyChar2.Part49c

open Finset Filter Polynomial Char2Chowla.Part27a1 Part46i
open scoped Classical Topology

noncomputable def depth (n : ℕ) : ℕ := ⌈7*Real.log n / Real.log (Real.log n)⌉₊

noncomputable def cutoff (q : ℕ) (n : ℕ) : ℕ := ⌊20*Real.log n / Real.log q⌋₊

noncomputable def modulusBudget (q n : ℕ) : ℕ := depth n * cutoff q n

/-- The cutoff, depth and their integer product retain a logarithm in the
denominator after rounding. -/
theorem parameter_bounds {q : ℕ} (hq : 2 ≤ q) :
    ∀ᶠ n : ℕ in atTop,
      let L := Real.log (n:ℝ)
      let ℓ := Real.log L
      0 < cutoff q n ∧ 0<ℓ ∧ 7*L/ℓ ≤ (depth n:ℝ) ∧
      (depth n:ℝ) ≤ 8*L/ℓ ∧ (cutoff q n:ℝ) ≤ 20*L/Real.log q ∧
      (modulusBudget q n:ℝ) ≤ (160/Real.log q)*L^2/ℓ := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hqpos : 0<Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast (show 1<q by omega))
  filter_upwards [hlog.eventually_ge_atTop (max 2 (Real.log q))] with n H
  let L := Real.log (n:ℝ)
  let ℓ := Real.log L
  obtain ⟨h2,hQ⟩ := max_le_iff.mp H
  change 2 ≤ L at h2
  change Real.log (q:ℝ) ≤ L at hQ
  have hL : 0<L := by linarith
  have he : 0<ℓ := Real.log_pos (by linarith)
  have heL : ℓ ≤ L := (Real.log_le_sub_one_of_pos hL).trans (by linarith)
  have h1 : 1 ≤ 20*L/Real.log q := (le_div_iff₀ hqpos).mpr (by linarith)
  have hcut : 0<cutoff q n := (Nat.one_le_floor_iff _).mpr h1
  have hz : (cutoff q n:ℝ) ≤ 20*L/Real.log q := Nat.floor_le (by linarith)
  have hk : 7*L/ℓ ≤ (depth n:ℝ) := Nat.le_ceil _
  have hk' : (depth n:ℝ) ≤ 8*L/ℓ := by
    have h0 : 0 ≤ 7*L/ℓ := by positivity
    have hlt := Nat.ceil_lt_add_one h0
    change (depth n:ℝ) < _ at hlt
    apply hlt.le.trans
    field_simp
    linarith
  refine ⟨hcut,he,hk,hk',hz,?_⟩
  change ((depth n * cutoff q n : ℕ):ℝ) ≤ _
  rw [Nat.cast_mul]
  apply (mul_le_mul hk' hz (Nat.cast_nonneg _) (by positivity)).trans_eq
  ring

/-- Bonferroni's actual factorial moment saves five powers of the degree
uniformly in every integer cutoff z up to c log n. -/
theorem fast_factorial {K : Type*} [Field K] [Fintype K] [CharP K 2] {c : ℝ} (hc : 0<c) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℕ, 0<z → (z:ℝ) ≤ c*Real.log n →
      (primeMass K z)^(depth n) / (depth n).factorial ≤ ((n:ℝ)^5)⁻¹ := by
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hu := Real.tendsto_log_atTop.comp hL
  have tiny := (isLittleO_pow_exp_pos_mul_atTop 1 (by norm_num : (0:ℝ)<1/4)).bound (by norm_num : (0:ℝ)<1/8)
  filter_upwards [hu.eventually tiny, hu.eventually_ge_atTop (max 1 (1+Real.log c)),
    eventually_ge_atTop 1] with n hsmall hbig hn
  intro z hz hzc
  let L := Real.log (n:ℝ)
  let ℓ := Real.log L
  let t := Real.exp (3*ℓ/4)
  let M := primeMass K z
  let k := depth n
  have hn' : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hLpos : 0<L := by
    have hnon : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hn)
    by_contra! h
    have hl0 := le_antisymm h hnon
    rcases max_le_iff.mp hbig with ⟨h1,_⟩
    change 1≤Real.log L at h1
    rw [hl0,Real.log_zero] at h1
    norm_num at h1
  have he : 0<ℓ := by have H := (max_le_iff.mp hbig).1;change 1≤ℓ at H; linarith
  have hM : M≤2*ℓ := by
    have hbound := prime_mass_le_log K hz
    have hlog := Real.log_le_log (by exact_mod_cast hz) hzc
    rw [Real.log_mul hc.ne' hLpos.ne'] at hlog
    have hconst := (max_le_iff.mp hbig).2
    change 1+Real.log c ≤ ℓ at hconst
    change Real.log (z:ℝ) ≤ Real.log c + ℓ at hlog
    dsimp only [M];linarith
  have hmin : 0≤M := by dsimp [M,primeMass];positivity
  have hsmall' : ℓ ≤ (1/8:ℝ)*Real.exp (ℓ/4) := by
    change ‖ℓ^1‖ ≤ (1/8:ℝ)*‖Real.exp ((1/4:ℝ)*ℓ)‖ at hsmall
    simpa only [pow_one,Real.norm_eq_abs,abs_of_pos he,abs_of_pos (Real.exp_pos _),
      div_eq_mul_inv,one_mul,mul_comm] using hsmall
  have hexp : t * Real.exp (ℓ/4) = L := by
    dsimp only [t]
    rw [←Real.exp_add,show 3*ℓ/4+ℓ/4 = ℓ by ring,Real.exp_log hLpos]
  have ht : 0<t := Real.exp_pos _
  have hpay : t*M ≤ L/4 := by
    have haux := mul_le_mul_of_nonneg_left (show M≤Real.exp (ℓ/4)/4 by linarith) ht.le
    rwa [mul_div_assoc',hexp] at haux
  have hk : 7*L ≤ (k:ℝ)*ℓ := (div_le_iff₀ he).mp (Nat.le_ceil _)
  have exponent : t*M ≤ (3*ℓ/4)*(k:ℝ)-5*L := by nlinarith only [hpay,hk]
  have hfac := Real.pow_div_factorial_le_exp (t*M) (mul_nonneg ht.le hmin) k
  apply le_of_mul_le_mul_right (a := t^k) ?_ (pow_pos ht k)
  calc
    (M^k/k.factorial) * t^k = (t*M)^k/k.factorial := by rw [mul_pow];ring
    _ ≤ Real.exp (t*M) := hfac
    _ ≤ Real.exp ((3*ℓ/4)*(k:ℝ)-5*L) := Real.exp_le_exp.mpr exponent
    _ = ((n:ℝ)^5)⁻¹*t^k := by
      rw [Real.exp_sub,mul_comm (3*ℓ/4),Real.exp_nat_mul,show 5*L=(5:ℕ)*L by norm_num,
        Real.exp_nat_mul, Real.exp_log hn']
      dsimp only [t];ring

attribute [local instance] fintypeMonicDegK

/-- The two concrete replacement errors used by the sieve, summed over a
complete monic layer. The marked error retains the harmonic width factor. -/
theorem scheduled_L1 (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∀ᶠ n : ℕ in atTop,
      let z := cutoff (qK K) n
      let k := depth n
      (∑ F : MonicDegK K n,
        |(if Part46a.Rough z F.1 then (1:ℝ) else 0)-roughWeight K z k F.1|) ≤
        (qK K:ℝ)^n/(n:ℝ)^5 ∧
      ∀ lo hi : ℕ, 0<lo →
        (∑ e ∈ Icc lo hi, ∑ P ∈ monicIrredFinsetK K e, ∑ F : MonicDegK K n,
          if P ∣ F.1 then |(if Part46a.Rough z (F.1 /ₘ P) then (1:ℝ) else 0)-
            roughWeight K z k (F.1 /ₘ P)| else 0) ≤
          ((Icc lo hi).card:ℝ)/(lo:ℝ)*((qK K:ℝ)^n/(n:ℝ)^5) := by
  have hq : 2≤qK K := two_le_qK
  have hlog : 0<Real.log (qK K:ℝ) := Real.log_pos (by exact_mod_cast hq)
  have hc : 0<20/Real.log (qK K:ℝ) := by positivity
  filter_upwards [parameter_bounds hq, fast_factorial (K:=K) hc] with n hp hfast
  let z := cutoff (qK K) n
  let k := depth n
  have hzc : (z:ℝ) ≤ (20/Real.log (qK K:ℝ))*Real.log n :=
    hp.2.2.2.2.1.trans_eq (by ring)
  have fac := hfast z hp.1 hzc
  have err : (qK K:ℝ)^n*(primeMass K z)^k/k.factorial ≤ (qK K:ℝ)^n/(n:ℝ)^5 := by
    rw [mul_div_assoc,div_eq_mul_inv ((qK K:ℝ)^n) ((n:ℝ)^5)]
    exact mul_le_mul_of_nonneg_left fac (by positivity)
  refine ⟨(rough_weight_L1 K z k n).trans err,?_⟩
  intro lo hi hlo
  apply (marked_rough_L1 K z k n lo hi hlo).trans
  rw [←mul_div_assoc]
  exact mul_le_mul_of_nonneg_left err (by positivity)

end SuperPolyChar2.Part49c
