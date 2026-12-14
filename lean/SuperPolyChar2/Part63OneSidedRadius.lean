import SuperPolyChar2.Part63OneSidedMoments
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-! Power sums on the entire finite spectrum. A one-sided real moment
bound suffices; this does not assume an absolute-value moment bound. -/
namespace SuperPolyChar2.Part63
open Finset Filter Complex
open scoped Topology ComplexConjugate
noncomputable section

private theorem seqAvg_mode (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Tendsto (seqAvg fun n => (z^(n+1)).re) atTop (𝓝 (if z=1 then 1 else 0)) := by
  classical
  by_cases hz1 : z = 1
  · subst z
    simp only [ite_true, one_pow, Complex.one_re]
    change Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ _i ∈ range n, (1 : ℝ)) atTop (𝓝 1)
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).cesaro
  rw [ite_eq_right hz1]
  have hnorm (n : ℕ) : ‖∑ j ∈ range n, z^(j+1)‖ ≤ 2 / ‖z-1‖ := by
    simp_rw [pow_succ]
    rw [← sum_mul,geom_sum_eq hz1,norm_mul,norm_div]
    have htop : ‖z^n-1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by
        rw [norm_pow,norm_one]
        linarith [pow_le_one₀ (n:=n) (norm_nonneg z) hz])
    exact (mul_le_of_le_one_right (by positivity) hz).trans
      (div_le_div_of_nonneg_right htop (norm_nonneg _))
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun _ => abs_nonneg _) _
    (tendsto_const_div_atTop_nhds_zero_nat (2/‖z-1‖))
  intro n
  dsimp [seqAvg]
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),← Complex.re_sum]
  calc _ ≤ (n:ℝ)⁻¹ * (2/‖z-1‖) :=
        mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hnorm n)) (by positivity)
    _ = _ := by ring

private theorem seqAvg_modes {ι : Type*} [Fintype ι] (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    Tendsto (seqAvg fun n => (∑ i,(z i)^(n+1)).re) atTop
      (𝓝 (∑ i, if z i=1 then (1:ℝ) else 0)) := by
  classical
  simp only [Complex.re_sum]
  have he : (seqAvg fun n => ∑ i, ((z i)^(n+1)).re) =
      fun N => ∑ i, seqAvg (fun n => ((z i)^(n+1)).re) N := by
    funext N
    unfold seqAvg
    rw [sum_comm, mul_sum]
  rw [he]
  exact tendsto_finsetSum _ fun i _ => seqAvg_mode _ (hz i)

theorem reciprocal_bound_of_real_moments {ι : Type*} [Fintype ι]
    {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (α : ι → ℂ)
    (bound : ∀ n : ℕ, 0 < n → (∑ i,(α i)^n).re ≤ C*R^n)
    (i : ι) : ‖α i‖ ≤ R := by
  classical
  by_contra! hi
  obtain ⟨j,_,hmax⟩ := univ.exists_max_image (fun i => ‖α i‖) ⟨i,mem_univ _⟩
  let ρ := ‖α j‖
  have hlarge : R < ρ := hi.trans_le (hmax i (mem_univ i))
  have hρ : 0 < ρ := hR.trans hlarge
  let z (i : ι) := α i / (ρ : ℂ)
  have small (i : ι) : ‖z i‖ ≤ 1 := by
    change ‖α i / (ρ : ℂ)‖ ≤ 1
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ,div_le_one hρ]
    exact hmax i (mem_univ i)
  have unit : ‖z j‖ = 1 := by
    change ‖α j / (ρ : ℂ)‖ = 1
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
    exact div_self hρ.ne'
  let u (n : ℕ) := (∑ i,(z i)^(n+1)).re
  let v (n : ℕ) := C*(R/ρ)^(n+1)
  have hv0 (n : ℕ) : 0 ≤ v n := by dsimp [v]; positivity
  have hu_le (n : ℕ) : u n ≤ v n := by
    dsimp only [u,v,z]
    simp only [div_pow, ← Complex.ofReal_pow]
    have hs : (∑ t, (α t)^(n+1) / ((ρ^(n+1) : ℝ) : ℂ)) =
        (∑ t, (α t)^(n+1)) / ((ρ^(n+1) : ℝ) : ℂ) := by
      simp only [div_eq_mul_inv, sum_mul]
    rw [hs, Complex.div_ofReal_re, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (bound (n+1) (by omega))
      (show 0 ≤ ρ^(n+1) by positivity)
  have hv_single : Tendsto v atTop (𝓝 0) := by
    have hs := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ R/ρ)
      ((div_lt_one hρ).mpr hlarge)).comp (tendsto_add_atTop_nat 1)
    simpa [v] using hs.const_mul C
  have hv := hv_single.cesaro
  let z₁ (i : ι) := z i * z j
  let z₂ (i : ι) := z i * conj (z j)
  let u₁ (n : ℕ) := (∑ i,(z₁ i)^(n+1)).re
  let u₂ (n : ℕ) := (∑ i,(z₂ i)^(n+1)).re
  let w (n : ℕ) := u n * (1 + ((z j)^(n+1)).re)
  have hz₁ (i : ι) : ‖z₁ i‖ ≤ 1 := by
    dsimp [z₁]
    rw [norm_mul,unit,mul_one]
    exact small i
  have hz₂ (i : ι) : ‖z₂ i‖ ≤ 1 := by
    dsimp [z₂]
    rw [norm_mul, norm_conj,unit,mul_one]
    exact small i
  have eq1 : z₂ j = 1 := by
    change z j * conj (z j) = 1
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, unit]
    norm_num
  have leWeight (n : ℕ) : |((z j)^(n+1)).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_pow,unit,one_pow])
  have hw_upper (n : ℕ) : w n ≤ 2*v n := by
    have hr := abs_le.mp (leWeight n)
    dsimp [w]
    calc
      _ ≤ v n * (1+((z j)^(n+1)).re) :=
        mul_le_mul_of_nonneg_right (hu_le n) (by linarith only [hr.1])
      _ ≤ v n * 2 := mul_le_mul_of_nonneg_left (by linarith only [hr.2]) (hv0 n)
      _ = _ := by ring
  have he (n : ℕ) : w n = u n + (1/2:ℝ)*(u₁ n + u₂ n) := by
    have polar (a b : ℂ) : (a*b).re + (a*conj b).re = 2*a.re*b.re := by
      simp only [mul_re, conj_re, conj_im]
      ring
    dsimp only [w,u₁,u₂,z₁,z₂,u]
    simp only [mul_pow,← sum_mul,← map_pow]
    rw [polar]
    ring
  have hmeanW : seqAvg w =
      fun n => seqAvg u n + (1/2:ℝ)*(seqAvg u₁ n+seqAvg u₂ n) := by
    funext n
    simp only [seqAvg,he,sum_add_distrib,← mul_sum]
    ring
  let c := ∑ i, if z i=1 then (1:ℝ) else 0
  let c₁ := ∑ i, if z₁ i=1 then (1:ℝ) else 0
  let c₂ := ∑ i, if z₂ i=1 then (1:ℝ) else 0
  have hpos : (1:ℝ) ≤ c₂ := by
    have H := single_le_sum (f:=fun i => if z₂ i = 1 then (1:ℝ) else 0)
      (fun i _ => by split_ifs <;> norm_num) (mem_univ j)
    simpa only [eq1,ite_true] using H
  have hc : 0 ≤ c := sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hc₁ : 0 ≤ c₁ := sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hwlim : Tendsto (seqAvg w) atTop (𝓝 (c+(1/2:ℝ)*(c₁+c₂))) := by
    rw [hmeanW]
    exact (seqAvg_modes z small).add (((seqAvg_modes z₁ hz₁).add
      (seqAvg_modes z₂ hz₂)).const_mul (1/2:ℝ))
  have hvmean : Tendsto (fun n => 2*seqAvg v n) atTop (𝓝 0) := by
    simpa [seqAvg] using hv.const_mul (2:ℝ)
  have hb := le_of_tendsto_of_tendsto' hwlim hvmean (fun n => by
    rw [← seqAvg_mul]
    exact seqAvg_mono hw_upper n)
  linarith only [hb,hpos,hc,hc₁]

/-- It is sufficient to count over extension degrees that are multiples of
a single fixed positive integer. -/
theorem reciprocal_bound_of_progression_moments {ι : Type*} [Fintype ι]
    {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (α : ι → ℂ)
    {s : ℕ} (hs : 0 < s)
    (bound : ∀ n : ℕ, 0 < n → (∑ i,(α i)^(s*n)).re ≤ C*R^(s*n))
    (i : ι) : ‖α i‖ ≤ R := by
  have hpow := reciprocal_bound_of_real_moments (pow_pos hR s) hC
    (fun i => (α i)^s) (fun n hn => by simpa only [pow_mul] using bound n hn) i
  rw [norm_pow] at hpow
  by_contra! hi
  exact (not_lt_of_ge hpow) (pow_lt_pow_left₀ hi hR.le hs.ne')

/-- The constants and minimum extension degree can depend on the ray.
Finitely many short degrees do not enter the final radius. -/
theorem reciprocal_bound_of_eventual_progression_moments {ι : Type*} [Fintype ι]
    {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (α : ι → ℂ)
    {s : ℕ} (hs : 0 < s) (N : ℕ)
    (bound : ∀ n : ℕ, N ≤ n → 0 < n → (∑ i,(α i)^(s*n)).re ≤ C*R^(s*n))
    (i : ι) : ‖α i‖ ≤ R := by
  let T : ℝ := ∑ n ∈ range N, ‖∑ j, (α j)^(s*n)‖ / R^(s*n)
  have hT : 0 ≤ T := by
    unfold T
    exact sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) (by positivity)
  apply reciprocal_bound_of_progression_moments hR (add_nonneg hC hT) α hs
  intro n hn
  by_cases hnN : N ≤ n
  · exact (bound n hnN hn).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hT) (by positivity))
  · have hd : 0 < R^(s*n) := by positivity
    have hsingle : ‖∑ j, (α j)^(s*n)‖ / R^(s*n) ≤ T :=
      single_le_sum (f:=fun n => ‖∑ j,(α j)^(s*n)‖ / R^(s*n))
        (fun _ _ => by positivity) (mem_range.mpr (lt_of_not_ge hnN))
    exact (Complex.re_le_norm _).trans (((div_le_iff₀ hd).mp hsingle).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hd.le))

end
end SuperPolyChar2.Part63
