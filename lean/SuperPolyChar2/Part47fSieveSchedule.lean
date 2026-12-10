import SuperPolyChar2.Part46bTriprimeCount
import SuperPolyChar2.Part46dSemiprimeStrip
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Integer cutoffs at the logarithmic rate -/

namespace SuperPolyChar2.Part47f

open Filter
open scoped Topology

noncomputable def rate (n : ℕ) : ℝ := Real.log (Real.log (n:ℝ)) / Real.log n
noncomputable def scale (n : ℕ) : ℝ := (n:ℝ)^(1/24:ℝ)
noncomputable def smallPrimeCut (n : ℕ) := ⌊(scale n)^16⌋₊
noncomputable def depth (n : ℕ) := ⌊(scale n)^3⌋₊
noncomputable def modulusBudget (n : ℕ) := depth n * smallPrimeCut n
def roughCut (n : ℕ) := (n-n.sqrt-3)/3
noncomputable def stripWidth (C : ℝ) (n : ℕ) :=
  ⌈(C+2)*(n:ℝ)*rate n⌉₊ + modulusBudget n + 1
noncomputable def sieveTop (C : ℝ) (n : ℕ) := n/2-stripWidth C n

theorem scale_pow (n : ℕ) : (scale n)^24 = (n:ℝ) := by
  unfold scale
  rw [←Real.rpow_natCast, ←Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

theorem rate_zero : Tendsto rate atTop (𝓝 0) := by
  have H := (isLittleO_log_rpow_atTop (r:=1) zero_lt_one).tendsto_div_nhds_zero
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  change Tendsto (fun n : ℕ => Real.log (Real.log (n:ℝ)) / Real.log n) atTop (𝓝 0)
  simpa [Function.comp_def] using H.comp hl

private theorem log_small : ∀ᶠ n : ℕ in atTop,
    100 ≤ scale n ∧ 1 ≤ Real.log (Real.log (n:ℝ)) ∧
      0 < Real.log (n:ℝ) ∧ Real.log (n:ℝ) ≤ scale n := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hU := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/24)).comp ht
  have hl := Real.tendsto_log_atTop.comp ht
  have hs := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/24)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [hU.eventually_ge_atTop 100, (Real.tendsto_log_atTop.comp hl).eventually_ge_atTop 1,
    hl.eventually_ge_atTop 1,ht.eventually hs] with n h1 h2 h3 h4
  change 1 ≤ Real.log (n:ℝ) at h3
  change ‖Real.log (n:ℝ)‖ ≤ 1*‖scale n‖ at h4
  have hpos : 0 ≤ scale n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact ⟨h1,h2,by linarith,by simpa [Real.norm_eq_abs,abs_of_nonneg hpos,abs_of_nonneg (show 0≤Real.log (n:ℝ) by linarith)] using h4⟩

/-- A common polynomial saving dominates all the floor and tie costs. -/
theorem inverse_scale_le_rate : ∀ᶠ n : ℕ in atTop, (scale n)⁻¹ ≤ rate n := by
  filter_upwards [log_small] with n h
  have hp : 0 < scale n := by linarith [h.1]
  rw [rate, inv_eq_one_div]
  exact div_le_div₀ (by linarith [h.2.1]) h.2.1 h.2.2.1 h.2.2.2

/-- Explicit rounding bounds for the sieve depth, small-prime cutoff and
the modulus budget. The same scale yields n = scale^24 exactly. -/
theorem small_cut_bounds : ∀ᶠ n : ℕ in atTop,
    let u := scale n
    2 ≤ smallPrimeCut n ∧ 1 ≤ depth n ∧
    u^16/2 ≤ (smallPrimeCut n:ℝ) ∧ (smallPrimeCut n:ℝ) ≤ u^16 ∧
    u^3/2 ≤ (depth n:ℝ) ∧ (depth n:ℝ) ≤ u^3 ∧
    (modulusBudget n:ℝ) ≤ u^19 := by
  filter_upwards [log_small] with n h
  intro u
  have hu : 2 ≤ u := by change 2 ≤ scale n; linarith [h.1]
  have h16 : 4 ≤ u^16 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hu 16
    norm_num at this; linarith
  have h3 : 4 ≤ u^3 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hu 3
    norm_num at this; linarith
  have b := Nat.floor_le (by linarith : (0:ℝ)≤u^16)
  have c := Nat.lt_floor_add_one (u^16)
  have i := Nat.floor_le (by linarith : (0:ℝ)≤u^3)
  have j := Nat.lt_floor_add_one (u^3)
  change 2 ≤ ⌊u^16⌋₊ ∧ 1 ≤ ⌊u^3⌋₊ ∧ _
  refine ⟨by exact_mod_cast (by linarith : (2:ℝ) ≤ ⌊u^16⌋₊),
    by exact_mod_cast (by linarith : (1:ℝ) ≤ ⌊u^3⌋₊),by change u^16/2 ≤ (⌊u^16⌋₊:ℝ);linarith,
    b,by change u^3/2 ≤ (⌊u^3⌋₊:ℝ);linarith,i,?_⟩
  change ((depth n*smallPrimeCut n:ℕ):ℝ) ≤ u^19
  rw [Nat.cast_mul,show (19:ℕ)=3+16 by decide,pow_add]
  exact mul_le_mul i b (Nat.cast_nonneg _) (by positivity)

/-- The sieve dimension and the tie events are both negligible at the
desired rate, even after division by the same-degree prime count. -/
theorem polynomial_costs : ∀ᶠ n : ℕ in atTop,
    (n:ℝ)/(smallPrimeCut n:ℝ)^2 ≤ 4*rate n ∧
    (modulusBudget n:ℝ)/(n:ℝ) ≤ rate n ∧
    (n:ℝ)⁻¹ ≤ rate n := by
  filter_upwards [log_small,small_cut_bounds,inverse_scale_le_rate] with n hs small hrate
  let u := scale n
  have hp : 1 ≤ u := by dsimp [u]; linarith [hs.1]
  have hpos : 0<u := by linarith
  have npos : 0 < (n:ℝ) := (scale_pow n) ▸ pow_pos hpos 24
  have hcut : 0 < (smallPrimeCut n:ℝ) := by exact_mod_cast (show 0<smallPrimeCut n by have := small.1; omega)
  have power : u^24=(n:ℝ) := scale_pow n
  have tie : (n:ℝ)/(smallPrimeCut n:ℝ)^2 ≤ 4*u⁻¹ := by
    rw [←div_eq_mul_inv, div_le_div_iff₀ (by positivity) hpos, ←power]
    have hh := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ u^16/2) small.2.2.1 2
    have h25 := pow_le_pow_right₀ hp (by decide : (25:ℕ)≤32)
    change (u^16/2)^2 ≤ _ at hh
    nlinarith [show u^24*u=u^25 by ring,show (u^16)^2=u^32 by ring]
  have cost : (modulusBudget n:ℝ)/(n:ℝ) ≤ u⁻¹ := by
    rw [inv_eq_one_div,div_le_div_iff₀ npos hpos, one_mul, ←power]
    have h19 : (modulusBudget n:ℝ) ≤ u^19 := small.2.2.2.2.2.2
    exact (mul_le_mul_of_nonneg_right h19 hpos.le).trans (by
      rw [←pow_succ]; exact pow_le_pow_right₀ hp (by decide))
  exact ⟨tie.trans (mul_le_mul_of_nonneg_left hrate (by norm_num)),cost.trans hrate,
    ((inv_le_inv₀ npos hpos).mpr (by rw [←power];simpa using pow_le_pow_right₀ hp (by decide : (1:ℕ)≤24))).trans hrate⟩

/-- Admissibility of the two Buchstab cutoffs together with the modulus slack
and the comparison of the normalized strip width with the logarithmic rate. -/
theorem cutoff_geometry {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      let z := roughCut n
      let y := sieveTop C n
      let g := n-3*z
      let D := modulusBudget n
      1 ≤ z ∧ smallPrimeCut n ≤ z ∧ z ≤ y ∧ n = 3*z+g ∧ n < 4*z ∧
      2*y < n ∧ n < 3*(y+1) ∧ n.sqrt ≤ g ∧ g ≤ n.sqrt+5 ∧
      (D+y:ℕ) ≤ (n:ℝ)/2-(C+2)*n*rate n ∧
      ((n/2-y:ℕ):ℝ)/(n:ℝ) ≤ (C+5)*rate n := by
  have δ : 0 < 1/(100*(C+2)) := by positivity
  filter_upwards [log_small,small_cut_bounds,inverse_scale_le_rate,polynomial_costs,
    rate_zero.eventually_lt_const δ, eventually_ge_atTop 1000] with n hs hcut hinv hcost hδ hn
  dsimp only
  let u := scale n
  have u100 : (100:ℝ) ≤ u := hs.1
  have u1 : 1 ≤ u := by linarith
  have p : 0 < u := by linarith
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have rpos : 0 ≤ rate n := (inv_nonneg.mpr p.le).trans hinv
  have pow24 : u^24=(n:ℝ) := scale_pow n
  have z016 : (smallPrimeCut n:ℝ) ≤ u^16 := hcut.2.2.2.1
  have zsmall : 100*smallPrimeCut n ≤ n := by
    have : (100:ℝ)*(smallPrimeCut n:ℝ) ≤ n := calc
      _ ≤ u*u^16 := mul_le_mul u100 z016 (Nat.cast_nonneg _) p.le
      _ ≤ _ := by rw [←pow_succ',←pow24]; exact pow_le_pow_right₀ u1 (by decide)
    exact_mod_cast this
  have ds19 : (modulusBudget n:ℝ) ≤ u^19 := hcut.2.2.2.2.2.2
  have dsmall : (100:ℝ)*(modulusBudget n:ℝ) ≤ n := calc
    _ ≤ u*u^19 := mul_le_mul u100 ds19 (Nat.cast_nonneg _) p.le
    _ ≤ _ := by rw [←pow_succ',←pow24]; exact pow_le_pow_right₀ u1 (by decide)
  have rsmall : 100*((C+2)*(n:ℝ)*rate n) ≤ n := by
    have h0 := (lt_div_iff₀ (by positivity : (0:ℝ)<100*(C+2))).mp hδ
    nlinarith [mul_le_mul_of_nonneg_right h0.le npos.le]
  let W := stripWidth C n
  have lowW : (C+2)*(n:ℝ)*rate n + (modulusBudget n:ℝ) ≤ (W:ℝ) := by
    dsimp only [W, stripWidth]
    push_cast
    linarith [Nat.le_ceil ((C+2)*(n:ℝ)*rate n)]
  have upW : (W:ℝ) ≤ (C+2)*(n:ℝ)*rate n + (modulusBudget n:ℝ)+2 := by
    dsimp only [W,stripWidth]
    push_cast
    linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ (C+2)*(n:ℝ)*rate n)).le]
  have wsmall : 10*W ≤ n := by
    have hin : (1000:ℝ) ≤ n := by exact_mod_cast hn
    have : (10:ℝ)*W ≤ n := by linarith
    exact_mod_cast this
  have wpos : 0<W := by dsimp only [W,stripWidth]; omega
  have yW : sieveTop C n+W=n/2 := by dsimp only [sieveTop,W]; omega
  have sqrt_small : 8*n.sqrt+20 ≤ n := by
    have sq := Nat.sqrt_le n
    by_cases H : 20 ≤ n.sqrt
    · nlinarith [Nat.mul_le_mul_right n.sqrt H]
    · omega
  have Z : n-(n.sqrt+3) = 3*roughCut n + (n-n.sqrt-3)%3 := by
    unfold roughCut
    omega
  have ratio : ((n/2-sieveTop C n:ℕ):ℝ)/(n:ℝ) ≤ (C+5)*rate n := by
    rw [show n/2-sieveTop C n=W by omega,div_le_iff₀ npos]
    have hd := (div_le_iff₀ npos).mp hcost.2.1
    have h1 := (div_le_iff₀ npos).mp (show 1/(n:ℝ)≤rate n by simpa only [one_div] using hcost.2.2)
    nlinarith
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, ?_, ratio⟩
  have hh : ((n/2:ℕ):ℝ) ≤ (n:ℝ)/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (by omega : n/2*2 ≤ n)
  have hy : (sieveTop C n:ℝ) + W = ((n/2:ℕ):ℝ) := by exact_mod_cast yW
  push_cast
  linarith

/-- The two geometric errors in the prime remainder theorem, with its
actual constants. -/
theorem prime_remainder_cost {C : ℝ} (hC : 0≤C) :
    ∀ᶠ n : ℕ in atTop,
      18*((n/2-sieveTop C n:ℕ):ℝ)/(n:ℝ) +
      384*((((n-3*roughCut n)+1:ℕ):ℝ)/(n:ℝ))^2 ≤
        (18*(C+5)+1536)*rate n := by
  filter_upwards [cutoff_geometry hC, polynomial_costs, eventually_ge_atTop 1000] with n H rate' hn
  have hgap : n-3*roughCut n ≤ n.sqrt+5 := H.2.2.2.2.2.2.2.2.1
  have width := H.2.2.2.2.2.2.2.2.2.2
  have hs : 6 ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
  have hl : (n-3*roughCut n)+1 ≤ 2*n.sqrt := by omega
  have hl' : (((n-3*roughCut n)+1:ℕ):ℝ) ≤ 2*(n.sqrt:ℝ) := by exact_mod_cast hl
  have hp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have sq : ((n.sqrt:ℝ))^2 ≤ n := by exact_mod_cast (by simpa only [sq] using Nat.sqrt_le n)
  have num : ((((n-3*roughCut n)+1:ℕ):ℝ))^2 ≤ 4*n := by
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hl' 2]
  have tri : (((((n-3*roughCut n)+1:ℕ):ℝ))/(n:ℝ))^2 ≤ 4*rate n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left rate'.2.2 (by norm_num : (0:ℝ)≤4))
    rw [div_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hp]
    nlinarith [mul_le_mul_of_nonneg_right num hp.le]
  rw [mul_div_assoc]
  nlinarith

/-- In the Type II decomposition every degree between the small and rough
cutoffs has both its degree and its third-band gap at least floor(sqrt n). -/
theorem typeII_room {C : ℝ} (hC : 0≤C) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, smallPrimeCut n ≤ d → d ≤ roughCut n →
      n.sqrt ≤ d ∧ n.sqrt ≤ n-3*d := by
  filter_upwards [cutoff_geometry hC, small_cut_bounds, log_small] with n H cut hs
  intro d hlo hhi
  let u := scale n
  have hu : 2≤u := by dsimp [u];linarith [hs.1]
  have sq : ((n.sqrt:ℝ))^2 ≤ n := by exact_mod_cast (by simpa only [sq] using Nat.sqrt_le n)
  have root : (n.sqrt:ℝ) ≤ u^12 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [←pow_mul]
    simpa only [show (12:ℕ)*2=24 by decide,scale_pow,u] using sq
  have h4 : 2≤u^4 := hu.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1≤u) (by decide : (1:ℕ)≤4))
  have small : (n.sqrt:ℝ) ≤ smallPrimeCut n := by
    refine root.trans (le_trans ?_ cut.2.2.1)
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),show (16:ℕ)=12+4 by decide,pow_add]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  exact ⟨(show n.sqrt≤smallPrimeCut n by exact_mod_cast small).trans hlo, by
    have := H.2.2.2.2.2.2.2.1; omega⟩

/-- Exponential suppression of the finite Bonferroni remainder, after the
extra polynomial factors from prime normalization and the marked layer. -/
theorem depth_saving :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^12 ≤ 2^(depth n) := by
  filter_upwards [small_cut_bounds,log_small, eventually_ge_atTop 1] with n hcut H hn
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  let u := scale n
  have hu : 100 ≤ u := H.1
  have pu : 0 ≤ u := by linarith
  have h3 : u^3/2 ≤ (depth n:ℝ) := hcut.2.2.2.2.1
  have hlog : Real.log n ≤ u := H.2.2.2
  have h2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at this; linarith
  apply (Real.log_le_log_iff (pow_pos npos _) (by positivity)).mp
  rw [Real.log_pow, Real.log_pow]
  have large : 24*u ≤ u^3/2 := by
    nlinarith [mul_nonneg pu (by nlinarith [sq_nonneg (u-50)] : 0≤u^2-48)]
  norm_num only [Nat.cast_ofNat]
  have bound := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (depth n))
  linarith

end SuperPolyChar2.Part47f
