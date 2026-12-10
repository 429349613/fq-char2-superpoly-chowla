import SuperPolyChar2.Part32d2SuperPolyChowlaClosure
import SuperPolyChar2.Part34c1LiouvilleChowlaClosure
import SuperPolyChar2.Part35bMovingShiftWalshSuperPoly

/-!
# Critical logarithmic depth for the characteristic-two correlation bounds

Here `L` denotes the natural logarithm of the polynomial degree. The integer
depth simultaneously controls the inner exponential cost and the loss from
rounding the optimum. The second-order term is retained explicitly.
-/

namespace SuperPolyChar2.Part38

open Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2D Char2Chowla.Part30a
open SuperPolyChar2.Part35
open SuperPolyChar2.Part34

/-- Choose the largest dyadic depth with cost at most `L / log L`. -/
theorem exists_critical_depth {L a : ℝ} (ha : 1 ≤ a) (hlog : 1 ≤ Real.log L)
    (hL : 0 < L) (hsize : 2 ≤ L / (a * Real.log L)) :
    ∃ d : ℕ, 1 ≤ d ∧ a * (2 : ℝ) ^ d * Real.log L ≤ L ∧
      Real.log L - Real.log (Real.log L) - Real.log a - Real.log 2 ≤
        (d : ℝ) * Real.log 2 ∧ (d : ℝ) * Real.log 2 ≤ Real.log L := by
  have ha' : 0 < a := by linarith
  have hl : 0 < Real.log L := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let X := L / (a * Real.log L)
  have hX : 2 ≤ X := hsize
  have hXp : 0 < X := by linarith
  have hXp' : 1 ≤ X := by linarith
  let d := ⌊Real.log X / Real.log 2⌋₊
  have hd : 1 ≤ d := Nat.le_floor <| (one_le_div h2).mpr (Real.log_le_log (by norm_num) hX)
  have hu : (d : ℝ) * Real.log 2 ≤ Real.log X :=
    (le_div_iff₀ h2).mp (Nat.floor_le (div_nonneg (Real.log_nonneg hXp') h2.le))
  have hfloor : Real.log X / Real.log 2 < (d : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hdlo := (div_lt_iff₀ h2).mp hfloor
  have hcost : (2 : ℝ) ^ d ≤ X := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ))]
    rw [← Real.exp_log hXp]
    exact Real.exp_le_exp.mpr (by simpa only [mul_comm] using hu)
  have hlogX : Real.log X = Real.log L - (Real.log a + Real.log (Real.log L)) := by
    dsimp only [X]
    rw [Real.log_div hL.ne' (mul_pos ha' hl).ne', Real.log_mul ha'.ne' hl.ne']
  have hm := (le_div_iff₀ (mul_pos ha' hl)).mp hcost
  refine ⟨d, hd, by linarith only [hm], ?_, ?_⟩
  · linarith only [hdlo, hlogX]
  · linarith only [hu, hlogX, Real.log_nonneg ha, Real.log_nonneg hlog]

/-- Convert a numerator cost of size `2 L / log L` at the selected integer
depth into both explicit logarithmic orders of the exponent. -/
theorem critical_depth_decay {L a cost : ℝ} {d : ℕ}
    (hL : 0 < L) (hlog : 0 < Real.log L)
    (hcost : cost ≤ 2 * L / Real.log L)
    (hlo : Real.log L - Real.log (Real.log L) - Real.log a - Real.log 2 ≤
      (d : ℝ) * Real.log 2)
    (hhi : (d : ℝ) * Real.log 2 ≤ Real.log L) :
    (d : ℝ) * (cost - L) ≤
      (-L * Real.log L + L * Real.log (Real.log L) + (2 + Real.log a + Real.log 2) * L) /
        Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc := mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ (d : ℝ) * Real.log 2)
  have hx := mul_le_mul_of_nonneg_right hhi (by positivity : 0 ≤ 2 * L / Real.log L)
  have hcancel : Real.log L * (2 * L / Real.log L) = 2 * L := by
    field_simp [hlog.ne']
  have hlo' := mul_le_mul_of_nonneg_left hlo hL.le
  apply (le_div_iff₀ h2).2
  linarith only [hc, hx, hcancel, hlo']

/-- Root-exponential decay implies each fixed logarithmic rate, including the
critical coefficient with no second-order correction. -/
theorem loglog_decay_of_sqrt_decay {u : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    {N : ℕ} (hu : ∀ n ≥ N, |u n| ≤ Real.exp (-c * Real.sqrt (n : ℝ)))
    (a : ℝ) (ha : 0 < a) :
    ∃ N' : ℕ, ∀ n ≥ N', |u n| ≤ Real.exp (-a * Real.log n * Real.log (Real.log n)) := by
  refine ⟨max N (max 2 ⌈Real.exp (48 * a / c)⌉₊), fun n hn => ?_⟩
  have hN : N ≤ n := (le_max_left _ _).trans hn
  have h2n : 2 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hnpos : 0 < (n : ℝ) := by linarith
  let L := Real.log (n : ℝ)
  have hL : 0 < L := Real.log_pos hn'
  have hbig : 48 * a ≤ c * L := by
    have hceil : ⌈Real.exp (48 * a / c)⌉₊ ≤ n :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hnl : 48 * a / c ≤ L :=
      (Real.le_log_iff_exp_le hnpos).2 ((Nat.le_ceil _).trans (by exact_mod_cast hceil))
    linarith only [(div_le_iff₀ hc).mp hnl]
  have hexp := Real.pow_div_factorial_le_exp (L / 2) (by positivity) 3
  norm_num [Nat.factorial] at hexp
  have hsqrt : Real.sqrt (n : ℝ) = Real.exp (L / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnpos]
    congr 1
    dsimp only [L]
    ring
  have hlower := mul_le_mul_of_nonneg_right hbig (sq_nonneg L)
  have hcost := mul_le_mul_of_nonneg_left hexp hc.le
  have hshort := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hL) (show 0 ≤ a * L by positivity)
  apply (hu n hN).trans
  apply Real.exp_le_exp.mpr
  change -c * Real.sqrt (n : ℝ) ≤ -a * L * Real.log L
  rw [hsqrt]
  nlinarith only [hlower, hcost, hshort, mul_nonneg ha.le hL.le]

/-- Absorb the finite initial range when recording an eventual logarithmic
estimate with a multiplicative constant. -/
theorem global_loglog_decay_of_eventual {u : ℕ → ℝ} {a : ℝ} {N : ℕ}
    (hu : ∀ n ≥ N, |u n| ≤ Real.exp (-a * Real.log n * Real.log (Real.log n))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |u n| ≤ C * Real.exp (-a * Real.log n * Real.log (Real.log n)) := by
  let f (n : ℕ) := |u n| * Real.exp (a * Real.log n * Real.log (Real.log n))
  let C := 1 + ∑ n ∈ Finset.range N, f n
  have hfn : ∀ n, 0 ≤ f n := fun n => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hC : 1 ≤ C := by
    dsimp only [C]
    linarith [Finset.sum_nonneg (fun n (_ : n ∈ Finset.range N) => hfn n)]
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC, fun n => ?_⟩
  by_cases hN : N ≤ n
  · exact (hu n hN).trans (le_mul_of_one_le_left (Real.exp_pos _).le hC)
  · have hm : f n ≤ ∑ i ∈ Finset.range N, f i :=
      Finset.single_le_sum (fun i (_ : i ∈ Finset.range N) => hfn i)
        (Finset.mem_range.mpr (Nat.lt_of_not_ge hN))
    have h : f n ≤ C := by dsimp only [C]; linarith
    dsimp only [f] at h
    have he := mul_le_mul_of_nonneg_right h
      (Real.exp_pos (-a * Real.log n * Real.log (Real.log n))).le
    rwa [mul_assoc, ← Real.exp_add, show a * Real.log n * Real.log (Real.log n) +
      -a * Real.log n * Real.log (Real.log n) = 0 by ring, Real.exp_zero, mul_one] at he

/-- The explicit exponent at the critical integer depth, with the second
logarithmic order and the rounding loss displayed. -/
noncomputable def criticalExponent (a L : ℝ) : ℝ :=
  (-L * Real.log L + L * Real.log (Real.log L) + (2 + Real.log a + Real.log 2) * L) /
    Real.log 2

private structure CriticalSchedule (k n : ℕ) (budget : ℝ) where
  depth : ℕ
  epsilon : ℝ
  hdepth : 1 ≤ depth
  hpos : 0 < epsilon
  hsmall : epsilon ≤ 1 / 10
  h4096 : 4096 ≤ n
  hlog : 1 < Real.log (n : ℝ)
  hloglog : 2 ≤ Real.log (Real.log (n : ℝ))
  hbudget : budget ≤ Real.log (n : ℝ)
  h32 : 32 * (k : ℝ) * Real.log 2 / epsilon ≤ Real.log (n : ℝ)
  h8 : Real.log 8 / epsilon ≤ Real.log (n : ℝ)
  hdlog : (depth : ℝ) ≤ Real.log (n : ℝ)
  hpow : ((2 ^ depth : ℕ) : ℝ) ≤ epsilon * Real.log (n : ℝ) / (16 * (k : ℝ) * Real.log 2)
  hpoly : ∀ v : ℝ, v ≤ budget → ∀ m : ℕ, m ≤ 5 → ∀ x : ℝ, epsilon / 16 ≤ x →
    v * (Real.log (n : ℝ)) ^ m ≤ (n : ℝ) ^ x
  hmain : (n : ℝ) ^ (-(1 - epsilon) * (depth : ℝ)) ≤
    Real.exp (criticalExponent (16 * (k : ℝ) * Real.log 2) (Real.log n))
  htail : -2 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
    criticalExponent (16 * (k : ℝ) * Real.log 2) (Real.log n)

private theorem exists_critical_schedule {k : ℕ} (hk : 1 ≤ k) (budget : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, Nonempty (CriticalSchedule k n budget) := by
  let a := 16 * (k : ℝ) * Real.log 2
  let H := max 600 (max (2 * a) budget)
  refine ⟨max 4096 ⌈Real.exp (Real.exp H)⌉₊, fun n hn => ?_⟩
  let L := Real.log (n : ℝ)
  let U := Real.log L
  let ε := 1 / U
  have h4096 : 4096 ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hHH : H ≤ U := by
    have hc : ⌈Real.exp (Real.exp H)⌉₊ ≤ n := (le_max_right _ _).trans hn
    exact (Real.le_log_iff_exp_le hLpos).mpr <| (Real.le_log_iff_exp_le hnpos).mpr <|
      (Nat.le_ceil _).trans (by exact_mod_cast hc)
  have hU : 600 ≤ U := (le_max_left _ _).trans hHH
  have hUpos : 0 < U := by linarith
  have hbudget : budget ≤ U := (le_max_right _ _).trans ((le_max_right _ _).trans hHH)
  have h2a : 2 * a ≤ U := (le_max_left _ _).trans ((le_max_right _ _).trans hHH)
  have hL : 96 * U ^ 2 ≤ L := by
    have he := Real.pow_div_factorial_le_exp U hUpos.le 3
    norm_num [Nat.factorial] at he
    rw [show Real.exp U = L from Real.exp_log hLpos] at he
    nlinarith only [he, mul_nonneg (by linarith only [hU] : 0 ≤ U - 576) (sq_nonneg U)]
  have hUleL : U ≤ L := by
    nlinarith only [hU, hL, sq_nonneg (U - 1)]
  have hL1 : 1 < L := by linarith
  have hε : 0 < ε := one_div_pos.mpr hUpos
  have hε10 : ε ≤ 1 / 10 := by dsimp only [ε]; apply one_div_le_one_div_of_le (by norm_num); linarith
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have ha : 1 ≤ a := by
    dsimp only [a]
    nlinarith only [mul_le_mul hk' h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (Nat.cast_nonneg k)]
  have hap : 0 < a := by linarith
  have hscale : L ^ 6 ≤ (n : ℝ) ^ (ε / 16) := by
    calc L ^ 6 = Real.exp (6 * U) := by rw [show L ^ 6 = (Real.exp U) ^ 6 by rw [Real.exp_log hLpos], ← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (L * (ε / 16)) := by
        apply Real.exp_le_exp.mpr
        have heq : L * (ε / 16) = L / (16 * U) := by dsimp only [ε]; ring
        rw [heq, le_div_iff₀ (by positivity)]
        linarith only [hL]
      _ = (n : ℝ) ^ (ε / 16) := (Real.rpow_def_of_pos hnpos _).symm
  have hmono {x : ℝ} (hx : ε / 16 ≤ x) :
      (n : ℝ) ^ (ε / 16) ≤ (n : ℝ) ^ x :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hx
  have hsize' : 2 * a * U ≤ L := by
    nlinarith only [hL, mul_le_mul_of_nonneg_right h2a hUpos.le, sq_nonneg U]
  have hsize : 2 ≤ L / (a * Real.log L) := by
    apply (le_div_iff₀ (mul_pos hap hUpos)).2
    linarith only [hsize']
  obtain ⟨d, hd, hpow, hlo, hhi⟩ := exists_critical_depth ha (by linarith only [hU] : 1 ≤ U) hLpos hsize
  have hdn : (d : ℝ) ≤ L := by
    have hlow := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d : 0 ≤ (d : ℝ))
    nlinarith only [hlow, hhi, hL, hU, sq_nonneg (U - 1)]
  have hpow' : ((2 ^ d : ℕ) : ℝ) ≤ ε * L / a := by
    push_cast
    rw [show ε * L / a = L / (a * U) by dsimp only [ε]; ring]
    apply (le_div_iff₀ (mul_pos hap hUpos)).2
    linarith only [hpow]
  have h32 : 32 * (k : ℝ) * Real.log 2 / ε ≤ L := by
    rw [show 32 * (k : ℝ) * Real.log 2 / ε = 2 * a * U by dsimp only [a, ε]; field_simp; norm_num]
    exact hsize'
  have h8 : Real.log 8 / ε ≤ L := by
    rw [show Real.log 8 / ε = Real.log 8 * U by dsimp only [ε]; simp]
    have hlog8 : Real.log 8 ≤ 7 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
    nlinarith only [mul_le_mul_of_nonneg_right hlog8 hUpos.le, hL, hU, sq_nonneg (U - 1)]
  have hpoly (v : ℝ) (hv : v ≤ budget) (m : ℕ) (hm : m ≤ 5)
      (x : ℝ) (hx : ε / 16 ≤ x) : v * L ^ m ≤ (n : ℝ) ^ x := by
    calc v * L ^ m ≤ L * L ^ 5 :=
          mul_le_mul (hv.trans (hbudget.trans hUleL)) (pow_le_pow_right₀ hL1.le hm)
            (pow_nonneg hLpos.le _) hLpos.le
      _ = L ^ 6 := by ring
      _ ≤ (n : ℝ) ^ x := hscale.trans (hmono hx)
  have htail : -2 * L * U ≤ criticalExponent a L := by
    apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    have t1 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * L * U by positivity)
    have t2 := mul_nonneg hLpos.le (Real.log_nonneg (by linarith only [hU] : 1 ≤ U))
    have t3 := mul_nonneg (Real.log_nonneg ha) hLpos.le
    have t4 := mul_nonneg (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le hLpos.le
    linarith only [t1, t2, t3, t4, hLpos]
  refine ⟨⟨d, ε, hd, hε, hε10, h4096, hL1, by linarith only [hU], hbudget.trans hUleL,
    h32, h8, hdn, hpow', hpoly, ?_, htail⟩⟩
  rw [Real.rpow_def_of_pos hnpos]
  apply Real.exp_le_exp.mpr
  change L * (-(1 - ε) * (d : ℝ)) ≤ criticalExponent a L
  have hcost : ε * L ≤ 2 * L / U := by
    rw [show ε * L = L / U by dsimp only [ε]; ring]
    exact div_le_div_of_nonneg_right (by linarith only [hLpos]) hUpos.le
  calc L * (-(1 - ε) * (d : ℝ)) = (d : ℝ) * (ε * L - L) := by ring
    _ ≤ criticalExponent a L := critical_depth_decay hLpos hUpos hcost hlo hhi

/-- Uniform endpoint estimate for the full moving-shift Walsh family. The
starting degree depends only on the field and the number of shifts. -/
theorem uniform_walsh_critical_eventually {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {k : ℕ} (hk : 1 ≤ k) : ∃ N : ℕ, ∀ n ≥ N, ∀ h : Fin k → K[X],
    Function.Injective h → (∀ i, (h i).natDegree < n) → ∀ γ : K[X] →+ ZMod 2,
    |fullSpaceWalshCorrK K h n γ| ≤
      3 * Real.exp (criticalExponent (16 * (k : ℝ) * Real.log 2) (Real.log n)) := by
  let A : ℝ := 32 * (1 / Real.log 2 + 2) + 200 * (k : ℝ) + 500
  let B : ℝ := 64 * (k : ℝ) * (4 + 4 * (qK K : ℝ)) + 20000 * (1 / Real.log 2 + 2) + 1000
  let C : ℝ := 256 * Real.exp 9 * (k : ℝ) * (1 / Real.log 2 + 2) ^ 2 + 1000
  let D : ℝ := (2 : ℝ) ^ (24 * k + 12) + 13 * (k : ℝ) + 100
  let W := max (max A B) (max C D)
  obtain ⟨N, hN⟩ := exists_critical_schedule hk W
  refine ⟨N, fun n hn h hinj hh γ => ?_⟩
  obtain ⟨p⟩ := hN n hn
  have h4 := (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num : (0 : ℝ) < 4)
    (by norm_num : (4 : ℝ) ≤ 8)) p.hpos.le).trans p.h8
  have hp := uniform_walsh_at_depth hk p.hdepth h hinj hh γ p.hpos p.hsmall
    p.h4096 p.hlog p.h32 h4 p.hdlog p.hpow
    (p.hpoly A ((le_max_left _ _).trans (le_max_left _ _)) 2 (by decide) _ le_rfl)
    (p.hpoly B ((le_max_right _ _).trans (le_max_left _ _)) 2 (by decide) _ (by linarith only [p.hsmall]))
    (p.hpoly C ((le_max_left _ _).trans (le_max_right _ _)) 3 (by decide) _ (by linarith only [p.hpos]))
    (p.hpoly D ((le_max_right _ _).trans (le_max_right _ _)) 2 (by decide) _ (by linarith only [p.hsmall]))
  exact hp.trans (mul_le_mul_of_nonneg_left p.hmain (by norm_num))

/-- The untwisted fixed-shift instance of the critical estimate. -/
theorem chowla_critical_eventually {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {k : ℕ} (hk : 1 ≤ k) (h : Fin k → K[X]) (hinj : Function.Injective h) :
    ∃ N : ℕ, ∀ n ≥ N, |fullSpaceCorrK K h n| ≤
      3 * Real.exp (criticalExponent (16 * (k : ℝ) * Real.log 2) (Real.log n)) := by
  classical
  obtain ⟨N, hN⟩ := uniform_walsh_critical_eventually (K := K) hk
  let M := Finset.univ.sup (fun i => (h i).natDegree)
  refine ⟨max N (M + 1), fun n hn => ?_⟩
  have hdeg (i : Fin k) : (h i).natDegree < n := by
    have hm : (h i).natDegree ≤ M := Finset.le_sup (f := fun j => (h j).natDegree) (Finset.mem_univ i)
    have hm' := (le_max_right N (M + 1)).trans hn
    omega
  have hb := hN n ((le_max_left _ _).trans hn) h hinj hdeg 0
  simpa only [fullSpaceWalshCorrK, fullSpacePhaseCorrK, fullSpaceCorrK,
    AddMonoidHom.zero_apply, show Char2Chowla.Part1.signZ2 0 = 1 by decide, mul_one] using hb

/-- The same critical exponent for fixed Liouville correlations. The constant
also absorbs the sum over square divisors in the three-region estimate. -/
theorem liouville_critical_eventually {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {k : ℕ} (hk : 1 ≤ k) (h : Fin k → K[X]) (hinj : Function.Injective h) :
    ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ n ≥ N, |liouvilleFullSpaceCorrK K h n| ≤
      M * Real.exp (criticalExponent (16 * (k : ℝ) * Real.log 2) (Real.log n)) := by
  obtain ⟨S, hS, hsum⟩ := sum_pow_mul_half_pow_le k
  let H := shiftMaxPolyDegK h
  let b := pairOverlapBudgetK h
  let R : ℝ := 4 / Real.log 2 + 4
  let A : ℝ := 32 * (1 / Real.log 2 + 2) + 200 * (k : ℝ) + 20 * (H : ℝ) + 4 * R + 400
  let B : ℝ := 128 * (k : ℝ) * (4 + 4 * (qK K : ℝ) + 3 * R) + 40000 * (1 / Real.log 2 + 2) +
    64 * R + 8 * (k : ℝ) * R + 200
  let C : ℝ := 128 * Real.exp 11 * (k : ℝ) * (10 + (k : ℝ) + (H : ℝ)) *
    (1 / Real.log 2 + 2) ^ 2 * (R + 2) + 2000
  let D : ℝ := (2 : ℝ) ^ (24 * k + 12) + 25 * (k : ℝ) + 100
  let E : ℝ := (qK K : ℝ) ^ b * (R + (b + 2 : ℕ)) ^ k * S
  let M := 3 * (qK K : ℝ) ^ b * ((b + 1 : ℕ) : ℝ) ^ k * S + 2
  let W := max (16 * (H : ℝ) + 1000) (max (max A B) (max C D))
  have hq := qK_cast_pos (K := K)
  have hR : 0 < R := by dsimp only [R]; positivity
  obtain ⟨N, hN⟩ := exists_critical_schedule hk W
  obtain ⟨N', _, hN'⟩ := log_pow_le_rpow_of_ge_34 (C := E) (M := 2 * k) (α := 1)
    (by dsimp only [E]; positivity) one_pos
  refine ⟨M, by dsimp only [M]; positivity, max (max N N') (max 8192
    (max (H + 4) (4 * k * (Nat.log 2 k + 4) + 100))), fun n hn => ?_⟩
  have h1 := (le_max_left _ _).trans hn
  have h2 := (le_max_right _ _).trans hn
  obtain ⟨p⟩ := hN n ((le_max_left _ _).trans h1)
  have hE := hN' n ((le_max_right _ _).trans h1)
  rw [Real.rpow_one] at hE
  have hBud : max (max A B) (max C D) ≤ W := le_max_right _ _
  exact liouville_at_depth hk p.hdepth h hinj hS hsum p.hpos p.hsmall
    ((le_max_left _ _).trans h2)
    ((le_max_left _ _).trans ((le_max_right _ _).trans h2))
    ((le_max_right _ _).trans ((le_max_right _ _).trans h2))
    p.hlog p.hloglog p.h32 p.h8 ((le_max_left _ _).trans p.hbudget) p.hdlog p.hpow p.hmain p.htail
    (p.hpoly A ((le_max_left _ _).trans ((le_max_left _ _).trans hBud)) 2 (by decide) _ le_rfl)
    (p.hpoly B ((le_max_right _ _).trans ((le_max_left _ _).trans hBud)) 2 (by decide) _ (by linarith only [p.hsmall]))
    (p.hpoly C ((le_max_left _ _).trans ((le_max_right _ _).trans hBud)) 5 (by decide) _ (by linarith only [p.hpos]))
    (p.hpoly D ((le_max_right _ _).trans ((le_max_right _ _).trans hBud)) 2 (by decide) _ (by linarith only [p.hsmall]))
    hE

private theorem absorb_initial_degrees (E : ℕ → ℝ) (N : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ M ≤ C ∧ ∀ n < N, 1 ≤ C * Real.exp (E n) := by
  let C := M + ∑ j ∈ Finset.range N, Real.exp (-E j)
  have hsum := Finset.sum_nonneg (s := Finset.range N) (fun j _ => (Real.exp_pos (-E j)).le)
  have hm : M ≤ C := by dsimp only [C]; linarith
  refine ⟨C, hM.trans_le hm, hm, fun n hn => ?_⟩
  have hle : Real.exp (-E n) ≤ ∑ j ∈ Finset.range N, Real.exp (-E j) :=
    Finset.single_le_sum (fun j (_ : j ∈ Finset.range N) => (Real.exp_pos (-E j)).le)
      (Finset.mem_range.mpr hn)
  have hle' : Real.exp (-E n) ≤ C := by dsimp only [C]; linarith only [hle, hM]
  simpa only [← Real.exp_add, neg_add_cancel, Real.exp_zero] using
    mul_le_mul_of_nonneg_right hle' (Real.exp_pos (E n)).le

/-- Global critical Walsh estimate with a constant uniform in all admissible
moving shifts and in the additive character. -/
theorem uniform_walsh_critical_Fq {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {k : ℕ} (hk : 1 ≤ k) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ h : Fin k → K[X],
    Function.Injective h → (∀ i, (h i).natDegree < n) → ∀ γ : K[X] →+ ZMod 2,
    |fullSpaceWalshCorrK K h n γ| ≤
      C * Real.exp (criticalExponent (16 * (k : ℝ) * Real.log 2) (Real.log n)) := by
  let E (n : ℕ) := criticalExponent (16 * (k : ℝ) * Real.log 2) (Real.log n)
  obtain ⟨N, hN⟩ := uniform_walsh_critical_eventually (K := K) hk
  obtain ⟨C, hC, h3, hsmall⟩ := absorb_initial_degrees E N (by norm_num : (0 : ℝ) < 3)
  refine ⟨C, hC, fun n h hi hd γ => ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn h hi hd γ).trans (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
  · exact (abs_fullSpaceWalshCorrK_le_one h n γ).trans (hsmall n (Nat.lt_of_not_ge hn))

/-- Global critical bound for a fixed tuple of distinct Möbius shifts. -/
theorem chowla_critical_Fq {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {k : ℕ} (hk : 1 ≤ k) (h : Fin k → K[X]) (hinj : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |fullSpaceCorrK K h n| ≤
      C * Real.exp (criticalExponent (16 * (k : ℝ) * Real.log 2) (Real.log n)) := by
  let E (n : ℕ) := criticalExponent (16 * (k : ℝ) * Real.log 2) (Real.log n)
  obtain ⟨N, hN⟩ := chowla_critical_eventually hk h hinj
  obtain ⟨C, hC, h3, hsmall⟩ := absorb_initial_degrees E N (by norm_num : (0 : ℝ) < 3)
  refine ⟨C, hC, fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
  · exact (SuperPolyChar2.Part32d.abs_fullSpaceCorrK_le_one h n).trans (hsmall n (Nat.lt_of_not_ge hn))

/-- Global critical bound for a fixed tuple of distinct Liouville shifts. -/
theorem liouville_critical_Fq {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {k : ℕ} (hk : 1 ≤ k) (h : Fin k → K[X]) (hinj : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |liouvilleFullSpaceCorrK K h n| ≤
      C * Real.exp (criticalExponent (16 * (k : ℝ) * Real.log 2) (Real.log n)) := by
  let E (n : ℕ) := criticalExponent (16 * (k : ℝ) * Real.log 2) (Real.log n)
  obtain ⟨M, hM, N, hN⟩ := liouville_critical_eventually hk h hinj
  obtain ⟨C, hC, hMC, hsmall⟩ := absorb_initial_degrees E N hM
  refine ⟨C, hC, fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (mul_le_mul_of_nonneg_right hMC (Real.exp_pos _).le)
  · exact (abs_liouvilleFullSpaceCorrK_le_one h n).trans (hsmall n (Nat.lt_of_not_ge hn))

end SuperPolyChar2.Part38
