import SuperPolyChar2.Part63GenericPowerTail
import SuperPolyChar2.Part63MovingReflection
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp

/-!
Moving-shift version of Part58WallPowers.  The same absolute bound, with
constant 2, works for the ordinary correlation and the one restricted by
the actual unit gate.  This is a finite prime-power estimate, not an
asymptotic estimate of the von Mangoldt correlation itself.
-/
namespace SuperPolyChar2.Part63.MovingPrimePower
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part46h1 Part53AdditiveVaughanArithmetic
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
variable {n : ℕ} {h : K[X]}
attribute [local instance] fintypeMonicDegK

def primeMass (n : ℕ) (F : K[X]) : ℝ := if Irreducible F then n else 0

def Lambda (F : K[X]) : ℝ := mangoldt F

/-- Ordered true pairs. The shift is arbitrary and need not be monic or squarefree. -/
def twins (n : ℕ) (h : K[X]) : Finset K[X] :=
  (monicIrredFinsetK K n).filter fun P => Irreducible (P + h)

def bracket (n : ℕ) (h : K[X]) (J : K[X] → Prop) (A B : K[X] → ℝ) : ℝ :=
  ∑ F ∈ monics K n, if J F then A F * B (F + h) else 0

theorem shift_mem (hd : h.degree < n) {F : K[X]} (hf : F ∈ monics K n) :
    F + h ∈ monics K n :=
  mem_monic_layer.mpr ((monicMovingShift hd) ⟨F, mem_monic_layer.mp hf⟩).property

theorem bracket_comm (hd : h.degree < n) {J : K[X] → Prop}
    (hinv : ∀ F, J (F + h) ↔ J F) (A B : K[X] → ℝ) :
    bracket n h J A B = bracket n h J B A := by
  have inv (F : K[X]) : F + h + h = F := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  unfold bracket
  refine sum_bij' (fun F _ => F + h) (fun F _ => F + h)
    (fun _ hf => shift_mem hd hf) (fun _ hf => shift_mem hd hf)
    (fun F _ => inv F) (fun F _ => inv F) ?_
  intro F _
  rw [inv, hinv]
  simp only [mul_comm]

omit [CharP K 2] in
theorem primeMass_bracket {J : K[X] → Prop}
    (hJ : ∀ P ∈ monicIrredFinsetK K n, J P) :
    bracket n h J (primeMass n) (primeMass n) = (n : ℝ)^2 * (twins n h).card := by
  have e : (monics K n).filter Irreducible = monicIrredFinsetK K n := rfl
  calc
    _ = ∑ _P ∈ twins n h, (n : ℝ) ^ 2 := by
      rw [twins, ← e, sum_filter, sum_filter, bracket]
      apply sum_congr rfl
      intro F hf
      by_cases hp : Irreducible F
      · have hj := hJ F (e ▸ mem_filter.mpr ⟨hf, hp⟩)
        by_cases hph : Irreducible (F + h) <;> simp [primeMass, hj, hp, hph, sq]
      · simp [primeMass, hp]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

omit [CharP K 2] in
theorem Lambda_bound (hn : 0 < n) {F : K[X]} (hf : F ∈ monics K n) :
    |Lambda F| ≤ n := by
  obtain ⟨fm, fd⟩ := mem_monic_layer.mp hf
  obtain ⟨lb, ub⟩ := Part52PrimeVaughan.primePowerWeight_bounds hn fm fd
  rw [Lambda, mangoldt, fd, abs_of_nonneg (by exact_mod_cast lb)]
  exact_mod_cast ub

/-- One orientation. The phase includes the actual gate, with no requirement
that its values off the monic layer be bounded. -/
theorem one_power_error (hn : 0 < n) (hd : h.degree < n) (J : K[X] → Prop)
    (A : K[X] → ℝ) (ha : ∀ F ∈ monics K n, |A F| ≤ n) :
    |bracket n h J Lambda A - bracket n h J (primeMass n) A| ≤
      (n : ℝ)^2 * (Real.sqrt (qK K))^n := by
  let phase (F : K[X]) :=
    if F ∈ monics K n ∧ J F then A (F + h) / (n : ℝ) else 0
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp (F) : |phase F| ≤ 1 := by
    unfold phase
    split
    · rename_i hf
      rw [abs_div, abs_of_pos np, div_le_iff₀ np, one_mul]
      exact ha _ (shift_mem hd hf.1)
    · simp
  have H := GenericPowerTail.additive_proper_prime_power_error phase hp hn
  have e₁ : (n : ℝ) * (∑ F ∈ monics K n, (mangoldt F : ℝ) * phase F) =
      bracket n h J Lambda A := by
    rw [mul_sum, bracket]
    apply sum_congr rfl
    intro F hf
    by_cases hj : J F
    · simp only [phase, ite_eq_left (And.intro hf hj), ite_eq_left hj, Lambda]
      field_simp
    · simp [phase, hj]
  have e₂ : (n : ℝ) * ((n : ℝ) * ∑ P ∈ monicIrredFinsetK K n, phase P) =
      bracket n h J (primeMass n) A := by
    have e : (monics K n).filter Irreducible = monicIrredFinsetK K n := rfl
    rw [← e, sum_filter, mul_sum, mul_sum, bracket]
    apply sum_congr rfl
    intro F hf
    by_cases hi : Irreducible F
    · by_cases hj : J F
      · simp only [phase, ite_eq_left (And.intro hf hj), ite_eq_left hj,
          ite_eq_left hi, primeMass]
        field_simp
      · simp [phase, hj, hi]
    · simp [primeMass, hi]
  rw [← e₁, ← e₂, ← mul_sub, abs_mul, abs_of_pos np, pow_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left H np.le

/-- Both orientations may use the same shift-invariant gate. -/
theorem proper_power_error_mask (hn : 0 < n) (hd : h.degree < n) {J : K[X] → Prop}
    (hinv : ∀ F, J (F + h) ↔ J F)
    (hJ : ∀ P ∈ monicIrredFinsetK K n, J P) :
    |bracket n h J Lambda Lambda - (n : ℝ)^2 * (twins n h).card| ≤
      2 * ((n : ℝ)^2 * (Real.sqrt (qK K))^n) := by
  have ha := one_power_error hn hd J Lambda (fun _ hf => Lambda_bound hn hf)
  have hb := one_power_error hn hd J (primeMass n) (by
    intro F _
    unfold primeMass
    split <;> simp)
  rw [bracket_comm hd hinv Lambda (primeMass n), primeMass_bracket hJ] at hb
  rw [two_mul]
  exact (abs_sub_le _ (bracket n h J (primeMass n) Lambda) _).trans (add_le_add ha hb)

/-- Proper-power error for every shift of degree less than n. -/
theorem proper_power_error (hn : 0 < n) (hd : h.degree < n) :
    |(∑ F ∈ monics K n, Lambda F * Lambda (F + h)) - (n : ℝ)^2 * (twins n h).card| ≤
      2 * ((n : ℝ)^2 * (Real.sqrt (qK K))^n) := by
  simpa only [bracket, ite_true] using
    proper_power_error_mask hn hd (J := fun _ => True) (fun _ => Iff.rfl) (fun _ _ => trivial)

omit [CharP K 2] in
theorem prime_is_unit (h0 : h ≠ 0) (hd : h.degree < n)
    {P : K[X]} (hp : P ∈ monicIrredFinsetK K n) : IsCoprime h P := by
  obtain ⟨pm, pi, pd⟩ := mem_monicIrredFinsetK_iff.mp hp
  apply IsCoprime.symm
  apply pi.coprime_iff_not_dvd.mpr
  intro hdiv
  have hle := degree_le_of_dvd hdiv h0
  rw [degree_eq_natDegree pm.ne_zero, pd] at hle
  exact hd.not_ge hle

/-- Correlation on the exact unit gate of the moving-target proof. -/
def gated (n : ℕ) (h : K[X]) : ℝ :=
  bracket n h (IsCoprime h) Lambda Lambda

theorem gated_proper_power_error (hn : 0 < n) (h0 : h ≠ 0) (hd : h.degree < n) :
    |gated n h - (n : ℝ)^2 * (twins n h).card| ≤
      2 * ((n : ℝ)^2 * (Real.sqrt (qK K))^n) :=
  proper_power_error_mask hn hd (J := IsCoprime h)
    (fun _ => shift_unit_self) (fun _ hp => prime_is_unit h0 hd hp)

omit [CharP K 2] in
theorem gated_as_sum (n : ℕ) (h : K[X]) :
    gated n h = ∑ F : MonicDegK K n, if IsCoprime h F.val then
      (mangoldt F.val : ℝ) * (mangoldt (F.val + h) : ℝ) else 0 := by
  rw [gated, bracket, monics, sum_image Subtype.val_injective.injOn]
  rfl

/-- A numerical error sequence independent of the target. -/
theorem power_bound_tendsto :
    Tendsto (fun n : ℕ => 2 * ((n : ℝ)^2 * (Real.sqrt (qK K))^n) / (qK K : ℝ)^n)
      atTop (𝓝 0) := by
  have qp := qK_cast_pos (K := K)
  have q2 := qK_cast_ge_two (K := K)
  have rr : Real.sqrt (qK K) / (qK K : ℝ) < 1 :=
    (div_lt_one qp).mpr ((Real.sqrt_lt' qp).mpr (by nlinarith))
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity) rr).const_mul 2
  rw [mul_zero] at lim
  apply lim.congr
  intro n
  rw [div_pow]
  ring

/-- Uniform in *all* nonzero degree-short targets and all normalizations
`s ≥ c > 0`, including a moving singular factor. The degree threshold is
chosen before the target and does not depend on it. -/
theorem uniform_gated_power_error {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h ≠ 0 → h.degree < n →
      ∀ s : ℝ, c ≤ s →
        dist (gated n h / ((qK K : ℝ)^n * s))
          ((n : ℝ)^2 * (twins n h).card / ((qK K : ℝ)^n * s)) < ε := by
  have small := (power_bound_tendsto (K := K)).eventually (gt_mem_nhds (mul_pos he hc))
  filter_upwards [eventually_gt_atTop (0 : ℕ), small] with n hn hb h h0 hd s hs
  have hq := pow_pos (qK_cast_pos (K := K)) n
  have sp := hc.trans_le hs
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (mul_pos hq sp),
    ← div_div, div_lt_iff₀ sp]
  exact (div_le_div_of_nonneg_right (gated_proper_power_error hn h0 hd) hq.le).trans_lt
    (hb.trans_le (mul_le_mul_of_nonneg_left hs he.le))

/-- The actual family of admissible moving targets. -/
def Admissible (n : ℕ) (h : K[X]) : Prop :=
  h ≠ 0 ∧ h.degree < n ∧ (qK K = 2 → X * (X + 1) ∣ h)

variable {s : ℕ → K[X] → ℝ} {c : ℝ}

/-- Conditional transfer only: the analytic asymptotic for the gated
Mangoldt correlation is a premise, not proved by removing proper powers. -/
theorem uniform_twins_of_gated (hc : 0 < c)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ h, Admissible n h → c ≤ s n h)
    (hmain : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ h, Admissible n h →
      dist (gated n h / ((qK K : ℝ)^n * s n h)) 1 < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ h, Admissible n h →
      dist ((n : ℝ)^2 * (twins n h).card / ((qK K : ℝ)^n * s n h)) 1 < ε := by
  intro ε he
  have hpow := uniform_gated_power_error (K := K) hc (half_pos he)
  filter_upwards [hs, hmain _ (half_pos he), hpow] with n hn hm hp h hadm
  have hdiff := hp h hadm.1 hadm.2.1 (s n h) (hn h hadm)
  rw [dist_comm] at hdiff
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add hdiff (hm h hadm)).trans_eq (add_halves ε))

/-- Under the same explicit analytic premises, the final quantifiers are
one threshold for the whole field, with both irreducibles monic of degree n. -/
theorem eventually_pairs_of_gated (hc : 0 < c)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ h, Admissible n h → c ≤ s n h)
    (hmain : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ h, Admissible n h →
      dist (gated n h / ((qK K : ℝ)^n * s n h)) 1 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ h : K[X], Admissible n h →
      ∃ P Q : K[X], P.Monic ∧ P.natDegree = n ∧ Irreducible P ∧
        Q.Monic ∧ Q.natDegree = n ∧ Irreducible Q ∧ P ≠ Q ∧ Q = P + h ∧ P + Q = h := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (uniform_twins_of_gated hc hs hmain 1 (by norm_num))
  refine ⟨N, fun n hn h hadm => ?_⟩
  have hne : (twins n h).Nonempty := by
    by_contra hempty
    have hh := hN n hn h hadm
    rw [not_nonempty_iff_eq_empty.mp hempty, card_empty, Nat.cast_zero, mul_zero,
      zero_div, Real.dist_eq] at hh
    norm_num at hh
  obtain ⟨P, hp⟩ := hne
  obtain ⟨hp, hph⟩ := mem_filter.mp hp
  obtain ⟨pm, pi, pd⟩ := mem_monicIrredFinsetK_iff.mp hp
  obtain ⟨qm, qd⟩ := mem_monic_layer.mp
    (shift_mem hadm.2.1 (mem_monic_layer.mpr ⟨pm, pd⟩))
  refine ⟨P, P + h, pm, pd, pi, qm, qd, hph, ?_, rfl, ?_⟩
  · intro heq
    exact hadm.1 (add_left_cancel (show P + h = P + 0 by rw [add_zero, ← heq]))
  · rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

end
end SuperPolyChar2.Part63.MovingPrimePower
