import SuperPolyChar2.Part50InfinityBridge

/-! Formal characteristic-two Artin–Schreier jets at a regular branch. -/

namespace Char2Chowla.Part56StepanovASJet

variable {K : Type*} [Field K] [CharP K 2]

theorem coeff_even_sq (f : PowerSeries K) (j : ℕ) :
    PowerSeries.coeff (2*j) (f^2) = (PowerSeries.coeff j f)^2 := by
  rw [sq, PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc₂
    (a := 2*j+1) (b := 2*j+1) f f (by omega) (by omega), ← sq]
  rw [← Polynomial.coe_pow, Polynomial.coeff_coe,
    Char2Chowla.Part27a1.coeff_sq_even_K, PowerSeries.coeff_trunc, ite_eq_left (by omega)]

theorem coeff_odd_sq (f : PowerSeries K) (j : ℕ) :
    PowerSeries.coeff (2*j+1) (f^2) = 0 := by
  rw [sq, PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc₂
    (a := 2*j+2) (b := 2*j+2) f f (by omega) (by omega), ← sq]
  rw [← Polynomial.coe_pow, Polynomial.coeff_coe]
  exact Char2Chowla.Part27a1.coeff_sq_odd_K (PowerSeries.trunc (2*j+2) f) j

/-- The constant term chooses a branch. All positive terms are forced. -/
noncomputable def jetCoeff (f : PowerSeries K) (y₀ : K) (n : ℕ) : K :=
  if n = 0 then y₀ else
  if n % 2 = 0 then PowerSeries.coeff n f + jetCoeff f y₀ (n / 2)^2
  else PowerSeries.coeff n f
termination_by n
decreasing_by omega

/-- Formal lift with specified constant term. -/
noncomputable def lift (f : PowerSeries K) (y₀ : K) : PowerSeries K :=
  PowerSeries.mk (jetCoeff f y₀)

omit [CharP K 2] in
@[simp] theorem coeff_lift (f : PowerSeries K) (y₀ : K) (n : ℕ) :
    PowerSeries.coeff n (lift f y₀) = jetCoeff f y₀ n :=
  PowerSeries.coeff_mk _ _

omit [CharP K 2] in
@[simp] theorem jetCoeff_zero (f : PowerSeries K) (y₀ : K) :
    jetCoeff f y₀ 0 = y₀ := by rw [jetCoeff]; simp

theorem lift_sq_add (f : PowerSeries K) (y₀ : K)
    (hy : y₀ ^ 2 + y₀ = PowerSeries.coeff 0 f) :
    (lift f y₀)^2 + lift f y₀ = f := by
  ext n
  rw [map_add]
  rcases n with _ | n
  · rw [show (0 : ℕ) = 2*0 by rfl, coeff_even_sq]
    simpa using hy
  · have hh : n.succ > 0 := Nat.succ_pos n
    by_cases he : n.succ % 2 = 0
    · have hn : n.succ = 2 * (n.succ/2) := by omega
      rw [show PowerSeries.coeff n.succ ((lift f y₀)^2) =
          (jetCoeff f y₀ (n.succ/2))^2 by
        simpa [← hn, coeff_lift] using coeff_even_sq (lift f y₀) (n.succ/2)]
      have hj : jetCoeff f y₀ n.succ =
          PowerSeries.coeff n.succ f + jetCoeff f y₀ (n.succ/2)^2 := by
        rw [jetCoeff, ite_eq_right (by omega), ite_eq_left he]
      rw [coeff_lift, hj, add_left_comm, ← two_mul, (show (2 : K) = 0 from CharP.cast_eq_zero K 2),
        zero_mul, add_zero]
    · have hn : n.succ = 2 * (n.succ/2) + 1 := by omega
      rw [show PowerSeries.coeff n.succ ((lift f y₀)^2) = 0 by
        rw [← coeff_odd_sq (lift f y₀) (n.succ/2), ← hn]]
      rw [zero_add, coeff_lift, jetCoeff, ite_eq_right (by omega), ite_eq_right he]

theorem lift_add_one_sq_add (f : PowerSeries K) (y₀ : K)
    (hy : y₀ ^ 2 + y₀ = PowerSeries.coeff 0 f) :
    (lift f y₀ + 1)^2 + (lift f y₀ + 1) = f := by
  have htwo : (2 : PowerSeries K) = 0 := by
    exact (map_ofNat (PowerSeries.C : K →+* PowerSeries K) 2).symm.trans
      (by rw [(show (2 : K) = 0 from CharP.cast_eq_zero K 2), map_zero])
  calc
    (lift f y₀ + 1)^2 + (lift f y₀ + 1) =
        (lift f y₀)^2 + lift f y₀ + 2 * (lift f y₀ + 1) := by ring
    _ = f := by rw [htwo, zero_mul, add_zero, lift_sq_add _ _ hy]

omit [CharP K 2] in
theorem jetCoeff_pos_independent (f : PowerSeries K) (y₀ y₁ : K)
    (n : ℕ) (hn : 0 < n) : jetCoeff f y₀ n = jetCoeff f y₁ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hne : n ≠ 0 := by omega
    by_cases he : n % 2 = 0
    · have hj (y : K) : jetCoeff f y n =
          PowerSeries.coeff n f + jetCoeff f y (n/2)^2 := by
        rw [jetCoeff, ite_eq_right hne, ite_eq_left he]
      rw [hj, hj, ih (n/2) (by omega) (by omega)]
    · have hj (y : K) : jetCoeff f y n = PowerSeries.coeff n f := by
        rw [jetCoeff, ite_eq_right hne, ite_eq_right he]
      rw [hj, hj]

omit [CharP K 2] in
/-- The conjugate solution is the lift at the other constant root. -/
theorem lift_branch_conjugate (f : PowerSeries K) (y₀ : K) :
    lift f (y₀+1) = lift f y₀ + 1 := by
  ext n
  rw [map_add, PowerSeries.coeff_one, coeff_lift, coeff_lift]
  by_cases hn : n = 0
  · subst n
    simp
  · rw [ite_eq_right hn, add_zero, jetCoeff_pos_independent f (y₀+1) y₀ n (by omega)]

end Char2Chowla.Part56StepanovASJet

#print axioms Char2Chowla.Part56StepanovASJet.lift_sq_add
#print axioms Char2Chowla.Part56StepanovASJet.lift_add_one_sq_add
#print axioms Char2Chowla.Part56StepanovASJet.lift_branch_conjugate
