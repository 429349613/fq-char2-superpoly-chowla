import SuperPolyChar2.Part62Kernel
import SuperPolyChar2.Part62InvComplete
import SuperPolyChar2.Part62InvFourier

/-! # Completion of an inverse phase on a monic binary layer

Fourier inversion is taken on the entire residue ring. The inverse
variable is summed only on the unit group, so the identity remains
valid at nonreduced moduli and for nonunit phase numerators.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter Part46f Part54CBinaryFourier Part56KloostermanCRT
open scoped Classical Topology
noncomputable section

private theorem inv_fourier_row {M : Pol} [Fintype (AdjoinRoot M)]
    [Fintype (AdjoinRoot M)ˣ] (hm : M.Monic) (hp : 0 < M.natDegree) (C x : Pol) :
    (∑ k : AdjoinRoot M, phaseR (k*AdjoinRoot.mk M x) *
      complete phaseR k (AdjoinRoot.mk M C)) =
    (Fintype.card (AdjoinRoot M) : ℝ) * if IsCoprime x M then invSign M C x else 0 := by
  have combine (k : AdjoinRoot M) (v : (AdjoinRoot M)ˣ) :
      phaseR (k*AdjoinRoot.mk M x) *
        phaseR (k*(v:AdjoinRoot M) + AdjoinRoot.mk M C*(↑v⁻¹:AdjoinRoot M)) =
      phaseR (k*(AdjoinRoot.mk M x + (v:AdjoinRoot M))) *
        phaseR (AdjoinRoot.mk M C*(↑v⁻¹:AdjoinRoot M)) := by
    rw [mul_add, phaseR_add hm, phaseR_add hm, mul_assoc]
  have hxx : AdjoinRoot.mk M x + AdjoinRoot.mk M x = 0 := by
    rw [←map_add, CharTwo.add_self_eq_zero, map_zero]
  have eq (v : (AdjoinRoot M)ˣ) :
      AdjoinRoot.mk M x + (v:AdjoinRoot M) = 0 ↔ (v:AdjoinRoot M) = AdjoinRoot.mk M x := by
    exact ⟨fun e => add_left_cancel (e.trans hxx.symm), fun e => by rw [e,hxx]⟩
  unfold complete
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [combine, ←sum_mul, phaseR_orth hm hp, eq]
  by_cases hx : IsCoprime x M
  · obtain ⟨v,hv⟩ := (Part46l4.unit_mk_iff M x).mpr hx
    have one : (v:AdjoinRoot M) * AdjoinRoot.mk M (modInv x M) = 1 := by
      rw [hv, modInv_mk hm hx]
    rw [ite_eq_left hx, sum_eq_single v]
    · rw [ite_eq_left hv, Units.inv_eq_of_mul_eq_one_right one, invSign, map_mul]
    · intro w _ hw
      rw [ite_eq_right (show ¬ (w:AdjoinRoot M) = AdjoinRoot.mk M x from
        fun e => hw (Units.ext (e.trans hv.symm))), zero_mul]
    · simp
  · rw [ite_eq_right hx, mul_zero]
    refine sum_eq_zero fun v _ => ?_
    have ne : (v:AdjoinRoot M) ≠ AdjoinRoot.mk M x := by
      intro e
      exact hx ((Part46l4.unit_mk_iff M x).mp ⟨v,e⟩)
    rw [ite_eq_right ne, zero_mul]

/-- Exact completion with no restriction on the length relative to the
modulus. Both sides use unnormalized sums. -/
theorem inverse_box_completion {M : Pol} [Fintype (AdjoinRoot M)]
    [Fintype (AdjoinRoot M)ˣ] (hm : M.Monic) (hp : 0 < M.natDegree) (C : Pol) (u : ℕ) :
    (∑ k : AdjoinRoot M, (∑ x ∈ monics K u, phaseR (k*AdjoinRoot.mk M x)) *
      complete phaseR k (AdjoinRoot.mk M C)) =
    (Fintype.card (AdjoinRoot M) : ℝ) *
      ∑ x ∈ monics K u, if IsCoprime x M then invSign M C x else 0 := by
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [inv_fourier_row hm hp, ←mul_sum]

/-- Uniform saving on the inverse phase, allowing an arbitrary numerator
with small common divisor and a modulus of small squarefull degree. -/
theorem inverse_box_bound :
    ∀ᶠ n : ℕ in atTop, ∀ (M C : Pol) (u : ℕ), M.Monic →
      48*n ≤ 100*M.natDegree → 100*M.natDegree ≤ 52*n →
      20*Part59.rho M ≤ n → 100*(gcd C M).natDegree ≤ n → u ≤ 52*n/100 →
      |∑ x ∈ monics K u, if IsCoprime x M then invSign M C x else 0| ≤ (2:ℝ)^(n/3) := by
  filter_upwards [inverse_complete_budget, eventually_ge_atTop 1] with n hbudget hn
  intro M C u hm hlo hhi hr hg hu
  have hp : 0 < M.natDegree := by omega
  let _ : Fintype (AdjoinRoot M) := Part46l4.residueFintype hm
  let _ : Fintype (AdjoinRoot M)ˣ := Fintype.ofFinite _
  let w (k : AdjoinRoot M) := ∑ x ∈ monics K u, phaseR (k*AdjoinRoot.mk M x)
  let S (k : AdjoinRoot M) := complete phaseR k (AdjoinRoot.mk M C)
  let B := (2:ℝ)^(n/3)
  let L := (2:ℝ)^(u-M.natDegree)
  let R : ℝ := Fintype.card (AdjoinRoot M)
  let T := ∑ x ∈ monics K u, if IsCoprime x M then invSign M C x else 0
  have Rpos : 0 < R := by
    unfold R
    exact_mod_cast (Fintype.card_pos (α:=AdjoinRoot M))
  have Lpos : 0 < L := by unfold L; positivity
  have complete_eq : (∑ k : AdjoinRoot M, w k * S k) = R*T :=
    inverse_box_completion hm hp C u
  have mass : (∑ k : AdjoinRoot M, |w k|) ≤ R*L := inverse_fourier_mass hm hp u
  have h (k : AdjoinRoot M) : L * |S k| ≤ B := hbudget M C u hm hlo hhi hr hg hu k
  change |T| ≤ B
  apply le_of_mul_le_mul_left _ (mul_pos Rpos Lpos)
  calc
    R*L*|T| = L*|R*T| := by rw [abs_mul, abs_of_pos Rpos, ←mul_assoc, mul_comm L]
    _ = L*|∑ k : AdjoinRoot M, w k * S k| := by rw [complete_eq]
    _ ≤ L * ∑ k : AdjoinRoot M, |w k * S k| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) Lpos.le
    _ ≤ ∑ k : AdjoinRoot M, |w k| * B := by
      rw [mul_sum]
      apply sum_le_sum
      intro k _
      rw [abs_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h k) (abs_nonneg _)
    _ = (∑ k : AdjoinRoot M, |w k|) * B := (sum_mul ..).symm
    _ ≤ R*L*B := mul_le_mul_of_nonneg_right mass (by unfold B; positivity)

end
end SuperPolyChar2.Part62
