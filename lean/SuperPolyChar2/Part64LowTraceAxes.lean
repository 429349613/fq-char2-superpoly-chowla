import SuperPolyChar2.Part64TracePrime
import SuperPolyChar2.Part64LowEvenConductor
import SuperPolyChar2.Part63MovingWitnessExclusion

/-! The P5 density includes the finite exclusions for the *actual*
trace-restricted axis pool. The two later marked witness pools still
exclude only primes dividing DM. -/
namespace SuperPolyChar2.Part64

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part63
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [Fintype K]

def goldbachLowAxes (r : ℕ) (Q b F : K[X]) : Finset K[X] :=
  (allowedTracePrimes K r (lowForbiddenTrace Q b)).filter (fun π => ¬ π ∣ F)

theorem goldbachLow_trace_prime_stats {π : K[X]} {r : ℕ} {t : K}
    (hp : π ∈ allowedTracePrimes K r t) :
    π.IsMonicOfDegree r ∧ Irreducible π ∧ coeffTrace π ≠ t := by
  obtain ⟨hp,ht⟩ := mem_filter.mp hp
  obtain ⟨hm,hd,hi⟩ := mem_monicIrredFinsetK.mp hp
  exact ⟨⟨hd,hm⟩,hi,ht⟩

theorem goldbachLow_axes_stats {π Q b F : K[X]} {r : ℕ}
    (hp : π ∈ goldbachLowAxes r Q b F) :
    π.IsMonicOfDegree r ∧ Irreducible π ∧ ¬ π ∣ F ∧ coeffTrace π ≠ lowForbiddenTrace Q b := by
  obtain ⟨h,hn⟩ := mem_filter.mp hp
  obtain ⟨hm,hi,ht⟩ := goldbachLow_trace_prime_stats h
  exact ⟨hm,hi,hn,ht⟩

/-- The P5 lower bound with the DMH exclusion actually applied, using
the stronger 3/8 trace count. This has no small-r claim. -/
theorem goldbachLow_axes_lower {r : ℕ} (hr : 7 ≤ r) {Q b F : K[X]} (hF : F ≠ 0)
    (hsize : 8*F.natDegree ≤ qK K^r) :
    (goldbachLowAxes r Q b F).Nonempty ∧ qK K^r ≤ 4*(r*(goldbachLowAxes r Q b F).card) := by
  let A := allowedTracePrimes K r (lowForbiddenTrace Q b)
  let B := A.filter (fun P => P ∣ F)
  let G := goldbachLowAxes r Q b F
  have hCount := (div_le_iff₀ (show 0 < 8*(r:ℝ) by exact_mod_cast (show 0 < 8*r by omega))).mp
    (trace_prime_lower_strong (K:=K) hr (lowForbiddenTrace Q b))
  change 3*(qK K:ℝ)^r ≤ (A.card:ℝ)*(8*(r:ℝ)) at hCount
  have hAn : 3*qK K^r ≤ 8*(r*A.card) := by
    exact_mod_cast (hCount.trans_eq (by ring : (A.card:ℝ)*(8*(r:ℝ))=8*((r:ℝ)*A.card)))
  have hB : r*B.card ≤ F.natDegree := by
    rw [Nat.mul_comm]
    exact witnessDivisorDegreeBudget A F r hF (fun P hP =>
      let h := goldbachLow_trace_prime_stats hP
      ⟨h.1.monic,h.2.1,h.1.natDegree_eq⟩)
  have hSplit : r*B.card+r*G.card = r*A.card := by
    rw [←Nat.mul_add]
    exact congrArg (r*·) (card_filter_add_card_filter_not (fun P => P ∣ F) (s:=A))
  have hG : qK K^r ≤ 4*(r*G.card) := by omega
  refine ⟨?_,hG⟩
  apply card_pos.mp
  have hq : 0 < qK K^r := pow_pos Fintype.card_pos _
  by_contra! hnot
  change G.card ≤ 0 at hnot
  have hz : G.card=0 := Nat.eq_zero_of_le_zero hnot
  rw [hz,mul_zero,mul_zero] at hG
  omega

end
end SuperPolyChar2.Part64
