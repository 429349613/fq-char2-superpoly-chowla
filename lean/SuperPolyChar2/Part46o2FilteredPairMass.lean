import SuperPolyChar2.Part46oRoughPrimeComparison
import SuperPolyChar2.Part46k2SemiprimeEuler

/-! # Summing the local squarefree test over the semiprime degree band -/

namespace SuperPolyChar2.Part46o2

open Finset Polynomial Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part46o Part46k Part46k2
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private theorem count_in_layer {A B : ℕ} (ha : 0<A) (hb : 0<B) (p : K[X]→Prop) :
    (((monicIrredFinsetK K B ×ˢ monicIrredFinsetK K A).filter (fun b => p (b.1*b.2))).card:ℝ) =
      semiprimeMass K A B (fun R P => p (R*P)) * ((Iq K B:ℝ) * Iq K A) := by
  classical
  have ip {d : ℕ} (hd : 0<d) : (0:ℝ) < Iq K d := by
    have low := Iq_lower_bound (K:=K) hd
    have hp : 0 < qK K^d := pow_pos (by exact Fintype.card_pos) _
    exact_mod_cast (by by_contra! he; have := Nat.eq_zero_of_le_zero he; simp_all :
      0 < Iq K d)
  have hc := ip ha
  have hc' := ip hb
  have counts : (((monicIrredFinsetK K B ×ˢ monicIrredFinsetK K A).filter
      (fun b => p (b.1*b.2))).card : ℕ) =
      ∑ R ∈ monicIrredFinsetK K B, ((monicIrredFinsetK K A).filter fun P => p (R*P)).card := by
    simp only [Finset.card_filter, Finset.sum_product]
  rw [counts]
  unfold semiprimeMass primeMass
  simp only [Nat.cast_sum, ←Finset.sum_div]
  field_simp

/-- A single fixed finite set of local square exclusions controls every
degree split in the band once the smaller degree is large enough. -/
theorem marked_pairs_eventually (h : K[X]) (ap : ∀ a : K[X], FixedPrimeAP K a)
    {δ : ℝ} (hδ : 0<δ) :
    ∃ Z : ℕ, ∀ n z : ℕ, Z ≤ z → 2*z ≤ n →
      (markedPairs K n z (fun F => Squarefree (F+h)) : ℝ) ≤
        (squarefreeConstant K h + δ) *
          ∑ d ∈ Icc z (n/2), (Iq K d:ℝ)*Iq K (n-d) := by
  classical
  obtain ⟨N,hN⟩ := semiprime_squarefree_euler_upper h ap hδ
  refine ⟨N+1,fun n z hZ hn => ?_⟩
  unfold markedPairs
  rw [Nat.cast_sum,Finset.mul_sum]
  apply sum_le_sum
  intro d hd
  obtain ⟨lo,hi⟩ := mem_Icc.mp hd
  rw [count_in_layer (K:=K) (by omega : 0<n-d) (by omega : 0<d) (fun F => Squarefree (F+h))]
  have h₀ := hN (n-d) d (by omega) (by omega)
  exact mul_le_mul_of_nonneg_right h₀ (by positivity)

end SuperPolyChar2.Part46o2
