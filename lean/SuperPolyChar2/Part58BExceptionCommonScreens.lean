import SuperPolyChar2.Part58BExceptionWronskian

/-! # Named exceptional screens on the common monic parameter layer -/
namespace SuperPolyChar2.Part58BExceptions
open Polynomial Finset
open Char2Chowla.Part27a1 Part58BExceptionWronskian
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The odd-coordinate polynomial is low only on the indicated fraction
of the common parameter layer. This filter includes the zero polynomial. -/
theorem odd_low_card {m t : ℕ} :
    ((layer K true m).filter (fun u => W 1 u ∈ degreeLT K t)).card ≤
      qK K ^ (t + (m - m/2)) := by
  rw [W_event_card (M:=(1:K[X])) monic_one
    (isUnit_one.squarefree) (by simp) true (fun y => y ∈ degreeLT K t)]
  simp only [natDegree_one,add_zero]
  rw [pow_add]
  apply Nat.mul_le_mul_right
  rw [←card_layer false t]
  apply card_le_card
  intro f hf
  exact mem_low.mpr (mem_filter.mp hf).2

/-- A single forced Wronskian value costs the whole odd-coordinate length,
even if no common parameter realizes it. -/
theorem zero_wronskian_card {m : ℕ} {d a₀ : K[X]} (dnz : d ≠ 0) :
    ((layer K true m).filter (fun u => W d (a₀+d*u) = 0)).card ≤
      qK K ^ (m-m/2) := by
  let A := (layer K true m).filter (fun u => W d (a₀+d*u)=0)
  change A.card ≤ _
  by_cases hA : A.Nonempty
  · obtain ⟨v,hv⟩ := hA
    have hsub : A ⊆ (layer K true m).filter (fun u => W 1 u = W 1 v) := by
      intro u hu
      obtain ⟨hm,h⟩ := mem_filter.mp hu
      have hv' := (mem_filter.mp hv).2
      rw [W_progression] at h hv'
      apply mem_filter.mpr
      refine ⟨hm,?_⟩
      simp only [W,one_mul]
      exact mul_left_cancel₀ dnz (add_left_cancel (h.trans hv'.symm))
    refine (card_le_card hsub).trans ?_
    simpa only [natDegree_one,add_zero] using
      W_fibre_le (M:=(1:K[X])) isUnit_one.squarefree m true (W 1 v)
  · rw [not_nonempty_iff_eq_empty.mp hA,card_empty]
    exact Nat.zero_le _


/-- At a prime coprime to the complementary factor d, the large-square
condition prescribes one congruence class of the odd coordinates of u. -/
theorem common_large_square_card {m : ℕ} (top : Bool) {P d a₀ : K[X]} (pm : P.Monic)
    (cop : IsCoprime P d) :
    ((layer K top m).filter (fun u => P^2 ∣ W d (a₀+d*u))).card ≤
      qK K ^ (m - min (2*P.natDegree) (m/2)) := by
  let A := (layer K top m).filter (fun u => P^2 ∣ W d (a₀+d*u))
  change A.card ≤ _
  by_cases hA : A.Nonempty
  · obtain ⟨v,hv⟩ := hA
    have hsub : A ⊆ (layer K top m).filter (fun u => P^2 ∣ W 1 u + (-W 1 v)) := by
      intro u hu
      obtain ⟨hum,h⟩ := mem_filter.mp hu
      have hv' := (mem_filter.mp hv).2
      rw [W_progression] at h hv'
      refine mem_filter.mpr ⟨hum,?_⟩
      apply (cop.pow_left (m:=2)).dvd_of_dvd_mul_left
      simp only [W,one_mul,←sub_eq_add_neg]
      rw [show d*(split1K u-split1K v) =
        (W d a₀+d*split1K u)-(W d a₀+d*split1K v) by ring]
      exact dvd_sub h hv'
    refine (card_le_card hsub).trans ?_
    simpa only [natDegree_pow, mul_comm P.natDegree 2, natDegree_one, add_zero] using
      W_residue_le (M:=(1:K[X])) monic_one isUnit_one.squarefree
        (by simp) (pm.pow 2) top (-W 1 v)
  · rw [not_nonempty_iff_eq_empty.mp hA,card_empty]
    exact Nat.zero_le _
end
end SuperPolyChar2.Part58BExceptions
#print axioms SuperPolyChar2.Part58BExceptions.odd_low_card
#print axioms SuperPolyChar2.Part58BExceptions.zero_wronskian_card


#print axioms SuperPolyChar2.Part58BExceptions.common_large_square_card
