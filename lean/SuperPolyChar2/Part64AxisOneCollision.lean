import SuperPolyChar2.Part64AxisOneOffDiagonal
import SuperPolyChar2.Part63CompactAxisCollision

/-!
# True unequal Q overlap at a shared Orientation 1 derivative row

The `Q_1 v_0 - Q_0 v_1` determinant is unchanged by the coordinate
rebasing: both extra terms are `sQ_0 Q_1 axisD π (X^(a+1))`.
The original determinant is known nonzero on true support (modulo Q₀).
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Part32a Part63
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {π s Q h M Z : K[X]} {J r k a l t : ℕ} {ρ : Fin J → ℕ}
  {β : K[X] → ℂ} {tag : K[X] → K[X] → ℂ}

theorem axisOne_rebased_det (s Q₀ Q₁ h M π : K[X]) (a : ℕ) :
    Q₁*axisD (π*Q₀) (axisOneRebasedOffset s Q₀ h M a) -
      Q₀*axisD (π*Q₁) (axisOneRebasedOffset s Q₁ h M a) =
      compactAxisSignedDet s Q₀ Q₁ h M π := by
  have hc (Q : K[X]) :
      axisD (π*Q) (axisOneRebasedOffset s Q h M a) =
        axisD (π*Q) (compactAxisLift (s^2*Q) h M).2-s*Q*axisD π (X^(a+1)) := by
    have he := axisOne_conductor_rebase π s Q (compactAxisLift (s^2*Q) h M).2 0 (X^(a+1))
    simp only [longConductor,zero_add,mul_zero] at he
    exact eq_sub_of_add_eq (by rw [add_comm]; exact he)
  rw [hc,hc]
  unfold compactAxisSignedDet compactAxisSignedE
  ring

theorem axisOne_signed_degree {Q : K[X]}
    (hM : IsMonicOfDegree M l) (hs : s.Monic)
    (hπ : IsMonicOfDegree π r) (hi : Irreducible π) (hQ : IsMonicOfDegree Q t)
    (hn : compactSignedQ ρ β tag s Q h M Z π ≠ 0)
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+1))
    (hk : r+a = 2*k) (U : MonicDegK K k) :
    IsMonicOfDegree (longConductor π s Q (axisOneRebasedOffset s Q h M a) U.val)
      (s.natDegree+t+k) := by
  have hc := (compact_signed_support hi hn).2.1
  have hh' : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1) := by rwa [hQ.natDegree_eq]
  have he := (axisOne_rebased_lift hs hQ.monic hM hc hh').2
  rw [← hQ.natDegree_eq]
  exact compact_axis_conductor_degree (a:=a+1) hs hQ.monic hπ U (by omega) he

theorem axisOne_signed_det_degree {Q₀ Q₁ : K[X]}
    (hM : IsMonicOfDegree M l) (hs : s.Monic)
    (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (h₀ : IsMonicOfDegree Q₀ t) (h₁ : IsMonicOfDegree Q₁ t)
    (hn₀ : compactSignedQ ρ β tag s Q₀ h M Z π ≠ 0)
    (hn₁ : compactSignedQ ρ β tag s Q₁ h M Z π ≠ 0)
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+1))
    (hk : r+a = 2*k) :
    (compactAxisSignedDet s Q₀ Q₁ h M π).natDegree ≤ t+(s.natDegree+t+k) := by
  let U : MonicDegK K k := ⟨X^k,monic_X_pow k,natDegree_X_pow k⟩
  have hc₀ := axisOne_signed_degree hM hs hπ hi h₀ hn₀ hh hk U
  have hc₁ := axisOne_signed_degree hM hs hπ hi h₁ hn₁ hh hk U
  have he : compactAxisSignedDet s Q₀ Q₁ h M π =
      Q₁ * longConductor π s Q₀ (axisOneRebasedOffset s Q₀ h M a) U.val -
        Q₀ * longConductor π s Q₁ (axisOneRebasedOffset s Q₁ h M a) U.val := by
    rw [← axisOne_rebased_det (a:=a)]
    unfold longConductor
    ring
  rw [he]
  refine (natDegree_sub_le _ _).trans ?_
  rw [h₁.monic.natDegree_mul hc₀.monic,h₀.monic.natDegree_mul hc₁.monic,
    h₁.natDegree_eq,h₀.natDegree_eq,hc₀.natDegree_eq,hc₁.natDegree_eq,max_self]

/-- Uniform U values on which a permitted first-row witness of degree j
also divides the second conductor. -/
def axisOneSignedCollision (s Q₀ Q₁ h M π : K[X]) (a j k : ℕ) : Finset (MonicDegK K k) :=
  univ.filter fun U => ∃ P ∈ monicIrredFinsetK K j, ¬ P ∣ s^2*Q₀ ∧
    P ∣ longConductor π s Q₀ (axisOneRebasedOffset s Q₀ h M a) U.val ∧
    P ∣ longConductor π s Q₁ (axisOneRebasedOffset s Q₁ h M a) U.val

/-- One q^(-j) saving per candidate with the exact degree budget.
The count concerns all U. The support test at one Z is needed only to
certify that D, π and h are genuinely permitted in the two rows. -/
theorem axisOne_signed_collision_bound {Q₀ Q₁ : K[X]} {j : ℕ}
    (hM : IsMonicOfDegree M l) (hs : s.Monic)
    (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (h₀ : IsMonicOfDegree Q₀ t) (h₁ : IsMonicOfDegree Q₁ t)
    (hne : Q₀ ≠ Q₁)
    (hn₀ : compactSignedQ ρ β tag s Q₀ h M Z π ≠ 0)
    (hn₁ : compactSignedQ ρ β tag s Q₁ h M Z π ≠ 0)
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+1))
    (hk : r+a = 2*k) (hj : 0 < j) (hj' : j ≤ k) :
    (axisOneSignedCollision s Q₀ Q₁ h M π a j k).card ≤
      (t+(s.natDegree+t+k))/j * qK K^(k-j) := by
  let Δ := compactAxisSignedDet s Q₀ Q₁ h M π
  let R := ((monicIrredFinsetK K j).filter (fun P => P ∣ Δ)).filter
    (fun P => ¬ P ∣ s^2*Q₀)
  let T := fun P : K[X] => (univ : Finset (MonicDegK K k)).filter fun U =>
    P ∣ longConductor π s Q₀ (axisOneRebasedOffset s Q₀ h M a) U.val
  have hΔ : Δ ≠ 0 := compact_signed_det_ne hM.monic hi h₀ h₁ hne hn₀
  have hdeg : Δ.natDegree ≤ t+(s.natDegree+t+k) :=
    axisOne_signed_det_degree hM hs hπ hi h₀ h₁ hn₀ hn₁ hh hk
  have hR : R.card ≤ (t+(s.natDegree+t+k))/j :=
    (card_filter_le _ _).trans ((Part33a.card_irred_dvd_le hΔ hj).trans
      (Nat.div_le_div_right hdeg))
  have hT (P) (hP : P ∈ R) : (T P).card = qK K^(k-j) := by
    obtain ⟨hπP,hnot⟩ := mem_filter.mp hP
    obtain ⟨hm,hd,hp⟩ := mem_monicIrredFinsetK.mp (mem_filter.mp hπP).1
    have hcop : IsCoprime (s*Q₀) P := by
      apply IsCoprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      intro hbad
      apply hnot
      rw [sq,mul_assoc]
      exact dvd_mul_of_dvd_right hbad _
    unfold T longConductor
    rw [Part33a.card_monicDegK_ap_dvd hm hcop (hd.le.trans hj'),hd]
  have hsub : axisOneSignedCollision s Q₀ Q₁ h M π a j k ⊆ R.biUnion T := by
    intro U hU
    obtain ⟨P,hP,hd,hu,hv⟩ := (mem_filter.mp hU).2
    have hp : P ∣ Δ := by
      unfold Δ
      rw [← axisOne_rebased_det (a:=a)]
      exact longConductor_shared_dvd hu hv
    exact mem_biUnion.mpr ⟨P,mem_filter.mpr ⟨mem_filter.mpr ⟨hP,hp⟩,hd⟩,
      mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl hT,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hR


end
end SuperPolyChar2.Part64
