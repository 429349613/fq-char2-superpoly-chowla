import SuperPolyChar2.Part63CompactAxisBlocks

/-!
# Shared witnesses for two distinct signed Q rows

The nonzero determinant is obtained directly from the actual axis
mask: reducing modulo Q₀ already forces Q₀ | Q₁ in the degenerate
case. The lift in row one need not have any special relation to the
lift in row zero. The estimate is on the *whole* uniform U layer,
not on a layer conditioned by the witness count.
-/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Part32a
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {π s Q h M Z : K[X]} {J r k a l t : ℕ} {ρ : Fin J → ℕ}
  {β : K[X] → ℂ} {tag : K[X] → K[X] → ℂ}

def compactAxisSignedE (s Q h M : K[X]) : K[X] :=
  (compactAxisLift (s^2*Q) h M).2

def compactAxisSignedDet (s Q₀ Q₁ h M π : K[X]) : K[X] :=
  Q₁ * axisD (π*Q₀) (compactAxisSignedE s Q₀ h M) -
    Q₀ * axisD (π*Q₁) (compactAxisSignedE s Q₁ h M)

theorem compact_signed_support (hπ : Irreducible π)
    (hn : compactSignedQ ρ β tag s Q h M Z π ≠ 0) :
    Squarefree Q ∧ IsCoprime (s^2*Q) M ∧ IsCoprime (s^2*Q*M) h ∧
    IsCoprime Q π ∧ ¬ π ∣ s^2*Q ∧ ¬ π ∣ (s^2*Q*Z+compactAxisSignedE s Q h M) ∧ ¬ π ∣ h := by
  unfold compactSignedQ at hn
  dsimp only at hn
  split at hn
  · rename_i hu
    have hnd : ¬ π ∣ s^2*Q*(s^2*Q*Z+compactAxisSignedE s Q h M)*h := by
      intro hd
      unfold compactAxisSignedE at hd
      rw [ite_eq_left hd,mul_zero,zero_div] at hn
      exact hn rfl
    have hd : ¬ π ∣ s^2*Q := fun ht => hnd
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht _) _)
    have hc : IsCoprime Q π :=
      (hπ.coprime_iff_not_dvd.mpr (fun ht => hd (dvd_mul_of_dvd_right ht _))).symm
    exact ⟨hu.1,hu.2.1,hu.2.2,hc,hd,
      fun ht => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht _) _),
      fun ht => hnd (dvd_mul_of_dvd_right ht _)⟩
  · exact False.elim (hn rfl)

/-- The first row alone provides a unit modulo Q₀. -/
theorem compact_signed_det_ne {Q₀ Q₁ : K[X]} (hM : M.Monic)
    (hπ : Irreducible π) (h₀ : IsMonicOfDegree Q₀ t) (h₁ : IsMonicOfDegree Q₁ t)
    (hne : Q₀ ≠ Q₁) (hn : compactSignedQ ρ β tag s Q₀ h M Z π ≠ 0) :
    compactAxisSignedDet s Q₀ Q₁ h M π ≠ 0 := by
  obtain ⟨hsq,hc,hd,hp,_⟩ := compact_signed_support hπ hn
  have hl : M*compactAxisSignedE s Q₀ h M =
      s^2*Q₀*(compactAxisLift (s^2*Q₀) h M).1 + h := by
    simpa only [compactAxisSignedE,mul_zero,add_zero,zero_add] using
      (compact_axis_lift_gate hM hc h 0).1.symm
  exact longConductor_offdiag_ne _ hl h₀ h₁ hne hsq hp hd.of_mul_left_left.of_mul_left_right

private theorem compact_signed_degree {Q : K[X]}
    (hM : IsMonicOfDegree M l) (hs : s.Monic)
    (hπ : IsMonicOfDegree π r) (hi : Irreducible π) (hQ : IsMonicOfDegree Q t)
    (hn : compactSignedQ ρ β tag s Q h M Z π ≠ 0)
    (hh : h.degree < ((2*s.natDegree+t+l+a:ℕ):WithBot ℕ))
    (hk : r+a = 2*k+1) (U : MonicDegK K k) :
    IsMonicOfDegree (longConductor π s Q (compactAxisSignedE s Q h M) U.val)
      (s.natDegree+t+k) := by
  have hc := (compact_signed_support hi hn).2.1
  have hh' : h.degree < (((s^2*Q).natDegree+l+a:ℕ):WithBot ℕ) := by
    rw [(hs.pow 2).natDegree_mul hQ.monic,natDegree_pow,hQ.natDegree_eq]
    exact hh
  have he := (compact_axis_lift_stats ((hs.pow 2).mul hQ.monic) hM hc hh').2.2
  rw [(hs.pow 2).natDegree_mul hQ.monic,natDegree_pow] at he
  rw [← hQ.natDegree_eq]
  exact compact_axis_conductor_degree hs hQ.monic hπ U hk he

theorem compact_signed_det_degree {Q₀ Q₁ : K[X]}
    (hM : IsMonicOfDegree M l) (hs : s.Monic)
    (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (h₀ : IsMonicOfDegree Q₀ t) (h₁ : IsMonicOfDegree Q₁ t)
    (hn₀ : compactSignedQ ρ β tag s Q₀ h M Z π ≠ 0)
    (hn₁ : compactSignedQ ρ β tag s Q₁ h M Z π ≠ 0)
    (hh : h.degree < ((2*s.natDegree+t+l+a:ℕ):WithBot ℕ))
    (hk : r+a = 2*k+1) :
    (compactAxisSignedDet s Q₀ Q₁ h M π).natDegree ≤ t+(s.natDegree+t+k) := by
  let U : MonicDegK K k := ⟨X^k,monic_X_pow k,natDegree_X_pow k⟩
  have hc₀ := compact_signed_degree hM hs hπ hi h₀ hn₀ hh hk U
  have hc₁ := compact_signed_degree hM hs hπ hi h₁ hn₁ hh hk U
  have he : compactAxisSignedDet s Q₀ Q₁ h M π =
      Q₁ * longConductor π s Q₀ (compactAxisSignedE s Q₀ h M) U.val -
        Q₀ * longConductor π s Q₁ (compactAxisSignedE s Q₁ h M) U.val := by
    unfold compactAxisSignedDet longConductor
    ring
  rw [he]
  refine (natDegree_sub_le _ _).trans ?_
  rw [h₁.monic.natDegree_mul hc₀.monic,h₀.monic.natDegree_mul hc₁.monic,
    h₁.natDegree_eq,h₀.natDegree_eq,hc₀.natDegree_eq,hc₁.natDegree_eq,max_self]

/-- Uniform U values on which a permitted first-row witness of degree j
also divides the second conductor. -/
def compactSignedCollision (s Q₀ Q₁ h M π : K[X]) (j k : ℕ) : Finset (MonicDegK K k) :=
  univ.filter fun U => ∃ P ∈ monicIrredFinsetK K j, ¬ P ∣ s^2*Q₀ ∧
    P ∣ longConductor π s Q₀ (compactAxisSignedE s Q₀ h M) U.val ∧
    P ∣ longConductor π s Q₁ (compactAxisSignedE s Q₁ h M) U.val

/-- One q^(-j) saving per candidate with the exact degree budget.
The count concerns all U. The support test at one Z is needed only to
certify that D, π and h are genuinely permitted in the two rows. -/
theorem compact_signed_collision_bound {Q₀ Q₁ : K[X]} {j : ℕ}
    (hM : IsMonicOfDegree M l) (hs : s.Monic)
    (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (h₀ : IsMonicOfDegree Q₀ t) (h₁ : IsMonicOfDegree Q₁ t)
    (hne : Q₀ ≠ Q₁)
    (hn₀ : compactSignedQ ρ β tag s Q₀ h M Z π ≠ 0)
    (hn₁ : compactSignedQ ρ β tag s Q₁ h M Z π ≠ 0)
    (hh : h.degree < ((2*s.natDegree+t+l+a:ℕ):WithBot ℕ))
    (hk : r+a = 2*k+1) (hj : 0 < j) (hj' : j ≤ k) :
    (compactSignedCollision s Q₀ Q₁ h M π j k).card ≤
      (t+(s.natDegree+t+k))/j * qK K^(k-j) := by
  let Δ := compactAxisSignedDet s Q₀ Q₁ h M π
  let R := ((monicIrredFinsetK K j).filter (fun P => P ∣ Δ)).filter
    (fun P => ¬ P ∣ s^2*Q₀)
  let T := fun P : K[X] => (univ : Finset (MonicDegK K k)).filter fun U =>
    P ∣ longConductor π s Q₀ (compactAxisSignedE s Q₀ h M) U.val
  have hΔ : Δ ≠ 0 := compact_signed_det_ne hM.monic hi h₀ h₁ hne hn₀
  have hdeg : Δ.natDegree ≤ t+(s.natDegree+t+k) :=
    compact_signed_det_degree hM hs hπ hi h₀ h₁ hn₀ hn₁ hh hk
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
  have hsub : compactSignedCollision s Q₀ Q₁ h M π j k ⊆ R.biUnion T := by
    intro U hU
    obtain ⟨P,hP,hd,hu,hv⟩ := (mem_filter.mp hU).2
    have hp : P ∣ Δ := longConductor_shared_dvd hu hv
    exact mem_biUnion.mpr ⟨P,mem_filter.mpr ⟨mem_filter.mpr ⟨hP,hp⟩,hd⟩,
      mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl hT,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hR

end
end SuperPolyChar2.Part63
