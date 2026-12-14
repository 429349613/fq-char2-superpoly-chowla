import SuperPolyChar2.Part63CompactAxisSignedThick
import SuperPolyChar2.Part63CompactAxisOffDiagonal

/-!
# Genuine marked rows on the signed off-diagonal

All rows are compared on a single unconditioned monic U box. A nonzero
signed contribution supplies one common supported point Z, so neither
the gcd conditions nor a unit determinant is an additional assumption.
-/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A Char2Chowla.Part27b2A Part36b1b Part34 Part32a
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {s h M π : K[X]} {Q : Fin 2 → K[X]} {k J t l r a m v H : ℕ}
  {ρ : Fin J → ℕ} {β : K[X] → ℂ} {tag : K[X] → K[X] → ℂ}

/-- Bad signed rows at the designated first-row pivot position. -/
def compactAxisCrossBad (ρ : Fin J → ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (a m k H : ℕ) (j₀ : Fin J) : Finset (MonicDegK K k) :=
  ((compactAxisThickRows ρ s (Q 0) h M π k H ∪
    compactAxisThickRows ρ s (Q 1) h M π k H) ∪
    compactSignedCollision s (Q 0) (Q 1) h M π (ρ j₀) k).filter fun U =>
      compactAxisCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0

/-- A uniform, unconditional count with no blanket support hypothesis.
The two explicit summands pay for both thick parts and the collision. -/
theorem compact_axis_cross_bad_bound (j₀ : Fin J) (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t) (hne : Q 0 ≠ Q 1)
    (hM : IsMonicOfDegree M l) (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (hh : h.degree < ((2*s.natDegree+t+l+a:ℕ):WithBot ℕ))
    (hm : r+2*m = a+1) (hk : r+a = 2*k+1)
    (hρ : ∀ i, H < ρ i ∧ 3*ρ i < m) (ht : (∑ i, ρ i) = 2*s.natDegree+t+r+v)
    (hb : s.natDegree ≤ H/3) (hH : H ≤ k) (hv : H/3 ≤ r+v) :
    (compactAxisCrossBad ρ β tag s Q h M π a m k H j₀).card ≤
      2*((k+1)*qK K^(k+s.natDegree-H/3)) +
        (t+(s.natDegree+t+k))/(ρ j₀) * qK K^(k-ρ j₀) := by
  by_cases he : (compactAxisCrossBad ρ β tag s Q h M π a m k H j₀).Nonempty
  · obtain ⟨U,hU⟩ := he
    obtain ⟨_,Z,_,h₀,h₁⟩ := compact_axis_cross_support hπ hi.squarefree hm hk (mem_filter.mp hU).2
    have heq : k+1 = r+m := by omega
    have h₀' := compact_axis_thick_rows_bound hs (hQ 0) hM hπ hi h₀ hh hk heq
      (fun i => (hρ i).2) ht hb hH hv
    have h₁' := compact_axis_thick_rows_bound hs (hQ 1) hM hπ hi h₁ hh hk heq
      (fun i => (hρ i).2) ht hb hH hv
    have hj := hρ j₀
    have hcoll := compact_signed_collision_bound (j:=ρ j₀) hM hs hπ hi (hQ 0) (hQ 1)
      hne h₀ h₁ hh hk (by omega) (by omega)
    refine (card_filter_le _ _).trans ((card_union_le _ _).trans ?_)
    rw [two_mul]
    exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add h₀' h₁')) hcoll
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    exact Nat.zero_le _

omit [Fintype K] [CharP K 2] in
private theorem compact_simple_from_thin {D P : K[X]} (hD : D ≠ 0)
    (hPm : P.Monic) (hPi : Irreducible P)
    (hdeg : (sqfullPartK D).natDegree < P.natDegree) : ¬ P^2 ∣ D := by
  intro hsq
  have hm := (pow_dvd_iff_multK_le hPm hPi.prime hD 2).mp hsq
  have hs : P ∈ irredSuppK D := (mem_irredSuppK_iff hD).mpr
    ⟨hPm,hPi,dvd_trans (dvd_pow_self _ (by decide : 2≠0)) hsq⟩
  have hd : P ∣ sqfullPartK D := dvd_trans (dvd_pow_self _ (by omega : multK D P ≠ 0))
    (Finset.dvd_prod_of_mem (f:=fun Q => Q^multK D Q) (Finset.mem_filter.mpr ⟨hs,hm⟩))
  exact (not_le_of_gt hdeg) (natDegree_le_of_dvd hd (sqfullPartK_monic D).ne_zero)

private theorem compact_signed_witness_of_support {Z G : K[X]} {U : MonicDegK K k}
    (hn : compactSignedQ ρ β tag s G h M Z π ≠ 0) (hU : axisD π Z = U.val) :
    axisDivisorCount ρ (s^2*G)
      (longConductor π s G (compactAxisSignedE s G h M) U.val) ≠ 0 := by
  rw [← hU,longConductor_eq_axisD]
  intro hz
  unfold compactAxisSignedE at hz
  unfold compactSignedQ at hn
  dsimp only at hn
  split at hn
  · simp only [hz,ite_self,mul_zero,zero_div,ne_eq,not_true_eq_false] at hn
  · exact hn rfl

set_option maxHeartbeats 700000 in
/-- The designated first pivot is simple and exclusive and both rows
simultaneously possess all J prescribed labels. -/
theorem compact_axis_good_row_markers (j₀ : Fin J)
    (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t)
    (hM : IsMonicOfDegree M l) (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (hh : h.degree < ((2*s.natDegree+t+l+a:ℕ):WithBot ℕ))
    (hm : r+2*m = a+1) (hk : r+a = 2*k+1)
    (hρ : ∀ i, H < ρ i ∧ ρ i < r)
    {U : MonicDegK K k}
    (hn : compactAxisCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0)
    (hg : U ∉ compactAxisCrossBad ρ β tag s Q h M π a m k H j₀) :
    let D := fun i => longConductor π s (Q i) (compactAxisSignedE s (Q i) h M) U.val
    ∃ P : Fin 2 → Fin J → K[X],
      (∀ i j, P i j ∈ monicIrredFinsetK K (ρ j) ∧ P i j ∣ D i ∧ ¬ (P i j)^2 ∣ D i) ∧
      ¬ P 0 j₀ ∣ D 1 ∧ ¬ P 0 j₀ ∣ π*s*Q 0 ∧
      (∀ i, (sqfullPartK (D i)).natDegree ≤ H) := by
  intro D
  obtain ⟨x,Z,hZ,h₀,h₁⟩ := compact_axis_cross_support hπ hi.squarefree hm hk hn
  have hU : axisD π Z.val = U.val := by
    exact ((axisD_fiber_iff (G := (compactAxisSection π a U).val) hi.squarefree).mpr
      ⟨x.val,hZ⟩).trans (compact_axis_section_spec hπ hi.squarefree hm hk U)
  have hsup (i : Fin 2) : compactSignedQ ρ β tag s (Q i) h M Z.val π ≠ 0 := by
    fin_cases i
    · exact h₀
    · exact h₁
  have hcount (i) : axisDivisorCount ρ (s^2*Q i) (D i) ≠ 0 :=
    compact_signed_witness_of_support (hsup i) hU
  have hmon (i) : (D i).Monic := by
    have hC := (compact_signed_support hi (hsup i)).2.1
    have hhe : h.degree < (((s^2*Q i).natDegree+l+a:ℕ):WithBot ℕ) := by
      rw [(hs.pow 2).natDegree_mul (hQ i).monic,natDegree_pow,(hQ i).natDegree_eq]
      exact hh
    have he := (compact_axis_lift_stats ((hs.pow 2).mul (hQ i).monic) hM hC hhe).2.2
    rw [(hs.pow 2).natDegree_mul (hQ i).monic,natDegree_pow] at he
    exact (compact_axis_conductor_degree hs (hQ i).monic hπ U hk he).monic
  have hthin (i) : (sqfullPartK (D i)).natDegree ≤ H := by
    by_contra! hbad
    have hthick : U ∈ compactAxisThickRows ρ s (Q i) h M π k H :=
      mem_filter.mpr ⟨mem_univ _,hcount i,hbad⟩
    apply hg
    refine mem_filter.mpr ⟨mem_union_left _ ?_,hn⟩
    fin_cases i
    · exact mem_union_left _ hthick
    · exact mem_union_right _ hthick
  have htuples (i) : ∃ p ∈ axisTuples ρ (s^2*Q i), (∏ j, p j) ∣ D i := by
    by_contra! hnone
    apply hcount i
    apply sum_eq_zero
    exact fun p hp => ite_eq_right (hnone p hp)
  choose p hp hdiv using htuples
  have hpd (i j) : p i j ∣ D i := (dvd_prod_of_mem (p i) (mem_univ j)).trans (hdiv i)
  have hprime (i j) := (axisTuple_stats (hp i)).1 j
  obtain ⟨hpm,hpi,hdeg,hnd⟩ := hprime 0 j₀
  have hP : p 0 j₀ ∈ monicIrredFinsetK K (ρ j₀) :=
    mem_monicIrredFinsetK.mpr ⟨hpm,hdeg,hpi⟩
  refine ⟨p,?_,?_,?_,hthin⟩
  · intro i j
    obtain ⟨hmon',hir,hdeg',_⟩ := hprime i j
    refine ⟨mem_monicIrredFinsetK.mpr ⟨hmon',hdeg',hir⟩,hpd i j,?_⟩
    exact compact_simple_from_thin (hmon i).ne_zero hmon' hir
      ((hthin i).trans_lt ((hρ j).1.trans_eq hdeg'.symm))
  · intro hcross
    apply hg
    refine mem_filter.mpr ⟨mem_union_right _ ?_,hn⟩
    exact mem_filter.mpr ⟨mem_univ _,p 0 j₀,hP,hnd,hpd 0 j₀,hcross⟩
  · intro hd
    rcases hpi.prime.dvd_or_dvd hd with hD | hq
    · rcases hpi.prime.dvd_or_dvd hD with hπ' | hs'
      · have he := eq_of_monic_of_associated hpm hπ.monic (hpi.associated_of_dvd hi hπ')
        have hh' : ρ j₀ = r := hdeg.symm.trans ((congrArg natDegree he).trans hπ.natDegree_eq)
        exact (hρ j₀).2.ne hh'
      · exact hnd (dvd_mul_of_dvd_left (hs'.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _)
    · exact hnd (dvd_mul_of_dvd_right hq _)

end
end SuperPolyChar2.Part63
