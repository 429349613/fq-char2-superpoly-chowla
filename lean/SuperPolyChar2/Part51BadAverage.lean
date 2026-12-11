import SuperPolyChar2.Part51APFibres
import SuperPolyChar2.Part51GoodParameters
import SuperPolyChar2.Part51Schedule

/-! Quantitative bad-fibre population on the true reduced affine progression. -/

namespace SuperPolyChar2.Part51BadAverage

open Finset Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a Part51APFibres Part51GoodParameters
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Events which prevent finding a simple large pivot and enough surviving
degree after the frozen prime powers and the two bins are removed. -/
def BadReduced (N L aTop H : ℕ) (D : K[X]) : Prop :=
  D.degree < ((N-H : ℕ) : WithBot ℕ) ∨
    (∃ P ∈ irredSuppK D, aTop ≤ P.natDegree) ∨
    (∀ P ∈ irredSuppK D, P.natDegree ≤ L) ∨ (2*H < (sqfullPartK D).natDegree)

omit [Fintype K] [CharP K 2] in
theorem not_badReduced_data {N L aTop H : ℕ} {D : K[X]}
    (h : ¬ BadReduced N L aTop H D) :
    D ≠ 0 ∧ N-H ≤ D.natDegree ∧
    (∀ P ∈ irredSuppK D, P.natDegree < aTop) ∧
    (∃ P ∈ irredSuppK D, L < P.natDegree) ∧ (sqfullPartK D).natDegree ≤ 2*H := by
  classical
  unfold BadReduced at h
  push Not at h
  have hD : D ≠ 0 := by
    intro hz
    simpa [hz] using h.1
  refine ⟨hD,?_, h.2.1, h.2.2.1,h.2.2.2⟩
  exact WithBot.coe_le_coe.mp (by simpa [degree_eq_natDegree hD] using h.1)

omit [Fintype K] [CharP K 2] in
/-- Concrete sufficient degree budgets for the largest-prime pivot and
both bins; the coefficient overhead is included before selecting the cap. -/
theorem goodReduced_has_actual_bins {A M g D c : K[X]} {N m L aTop H dMax : ℕ}
    (hAM : A*M ≠ 0) (hc : c ≠ 0) (hg : g ∣ A*M)
    (hgood : ¬ BadReduced N L aTop H D) (hDMax : D.natDegree ≤ dMax)
    (hcut : aTop+L+(2+4*(A*M).natDegree+4*H) ≤ m+1)
    (hL : max (max 1 (A*M).natDegree) (max c.natDegree (2*H)) ≤ L)
    (hbudget : 2*dMax ≤ 3*(m-L-(2+4*(A*M).natDegree+4*H))) :
    let R := freezeModulus A M g D
    let C := normalize (g*D)
    let cap := m - R.natDegree - L
    ∃ P ∈ irredSuppK C, L < P.natDegree ∧ P.natDegree ≤ cap ∧ multK C P = 1 ∧
      (¬ P ∣ R) ∧ (¬ P ∣ A*M) ∧ (¬ P ∣ c) ∧
      ∃ a b : Finset K[X], Disjoint a b ∧
        a ∪ b = ((irredSuppK C).erase P).filter (fun p => ¬ p ∣ R) ∧
        (∑ p ∈ a, p.natDegree) ≤ cap ∧ (∑ p ∈ b, p.natDegree) ≤ cap := by
  obtain ⟨hD,_,hprime,hlarge,hsq⟩ := not_badReduced_data hgood
  refine exists_actual_pivot_bins hAM hc hg hD hlarge ?_ hL hsq ?_
  · intro P hp
    have hh := hprime P hp
    omega
  · omega

/-- The squarefull density coefficient depends only on the finite field. -/
noncomputable def tailConst (K : Type*) [Field K] [Fintype K] : ℝ :=
  (1-(qK K:ℝ)^(-(1/2:ℝ)))⁻¹^2

/-- All actual bad events on the normalized AP parameter box. Using a
degree drop of H and squarefull cutoff 2H pays both tails by q⁻ᴴ. The slack
budget J pays both near-top and coefficient-overhead terms. -/
theorem density_actual_bad_reduced {N L aTop H dMax J : ℕ}
    (hN : 2 ≤ N) (hL : L ≤ N) (ha : 1 ≤ aTop) (haN : aTop ≤ N)
    (hhalf : N ≤ 2*aTop) (hH : 4*H+1 ≤ N)
    (hGap : 2*(dMax-N) ≤ N) (hTail : dMax+2*H ≤ 2*N)
    (hTop : N+1-aTop ≤ J) {A C : K[X]} (hAm : A.Monic) (hAC : IsCoprime A C)
    (hCoeff : dMax-N+A.natDegree ≤ J)
    (hDeg : ∀ x : degreeLT K N, (A*x.1+C).natDegree ≤ dMax) :
    letI : Fintype (degreeLT K N) := fintypeDegreeLTK K N
    ((univ.filter (fun x : degreeLT K N => BadReduced N L aTop H (A*x.1+C))).card : ℝ) /
      (qK K : ℝ)^N ≤
        10*(J:ℝ)/N + 3*(L:ℝ)/((N:ℝ)-H) + (1+2*tailConst K)*((qK K:ℝ)^H)⁻¹ := by
  classical
  let _ : Fintype (degreeLT K N) := fintypeDegreeLTK K N
  let dMin := N-H
  let D₀ := N-3*H-1
  let I := univ.filter (fun x : degreeLT K N => (A*x.1+C).degree < (dMin : WithBot ℕ))
  let B := univ.filter (fun x : degreeLT K N => let D := A*x.1+C
    D ≠ 0 ∧ dMin ≤ D.natDegree ∧ D.natDegree ≤ dMax ∧
      ((∃ P ∈ irredSuppK D, aTop ≤ P.natDegree) ∨
        (∀ P ∈ irredSuppK D, P.natDegree ≤ L) ∨ (2*H < (sqfullPartK D).natDegree)))
  have hsub : (univ.filter (fun x : degreeLT K N => BadReduced N L aTop H (A*x.1+C))) ⊆ I ∪ B := by
    intro x hx
    obtain ⟨_, hbad⟩ := mem_filter.mp hx
    by_cases hi : x ∈ I
    · exact mem_union_left _ hi
    · have hie : ¬ (A*x.1+C).degree < (dMin : WithBot ℕ) := by simpa [I] using hi
      have hv : A*x.1+C ≠ 0 := by
        intro hz
        simp [hz] at hie
      have hvd' : dMin ≤ (A*x.1+C).natDegree := by
        by_contra hnot
        apply hie
        rw [degree_eq_natDegree hv]
        exact WithBot.coe_lt_coe.mpr (Nat.lt_of_not_ge hnot)
      have hrest := ((show (A*x.1+C).degree < (dMin : WithBot ℕ) ∨ _ from hbad).resolve_left hie)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hv,hvd',hDeg x,hrest⟩)
  have hI : I.card ≤ qK K^(dMin-A.natDegree) := card_ap_degree_drop hAm.ne_zero
  have hmin : D₀+2*H < dMin := by dsimp [D₀,dMin]; omega
  have hB := density_ap_bad_three (hstar := 2*H) (D₀ := D₀) hN hL ha haN hGap hmin hAm hAC
  change (B.card : ℝ)/(qK K:ℝ)^N ≤ _ at hB
  have hq0 : (0:ℝ) < qK K := by exact_mod_cast (qK_pos (K := K))
  have hq1 : (1:ℝ) ≤ qK K := by exact_mod_cast (qK_pos (K := K))
  have hI' : (I.card:ℝ)/(qK K:ℝ)^N ≤ ((qK K:ℝ)^H)⁻¹ := by
    have hc : (I.card : ℝ) ≤ (qK K:ℝ)^(dMin-A.natDegree) := by exact_mod_cast hI
    apply (div_le_div_of_nonneg_right hc (by positivity)).trans
    have hh : dMin-A.natDegree+H ≤ N := by dsimp [dMin]; omega
    rw [div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity),← pow_add]
    exact pow_le_pow_right₀ hq1 hh
  have hA : ((N+1-aTop : ℕ):ℝ)/(aTop:ℝ) ≤ 2*(J:ℝ)/N := by
    have hJ : ((N+1-aTop : ℕ):ℝ) ≤ J := by exact_mod_cast hTop
    have hh' : (N:ℝ) ≤ 2*(aTop:ℝ) := by exact_mod_cast hhalf
    have hh : (N:ℝ)/2 ≤ aTop := by linarith
    calc
      _ ≤ (J:ℝ)/(aTop:ℝ) := div_le_div_of_nonneg_right hJ (by positivity)
      _ ≤ (J:ℝ)/((N:ℝ)/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hh
      _ = _ := by ring
  have hC : 8*((dMax-N+A.natDegree:ℕ):ℝ)/(N:ℝ) ≤ 8*(J:ℝ)/N := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    gcongr
  have hSmooth : (L:ℝ)/(D₀+1:ℕ) ≤ 3*(L:ℝ)/((N:ℝ)-H) := by
    have hh : ((N:ℝ)-H)/3 ≤ (D₀+1:ℕ) := by
      have h' : N ≤ 3*(D₀+1)+H := by dsimp [D₀]; omega
      have ha' : (N:ℝ) ≤ 3*((D₀+1:ℕ):ℝ)+H := by exact_mod_cast h'
      linarith
    have hpos : 0 < (N:ℝ)-H := sub_pos.mpr (by exact_mod_cast (show H < N by omega))
    calc
      _ ≤ (L:ℝ)/(((N:ℝ)-H)/3) := div_le_div_of_nonneg_left (by positivity) (by positivity) hh
      _ = _ := by rw [div_div_eq_mul_div]; ring
  have hTail' : (qK K:ℝ)^((dMax:ℝ)/2-(N:ℝ)) ≤ ((qK K:ℝ)^H)⁻¹ := by
    rw [← Real.rpow_natCast,← Real.rpow_neg hq0.le]
    apply Real.rpow_le_rpow_of_exponent_le hq1
    have hh : (dMax:ℝ)+2*(H:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hTail
    linarith
  have hHalfPow : (qK K:ℝ)^(-((2*H:ℕ):ℝ)/2) = ((qK K:ℝ)^H)⁻¹ := by
    rw [← Real.rpow_natCast,← Real.rpow_neg hq0.le]
    congr 1
    push_cast
    ring
  have hTailB : tailConst K *
      ((qK K:ℝ)^(-((2*H:ℕ):ℝ)/2)+(qK K:ℝ)^((dMax:ℝ)/2-(N:ℝ))) ≤
      2*tailConst K*((qK K:ℝ)^H)⁻¹ := by
    rw [hHalfPow]
    calc
      _ ≤ tailConst K * (((qK K:ℝ)^H)⁻¹ + ((qK K:ℝ)^H)⁻¹) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hTail') (by unfold tailConst; positivity)
      _ = 2*tailConst K*((qK K:ℝ)^H)⁻¹ := by ring
  calc
    _ ≤ ((I.card:ℝ)+B.card)/(qK K:ℝ)^N := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast ((card_le_card hsub).trans (card_union_le I B))
    _ = (I.card:ℝ)/(qK K:ℝ)^N + (B.card:ℝ)/(qK K:ℝ)^N := add_div ..
    _ ≤ ((qK K:ℝ)^H)⁻¹ + (2*(J:ℝ)/N + 8*(J:ℝ)/N +
        3*(L:ℝ)/((N:ℝ)-H) + 2*tailConst K*((qK K:ℝ)^H)⁻¹) :=
      add_le_add hI' (hB.trans (add_le_add (add_le_add (add_le_add hA hC) hSmooth) hTailB))
    _ = _ := by ring

section Calibrated

/-- The worst-case frozen degree charged before choosing the pivot. -/
def frozenWidth (a H : ℕ) : ℕ := 2+4*a+4*H

/-- The top prime band starts immediately above guaranteed surviving width.
Clamping at N preserves the usable AP top-band inequality. -/
def topStart (N m L a H : ℕ) : ℕ := min N (m-L-frozenWidth a H+1)

def overhead (N m L a H dMax hdeg : ℕ) : ℕ :=
  L+frozenWidth a H+(N-m)+(dMax-N)+hdeg

omit [Fintype K] [CharP K 2] in
theorem topStart_geometry {N m L a H : ℕ} (hN : 2 ≤ N)
    (hcap : L+frozenWidth a H ≤ m)
    (hwin : 2*(L+frozenWidth a H+(N-m)) ≤ N) :
    let U := topStart N m L a H
    1 ≤ U ∧ U ≤ N ∧ N ≤ 2*U ∧
      U+L+frozenWidth a H ≤ m+1 ∧
      N+1-U ≤ L+frozenWidth a H+(N-m)+1 := by
  dsimp only [topStart]
  omega

omit [Fintype K] [CharP K 2] in
/-- All fixed coefficient costs are absorbed in L, and each appearance of
the Type I degree is charged with an explicit coefficient. -/
theorem overhead_le {N m L a H dMax hdeg conductor a₀ x₀ y₀ z₀ : ℕ}
    (hA : a ≤ a₀+conductor) (hx : N-m ≤ x₀+conductor)
    (hy : dMax-N ≤ y₀+conductor) (hz : hdeg ≤ z₀+conductor)
    (hH : H ≤ L) (hfixed : 3+4*a₀+x₀+y₀+z₀ ≤ L) :
    overhead N m L a H dMax hdeg+1 ≤ 7*(L+conductor) := by
  unfold overhead frozenWidth
  omega

/-- Schedule-ready population estimate on the reduced progression, with
explicit calibrated coefficient and conductor overhead. -/
theorem density_calibrated_bad_reduced {N m L a H dMax conductor a₀ x₀ y₀ z₀ : ℕ}
    (hN : 2 ≤ N) (hL : L ≤ N) (hH : 4*H+1 ≤ N) (hHL : H ≤ L)
    (hcap : L+frozenWidth a H ≤ m)
    (hwin : 2*(L+frozenWidth a H+(N-m)) ≤ N)
    (hGap : 2*(dMax-N) ≤ N) (hTail : dMax+2*H ≤ 2*N)
    (hA : a ≤ a₀+conductor) (hx : N-m ≤ x₀+conductor) (hy : dMax-N ≤ y₀+conductor)
    (hfixed : 3+4*a₀+x₀+y₀+z₀ ≤ L) {A C : K[X]} (hAm : A.Monic) (hAC : IsCoprime A C)
    (hz : A.natDegree ≤ z₀+conductor)
    (hDeg : ∀ x : degreeLT K N, (A*x.1+C).natDegree ≤ dMax) :
    letI : Fintype (degreeLT K N) := fintypeDegreeLTK K N
    ((univ.filter (fun x : degreeLT K N =>
      BadReduced N L (topStart N m L a H) H (A*x.1+C))).card : ℝ) / (qK K : ℝ)^N ≤
        70*((L:ℝ)+conductor)/N + 3*(L:ℝ)/((N:ℝ)-H) + (1+2*tailConst K)*((qK K:ℝ)^H)⁻¹ := by
  let J := overhead N m L a H dMax A.natDegree + 1
  obtain ⟨ha,haN,hhalf,_,hTop⟩ := topStart_geometry hN hcap hwin
  have hJ : J ≤ 7*(L+conductor) := overhead_le hA hx hy hz hHL hfixed
  have hTop' : N+1-topStart N m L a H ≤ J := by
    unfold J overhead
    omega
  have hCoeff : dMax-N+A.natDegree ≤ J := by
    unfold J overhead
    omega
  refine (density_actual_bad_reduced hN hL ha haN hhalf hH hGap hTail hTop' hAm hAC hCoeff hDeg).trans ?_
  have hc : (J:ℝ) ≤ 7*((L:ℝ)+conductor) := by exact_mod_cast hJ
  have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 10))
    (by positivity : (0:ℝ) ≤ N)
  simp only [← mul_assoc] at h1
  norm_num at h1
  linarith only [h1]

end Calibrated

section Scheduled

omit [Fintype K] [CharP K 2] in
/-- No AP values lie above this coefficient bound, independently of any
squarefreeness or cancellation of leading coefficients. -/
theorem ap_natDegree_le {N : ℕ} (A C : K[X]) (x : degreeLT K N) :
    (A*x.1+C).natDegree ≤ max (A.natDegree+N) C.natDegree := by
  apply (natDegree_add_le _ _).trans
  apply max_le_max_right
  apply natDegree_mul_le.trans
  by_cases hx : x.1 = 0
  · simp [hx]
  · exact Nat.add_le_add_left (natDegree_lt_of_mem_degreeLTK x.2 hx).le _

omit [CharP K 2] in
/-- The schedule absorbs the explicit AP population and good-fibre numerical
profile without any exponential AP normalization loss. -/
theorem scheduled_aggregate_from_calibrated {n N conductor : ℕ} {C x : ℝ}
    (hC : 0 ≤ C) (hq : 1 < (qK K:ℝ)) (hn : 2 ≤ n) (hlog : 1 ≤ Real.log n)
    (hN : (n:ℝ)/4 ≤ N) (hH : (Part51Schedule.tailCutoff (qK K:ℝ) n:ℝ) ≤ (n:ℝ)/16)
    (hx : |x| ≤ 140*((Part51Schedule.pivotCutoff C conductor n:ℝ)+conductor)/N +
      6*(Part51Schedule.pivotCutoff C conductor n:ℝ)/((N:ℝ)-Part51Schedule.tailCutoff (qK K:ℝ) n) +
      (1+2*tailConst K)*((qK K:ℝ)^Part51Schedule.tailCutoff (qK K:ℝ) n)⁻¹ +
      2*(n:ℝ)^(-(9/4):ℝ)) :
    |x| ≤ (608*(2*C+2)+(1+2*tailConst K)+2)*Part51Schedule.targetRate conductor n := by
  have htc : 0 ≤ tailConst K := by unfold tailConst; positivity
  have hprofile := Part51Schedule.aggregate_bound (e := 0) hC hq (by norm_num : (0:ℝ) ≤ 140)
    (by norm_num : (0:ℝ) ≤ 6) (by positivity : (0:ℝ) ≤ 1+2*tailConst K) le_rfl hn hlog hN hH
    (by simpa only [zero_mul,add_zero] using hx)
  norm_num at hprofile
  simpa only [add_zero] using hprofile

end Scheduled

/-- Double the good-prime threshold to reserve one additional Weyl-width
block after the pivot; the profile remains linear in the Weyl width. -/
theorem density_double_width {N m ell a H dMax conductor a₀ x₀ y₀ z₀ : ℕ}
    (hN : 2 ≤ N) (hL : 2*ell ≤ N) (hH : 4*H+1 ≤ N) (hHL : H ≤ 2*ell)
    (hcap : 2*ell+frozenWidth a H ≤ m)
    (hwin : 2*(2*ell+frozenWidth a H+(N-m)) ≤ N)
    (hGap : 2*(dMax-N) ≤ N) (hTail : dMax+2*H ≤ 2*N)
    (hA : a ≤ a₀+conductor) (hx : N-m ≤ x₀+conductor) (hy : dMax-N ≤ y₀+conductor)
    (hfixed : 3+4*a₀+x₀+y₀+z₀ ≤ 2*ell) {A C : K[X]} (hAm : A.Monic) (hAC : IsCoprime A C)
    (hz : A.natDegree ≤ z₀+conductor)
    (hDeg : ∀ x : degreeLT K N, (A*x.1+C).natDegree ≤ dMax) :
    letI : Fintype (degreeLT K N) := fintypeDegreeLTK K N
    ((univ.filter (fun x : degreeLT K N =>
      BadReduced N (2*ell) (topStart N m (2*ell) a H) H (A*x.1+C))).card : ℝ) / (qK K : ℝ)^N ≤
        140*((ell:ℝ)+conductor)/N + 6*(ell:ℝ)/((N:ℝ)-H) + (1+2*tailConst K)*((qK K:ℝ)^H)⁻¹ := by
  refine (density_calibrated_bad_reduced hN hL hH hHL hcap hwin hGap hTail hA hx hy hfixed
    hAm hAC hz hDeg).trans ?_
  push_cast
  have h₁ : 70*(2*(ell:ℝ)+conductor)/N ≤ 140*((ell:ℝ)+conductor)/N := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [Nat.cast_nonneg (α := ℝ) conductor]
  have h₂ : 3*(2*(ell:ℝ))/((N:ℝ)-H) = 6*(ell:ℝ)/((N:ℝ)-H) := by ring
  rw [h₂]
  linarith only [h₁]

end SuperPolyChar2.Part51BadAverage
