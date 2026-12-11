import SuperPolyChar2.Part54CStripRectangle
import SuperPolyChar2.Part46l5ResidueCounts

/-! # CRT bound after independent inverse-unit frequency reindexing -/
namespace SuperPolyChar2.Part54CStripRectangleCRT
open Polynomial UniqueFactorizationMonoid Char2Chowla.Part27a1 Char2Chowla.Part29b
open Part54CStripHasseCRT
open scoped Classical

theorem scaled_complete {c : F[X]} (hc : c.Monic) (hs : Squarefree c)
    [Fintype (AdjoinRoot c)ˣ] (k l : F[X]) (u v : (AdjoinRoot c)ˣ) :
    |(Part56KloostermanCRT.complete (Part53FiniteGaussBinary.phase (m:=c))
        ((AdjoinRoot.mk c k)*(u:AdjoinRoot c)) ((AdjoinRoot.mk c l)*(v:AdjoinRoot c)) : ℝ)| ≤
      (2:ℝ)^(normalizedFactors c).toFinset.card * Real.sqrt ((2:ℝ)^c.natDegree) *
        Real.sqrt ((2:ℝ)^(Part54CStripGcd.commonGcd c k l).natDegree) := by
  obtain ⟨s,hs'⟩ := AdjoinRoot.mk_surjective (u:AdjoinRoot c)
  obtain ⟨t,ht'⟩ := AdjoinRoot.mk_surjective (v:AdjoinRoot c)
  have Hs : IsCoprime s c := (Part46l5.unit_mk_iff c s).mp (hs' ▸ u.isUnit)
  have Ht : IsCoprime t c := (Part46l5.unit_mk_iff c t).mp (ht' ▸ v.isUnit)
  let d := gcd c (gcd (k*s) (l*t))
  have dc : d ∣ c := gcd_dvd_left _ _
  have dk0 : d ∣ k*s := (gcd_dvd_right _ _).trans (gcd_dvd_left _ _)
  have dl0 : d ∣ l*t := (gcd_dvd_right _ _).trans (gcd_dvd_right _ _)
  have dk : d ∣ k := (Part54CStripAffine.divisor_iff_scaled Hs dc
    (show c ∣ k*s-s*k by rw [mul_comm k s,sub_self]; exact dvd_zero _)).mp dk0
  have dl : d ∣ l := (Part54CStripAffine.divisor_iff_scaled Ht dc
    (show c ∣ l*t-t*l by rw [mul_comm l t,sub_self]; exact dvd_zero _)).mp dl0
  have Hnon : (monicGcdK l c).Monic := monicGcdK_monic _ _
  have dd : d ∣ Part54CStripGcd.commonGcd c k l :=
    dvd_monicGcdK (Or.inr Hnon.ne_zero) dk (dvd_monicGcdK (Or.inr hc.ne_zero) dl dc)
  have hmon : (Part54CStripGcd.commonGcd c k l).Monic := monicGcdK_monic _ _
  have hdeg := natDegree_le_of_dvd dd hmon.ne_zero
  rw [←hs',←ht',←map_mul,←map_mul]
  apply (squarefree_bound_gcd hc hs (k*s) (l*t)).trans
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) hdeg)) (by positivity)

end SuperPolyChar2.Part54CStripRectangleCRT
#print axioms SuperPolyChar2.Part54CStripRectangleCRT.scaled_complete
