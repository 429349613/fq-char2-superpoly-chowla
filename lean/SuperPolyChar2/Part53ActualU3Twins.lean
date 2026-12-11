import SuperPolyChar2.Part53U3Density
import SuperPolyChar2.Part53RoughU3Constants
import SuperPolyChar2.Part53U3BinMain
import SuperPolyChar2.FrobRankNullityObstruction

/-! # Actual strict-u=3 shifted square population and the two-prime identity -/
namespace SuperPolyChar2.Part53ActualU3Twins
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def roughShift (n : ℕ) (h : K[X]) : Finset K[X] :=
  (monicIrredFinsetK K n).filter
    (fun P=>∀ Q∈smoothPrimesK K (n/3),¬Q∣P+h)

def squareShift (n : ℕ) (h : K[X]) : Finset K[X] :=
  (roughShift n h).filter (fun P=>¬Squarefree (P+h))

def twinShift (n : ℕ) (h : K[X]) : Finset K[X] :=
  (monicIrredFinsetK K n).filter (fun P=>Irreducible (P+h))

def signedShift (n : ℕ) (h : K[X]) : ℤ := ∑ P∈roughShift n h,muK (P+h)

omit [CharP K 2] in
theorem shifted_u3_identity {n : ℕ} (hn : 0<n) {h : K[X]}
    (hd : h=0 ∨ h.natDegree<n) :
    (2:ℝ)*(twinShift n h).card =
       ((roughShift n h).card:ℝ)-((squareShift n h).card:ℝ)-(signedShift n h:ℝ) := by
  exact_mod_cast (SuperPolyChar2.FrobObstruction.chen_mobius_identity_Fq
    (K:=K) hn hd)

omit [CharP K 2] in
theorem shifted_square_le_diag {n : ℕ} (hn : 0<n) {h : K[X]}
    (hd : h=0 ∨ h.natDegree<n) :
    (squareShift n h).card ≤ (Part53RoughU3Constants.diag K n).card := by
  apply card_le_card_of_injOn (fun P : K[X]=>P+h)
  · intro P hP
    have hp := (mem_filter.mp hP).1
    obtain ⟨hPI,havoid⟩ := mem_filter.mp hp
    obtain ⟨pm,pi,pd⟩ := mem_monicIrredFinsetK_iff.mp hPI
    have hm : (P+h).Monic := by
      rcases hd with rfl|hn'
      · simpa using pm
      · exact pm.add_of_left (degree_lt_degree (pd ▸ hn'))
    have deg : (P+h).natDegree=n := by
      rcases hd with rfl|hn'
      · simpa only [add_zero] using pd
      · exact (natDegree_add_eq_left_of_natDegree_lt (pd ▸ hn')).trans pd
    have cn : Part53FixedRoughBinPrime.Rough (Part53RoughU3Constants.cut n) (P+h) := by
      intro Q hQ
      obtain ⟨qi,qm,qd⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hQ
      by_contra! c
      exact havoid Q (mem_smoothPrimesK.mpr ⟨qm,qi.natDegree_pos,(by
        unfold Part53RoughU3Constants.cut at c
        omega),qi⟩) qd
    have E := Part53FixedRoughBinPrime.prime_or_two hm (deg ▸ hn) (by
      unfold Part53RoughU3Constants.cut
      omega : (P+h).natDegree<3*Part53RoughU3Constants.cut n) cn
    rcases E with ⟨ip,_⟩ | ⟨Q,R,qm,rm,qi,ri,qz,rz,pqr⟩
    · exact False.elim ((mem_filter.mp hP).2 ip.squarefree)
    · have qr : Q=R := by
        by_contra ne
        have hnot : ¬ Q∣R := fun d=>ne (Char2Chowla.Part27a1.monic_prime_dvd_prime_eq qm rm qi.prime ri.prime d)
        have s := (squarefree_mul_iff).mpr
          ⟨(qi.coprime_iff_not_dvd.mpr hnot).isRelPrime,qi.squarefree,ri.squarefree⟩
        exact (mem_filter.mp hP).2 (pqr ▸ s)
      refine mem_image.mpr ⟨(Q,R), mem_filter.mpr ⟨?_,qr⟩,pqr.symm⟩
      unfold Part53FixedRoughBinPrime.primePairs
      refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩, qz,rz,?_⟩
      · exact Part53FixedRoughBinPrime.mem_primesUpTo.mpr ⟨qm,qi,by
          change Q.natDegree≤n
          have D := congrArg natDegree pqr
          rw [qm.natDegree_mul rm,deg] at D
          omega⟩
      · exact Part53FixedRoughBinPrime.mem_primesUpTo.mpr ⟨rm,ri,by
          change R.natDegree≤n
          have D := congrArg natDegree pqr
          rw [qm.natDegree_mul rm,deg] at D
          omega⟩
      · have D := congrArg natDegree pqr
        rw [qm.natDegree_mul rm,deg] at D
        exact D.symm
  · intro P _ Q _ e
    exact add_right_cancel e

open Filter
open scoped Topology

/-- At the two-prime scale the square population still vanishes,
uniformly over the actual shifted classes. -/
theorem square_scale_zero {q : ℝ} (q1 : 1<q) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*q^(n/2)/q^n) atTop (𝓝 0) := by
  have qp := zero_lt_one.trans q1
  let b := q⁻¹
  have b0 : 0≤b := inv_nonneg.mpr qp.le
  have b1 : b<1 := inv_lt_one_of_one_lt₀ q1
  have base : Tendsto (fun n : ℕ => (n:ℝ)^2*b^n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 2 b0 b1
  have one : Tendsto (fun n : ℕ => (n:ℝ)*b^n) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1 b0 b1
  have geo := tendsto_pow_atTop_nhds_zero_of_lt_one b0 b1
  have major0 : Tendsto (fun n : ℕ => (2*(n:ℝ)+1)^2*b^n) atTop (𝓝 0) := by
    have H := ((base.const_mul 4).add (one.const_mul 4)).add geo
    simp only [add_zero,mul_zero] at H
    convert H using 1
    ext n
    ring
  have half : Tendsto (fun n:ℕ=>n/2) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (2*a)] with n hn
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [Nat.mul_comm] using hn)
  have major := major0.comp half
  change Tendsto (fun n:ℕ => (2*((n/2:ℕ):ℝ)+1)^2*b^(n/2)) atTop (𝓝 0) at major
  apply squeeze_zero' (Eventually.of_forall fun _=>by positivity) ?_ major
  apply Eventually.of_forall
  intro n
  have e : q^(n/2)/q^n = b^(n-n/2) := by
    conv_lhs => rhs; rw [show n=(n/2)+(n-n/2) by omega,pow_add]
    rw [div_mul_eq_div_div,div_self (pow_ne_zero _ qp.ne'),one_div]
    exact (inv_pow q _).symm
  rw [mul_div_assoc,e]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by
      exact_mod_cast (show n≤2*(n/2)+1 by omega)) 2)
    (pow_le_pow_of_le_one b0 b1.le (by omega)) (by positivity) (by positivity)

/-- The residual square term in the actual u=3 identity has
negligible mean square for every allowed selection of shifts. -/
theorem actual_squares_negligible (S : ℕ→Finset K[X]) (d : ℕ→ℝ) {c : ℝ}
    (cp : 0<c)
    (lo : ∀ᶠ (n : ℕ) in atTop,(c*(qK K:ℝ)^n)/(n:ℝ)^2 ≤ d n)
    (ok : ∀ᶠ (n : ℕ) in atTop,∀ h∈S n,h=0 ∨ h.natDegree<n) :
    Tendsto (fun n => (∑ h∈S n,(((squareShift n h).card:ℝ)^2)) /
      (((S n).card:ℝ)*(d n)^2)) atTop (𝓝 0) := by
  let q : ℝ := qK K
  have q1 : 1<q := by
    have h : (2:ℝ)≤q := by dsimp [q]; exact_mod_cast two_le_qK (K:=K)
    linarith
  let E (n : ℕ) := ((n:ℝ)^2*q^(n/2)/q^n)/c
  have Ee : Tendsto E atTop (𝓝 0) := by
    simpa only [E,zero_div] using (square_scale_zero q1).div_const c
  apply squeeze_zero' (Eventually.of_forall fun _=>by positivity) ?_
    (by simpa only [zero_pow (by decide : (2:ℕ)≠0)] using Ee.pow 2)
  filter_upwards [eventually_gt_atTop (0:ℕ),lo,ok] with n hn dl hd
  have lp : (0:ℝ)<c*q^n/(n:ℝ)^2 := by positivity
  have dp := lp.trans_le dl
  have U (h : K[X]) (hh : h∈S n) : ((squareShift n h).card:ℝ)/d n≤E n := by
    have bd : ((squareShift n h).card:ℝ)≤q^(n/2) := by
      dsimp [q]
      exact_mod_cast (shifted_square_le_diag hn (hd h hh)).trans (Part53RoughU3Constants.diag_card K n)
    have dE : q^(n/2)/(c*q^n/(n:ℝ)^2)=E n  := by
      dsimp [E]
      rw [div_div_eq_mul_div]
      ring
    exact ((div_le_div_of_nonneg_right bd dp.le).trans
      (div_le_div_of_nonneg_left (by positivity) lp dl)).trans_eq dE
  have B : (∑ h∈S n,(((squareShift n h).card:ℝ)^2)) ≤
      ∑ _h∈S n,((d n)^2)*(E n)^2 := by
    apply sum_le_sum
    intro h hh
    have Q := (div_le_iff₀ dp).mp (U h hh)
    simpa only [mul_pow,mul_comm] using pow_le_pow_left₀ (by positivity) Q 2
  rw [sum_const,nsmul_eq_mul] at B
  by_cases empty : (S n).card=0
  · simpa [empty] using sq_nonneg (E n)
  · apply (div_le_iff₀ (by
      have e : (0:ℝ)<(S n).card := by exact_mod_cast Nat.pos_of_ne_zero empty
      positivity)).mpr
    convert B using 1; ring

end
end SuperPolyChar2.Part53ActualU3Twins
#print axioms SuperPolyChar2.Part53ActualU3Twins.shifted_u3_identity
#print axioms SuperPolyChar2.Part53ActualU3Twins.shifted_square_le_diag
#print axioms SuperPolyChar2.Part53ActualU3Twins.actual_squares_negligible

