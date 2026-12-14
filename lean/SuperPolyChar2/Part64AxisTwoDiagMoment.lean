import SuperPolyChar2.Part64AxisTwoDiagonal
import SuperPolyChar2.Part64BrunAxisTwoBBox
import SuperPolyChar2.Part64BrunAxisTwoRows
import SuperPolyChar2.Part64BrunAxisLabels
import SuperPolyChar2.Part63CompactAxisPacking

/-! The genuine equal-large-factor contribution in the second long axis.
The two Cauchy labels are removed before this estimate: the whole diagonal
is reindexed back to the actual legal unequal-degree cofactor rows. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Part63 Part34 Part36b1b Part46f Part32a
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J N e d a r k z : ℕ}
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

def axisTwoDiagPoint (ρ : Fin J → ℕ) (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (H π M Q D A : K[X]) : ℝ :=
  ‖β M * (muK A:ℂ) * tag D A *
    (if π∣M*A*H then 0 else axisDivisorCount ρ M (axisD (π*Q) A)) /
      (compactWitnessDensity ρ M:ℂ)‖^2

set_option maxHeartbeats 850000 in
/-- No missing trace class and no extra factor \(q\): an exact physical
sum on the original lower-degree cofactor A. -/
theorem axisTwo_diag_eq_trueRows (ρ : Fin J → ℕ) (S : Finset ℕ)
    (β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H π : K[X])
    (hroom : e+d+a=N) (hs : ∀ b∈S,2*b≤e) :
    axisTwoDiagSum ρ S e d a β tag H π =
      axisTwoTrueRows N d H (compactAxisKept K e S)
        (fun M D A _ => axisTwoDiagPoint ρ β tag H π M (sqfCoreK M) D A) := by
  let f (s Q : K[X]) := ∑ D : MonicDegK K d,∑ Z : degreeLT K a,
    ‖axisTwoSignedQ ρ β tag s Q H D.val a Z.val π‖^2
  have hx : axisTwoDiagSum ρ S e d a β tag H π =
      ∑ b ∈ S, ∑ s : MonicDegK K b, ∑ Q ∈ (univ : Finset (MonicDegK K (e-2*b))).filter
        (fun Q => Squarefree Q.val), f s.val Q.val := by
    unfold axisTwoDiagSum
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro s _
    simp_rw [sum_comm (s := (univ : Finset (degreeLT K a)))
      (t := (univ : Finset (MonicDegK K (e-2*b))))]
    rw [sum_comm (s := (univ : Finset (MonicDegK K d)))
      (t := (univ : Finset (MonicDegK K (e-2*b))))]
    simp only [f, sum_filter]
    apply sum_congr rfl
    intro Q _
    rw [sum_comm]
    by_cases hQ : Squarefree Q.val
    · rw [ite_eq_left hQ]
    · rw [ite_eq_right hQ]
      simp [axisTwoSignedQ,hQ]
  rw [hx, ← compact_axis_square_sum S hs f, axisTwoTrueRows]
  refine sum_congr rfl fun M _ => sum_congr rfl fun D _ => ?_
  let s := sqPartK M.val
  let Q := sqfCoreK M.val
  have ⟨sm, qm, hQ, hM⟩ := sqPartK_props M.property.1
  by_cases hC : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
  · rw [ite_eq_left hC]
    have hxtr := axisTwo_trace_mul_square sm qm
    change (∑ Z : degreeLT K a, ‖axisTwoSignedQ ρ β tag s Q H D.val a Z.val π‖^2) = _
    have hm' : s^2*Q=M.val := hM.symm
    have hgate : Squarefree Q ∧ IsCoprime (s^2*Q) D.val ∧ IsCoprime (s^2*Q*D.val) H := by
      rw [hm']
      exact ⟨hQ,hC⟩
    let g (B : K[X]) := axisTwoDiagPoint ρ β tag H π M.val Q D.val ((M.val*B+H)/ₘ D.val)
    have hbx (Z : degreeLT K a) : axisTwoBReal s Q H D.val a Z.val =
        axisTwoB D.val (axisTwoBStar M.val H D.val) a
          (M.val.nextCoeff+H.nextCoeff+D.val.nextCoeff+1) Z.val := by
      unfold axisTwoBReal
      rw [← hM]
      rw [← hM] at hxtr
      rw [← hxtr]
    have hde : d+e≤N := by omega
    have hh : N-e-d=a := by omega
    have he := (axisTwo_trueB_box_sum (H:=H) M.property.1 D hC.1 hde g).symm
    rw [hh] at he
    refine Eq.trans ?_ he
    refine sum_congr rfl fun Z _ => ?_
    unfold axisTwoSignedQ
    dsimp only
    rw [ite_eq_left hgate]
    unfold g axisTwoDiagPoint axisTwoAReal
    rw [hbx,hm']
  · rw [ite_eq_right hC]
    change (∑ Z : degreeLT K a, ‖axisTwoSignedQ ρ β tag s Q H D.val a Z.val π‖^2) = _
    refine sum_eq_zero fun Z _ => ?_
    have hm' : s^2*Q=M.val := hM.symm
    have hgate : ¬(Squarefree Q ∧ IsCoprime (s^2*Q) D.val ∧ IsCoprime (s^2*Q*D.val) H) := by
      rw [hm']
      exact fun h => hC h.2
    change ‖axisTwoSignedQ ρ β tag s Q H D.val a Z.val π‖^2=0
    unfold axisTwoSignedQ
    dsimp only
    rw [ite_eq_right hgate,norm_zero,zero_pow (by decide : 2≠0)]

omit [CharP K 2] in
set_option maxHeartbeats 625000 in
private theorem axisTwo_diag_short_tag
    (L : K[X] → Finset K[X]) (ξ : K[X] → K[X] → ℂ)
    (hL : ∀ D, ∀ E∈L D, E.Monic)
    (hξ : ∀ D, ∀ E∈L D, ‖ξ D E‖ ≤ compactDivisorMass D ^ 2 * compactDivisorMass E ^ 2)
    {D A : K[X]} (hA : A ≠ 0) :
    ‖compactAxisShortTag L ξ D A‖ ≤ compactDivisorMass D ^ 2 * compactDivisorMass A ^ 3 := by
  let U := (L D).filter fun E => E∣A
  have hs : U ⊆ monicDivisorsK A := by
    intro E hE
    obtain ⟨hem,hea⟩ := mem_filter.mp hE
    exact (mem_monicDivisorsK hA).mpr ⟨hL D E hem,hea⟩
  have hc : (U.card:ℝ) ≤ compactDivisorMass A := by
    unfold compactDivisorMass
    exact_mod_cast card_le_card hs
  have hp (E : K[X]) (he : E∈U) :
      ‖ξ D E‖ ≤ compactDivisorMass D ^ 2 * compactDivisorMass A ^ 2 := by
    obtain ⟨heL,heA⟩ := mem_filter.mp he
    exact (hξ D E heL).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (compactDivisorMass_mono heA hA) _)
      (sq_nonneg _))
  change ‖∑ E∈U, ξ D E‖ ≤ _
  calc
    _ ≤ ∑ E∈U,‖ξ D E‖ := norm_sum_le _ _
    _ ≤ ∑ _E∈U,compactDivisorMass D^2*compactDivisorMass A^2 := sum_le_sum hp
    _ = (U.card:ℝ)*(compactDivisorMass D^2*compactDivisorMass A^2) := by
      rw [sum_const,nsmul_eq_mul]
    _ ≤ compactDivisorMass A * (compactDivisorMass D^2*compactDivisorMass A^2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = compactDivisorMass D^2*compactDivisorMass A^3 := by ring

set_option maxHeartbeats 850000 in
private theorem axisTwo_diag_point_bound
    (ρ : Fin J → ℕ) (β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ)
    (hr : r ≤ a+1) (hodd : r+a=2*k+1) (hroom : e+d+a=N)
    (hρ : ∀ i, 0 < ρ i)
    {H π : K[X]} (Hm : IsMonicOfDegree H (N+1))
    (hπ : π∈monicIrredFinsetK K r)
    (D : MonicDegK K d) (A : MonicDegK K (N-d)) (M : MonicDegK K e)
    (hdvd : M.val∣D.val*A.val+H)
    (hp : 1 ≤ compactWitnessDensity ρ M.val * (N:ℝ)^(2*J))
    (hβ : ‖β M.val‖ ≤ compactDivisorMass M.val ^ 2)
    (htag : ‖tag D.val A.val‖ ≤ compactDivisorMass D.val ^ 2 * compactDivisorMass A.val ^ 3) :
    axisTwoDiagPoint ρ β tag H π M.val (sqfCoreK M.val) D.val A.val ≤
      (N:ℝ)^(6*J) * (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+H))^10 := by
  let Q := sqfCoreK M.val
  let S := sqPartK M.val
  obtain ⟨sm,qm,_,fac⟩ := sqPartK_props M.property.1
  have md : S.natDegree*2+Q.natDegree=e := by
    have hM' := M.property.2
    rw [fac,(sm.pow 2).natDegree_mul qm,natDegree_pow,Nat.mul_comm] at hM'
    exact hM'
  obtain ⟨pm,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hπ
  have hk : k ≤ a := by omega
  have hL : ((π*Q)*A.val).natDegree=2*(S.natDegree+Q.natDegree+k)+1 := by
    rw [(pm.mul qm).natDegree_mul A.property.1, pm.natDegree_mul qm, pd, A.property.2]
    change r+Q.natDegree+(N-d)=_
    omega
  obtain ⟨cm,cd,_⟩ := axisD_monic_and_deg_of_odd_prod (pm.mul qm) A.property.1 hL
  have hdec : ‖axisDivisorCount ρ M.val (axisD (π*Q) A.val)‖ ≤ (N:ℝ)^J :=
    compact_axis_divisor_mass ⟨cd,cm⟩ hρ
      (fun i => (Nat.div_le_self ..).trans (by omega)) M.val
  have hx : ‖if π∣M.val*A.val*H then (0:ℂ) else axisDivisorCount ρ M.val (axisD (π*Q) A.val)‖ ≤
      (N:ℝ)^J := by
    split
    · simp
    · exact hdec
  let p := compactWitnessDensity ρ M.val
  have hp0 : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hpI : 1/p ≤ (N:ℝ)^(2*J) := (div_le_iff₀ hp0).mpr (by rwa [mul_comm])
  let t := compactDivisorMass (K:=K)
  let F := D.val*A.val
  have fm : F.Monic := D.property.1.mul A.property.1
  have fn : F.natDegree = N := by
    unfold F
    rw [D.property.1.natDegree_mul A.property.1,D.property.2,A.property.2]
    omega
  have fg : F+H ≠ 0 := by
    apply (axisOne_shift_degree (show F.IsMonicOfDegree N from ⟨fn,fm⟩) Hm).ne_zero
  have hβ' : ‖β M.val‖ ≤ t (F+H)^2 :=
    hβ.trans (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (compactDivisorMass_mono hdvd fg) _)
  have tF : 0 ≤ t F := compactDivisorMass_nonneg _
  have tG : 0 ≤ t (F+H) := compactDivisorMass_nonneg _
  have n0 : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have dD : D.val∣F := dvd_mul_right _ _
  have dA : A.val∣F := dvd_mul_left _ _
  have hTag' : ‖tag D.val A.val‖ ≤ t F ^ 5 := by
    refine htag.trans ((mul_le_mul
      (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (compactDivisorMass_mono dD fm.ne_zero) _)
      (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (compactDivisorMass_mono dA fm.ne_zero) _)
      (pow_nonneg (compactDivisorMass_nonneg _) _) (sq_nonneg _)).trans_eq ?_)
    rw [←pow_add]
  have hμ : ‖(muK A.val : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast abs_muK_le_one A.val
  let X : ℂ := if π∣M.val*A.val*H then 0 else axisDivisorCount ρ M.val (axisD (π*Q) A.val)
  change ‖β M.val*(muK A.val:ℂ)*tag D.val A.val*X/(p:ℂ)‖^2 ≤
    (N:ℝ)^(6*J)*(t F*t (F+H))^10
  rw [norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp0,div_eq_mul_one_div]
  have b0 := (mul_le_of_le_one_right (norm_nonneg (β M.val)) hμ).trans hβ'
  have b1 := mul_le_mul b0 hTag' (norm_nonneg _) (sq_nonneg _)
  have b1n : 0 ≤ t (F+H)^2*t F^5 := mul_nonneg (sq_nonneg _) (pow_nonneg tF _)
  have b2 := mul_le_mul b1 (show ‖X‖ ≤ (N:ℝ)^J from hx) (norm_nonneg _) b1n
  have b2n : 0 ≤ t (F+H)^2*t F^5*(N:ℝ)^J := mul_nonneg b1n (pow_nonneg n0 _)
  have b3 := mul_le_mul b2 hpI (one_div_nonneg.mpr hp0.le) b2n
  have bn : 0 ≤ ‖β M.val‖*‖(muK A.val:ℂ)‖*‖tag D.val A.val‖*‖X‖*(1/p) := by
    exact mul_nonneg (by positivity) (one_div_nonneg.mpr hp0.le)
  refine (pow_le_pow_left₀ bn b3 2).trans ?_
  have hg1 := compactDivisorMass_one_le fg
  calc
    _ = (N:ℝ)^(6*J)*(t F^10*t (F+H)^4) := by
      rw [show 6*J=(J+2*J)*2 by omega,
        pow_mul (N:ℝ) (J+2*J) 2,pow_add (N:ℝ) J (2*J)]
      ring
    _ ≤ (N:ℝ)^(6*J)*(t F*t (F+H))^10 := by
      rw [mul_pow]
      have hP := pow_le_pow_right₀ hg1 (by decide : 4≤10)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP (pow_nonneg tF _)) (pow_nonneg n0 _)

set_option maxHeartbeats 850000 in
/-- Uniform actual diagonal moment at each fixed auxiliary prime. The
\(q\) is solely the larger-degree shifted-divisor moment, and all powers
of \(N\) are harmless in the exponentially thin diagonal. -/
theorem axisTwo_diag_moment (ρ : Fin J → ℕ) (S : Finset ℕ)
    (α β : K[X]→ℂ) (L : K[X]→Finset K[X]) (ξ : K[X]→K[X]→ℂ)
    (hroom : e+d+a=N) (hs : ∀ b∈S,2*b≤e)
    (hr : r ≤ a+1) (hodd : r+a=2*k+1) (hρ : ∀ i, 0 < ρ i)
    {H π : K[X]} (Hm : IsMonicOfDegree H (N+1)) (hπ : π∈monicIrredFinsetK K r)
    (hW : BrunAxisWeights (N+1-e) e z α β L ξ)
    (hp : ∀ M∈compactAxisKept K e S,
      1 ≤ compactWitnessDensity ρ M.val * (N:ℝ)^(2*J)) :
    axisTwoDiagSum ρ S e d a β (compactAxisShortTag L ξ) H π / (qK K:ℝ)^(e+d+a) ≤
      (qK K:ℝ)*(N:ℝ)^(6*J)*((N:ℝ)+2)^(2^24-1:ℕ) := by
  let R := compactAxisKept K e S
  let T (D A : K[X]) := compactDivisorMass (D*A)*compactDivisorMass (D*A+H)
  let w (M D A _ : K[X]) :=
    axisTwoDiagPoint ρ β (compactAxisShortTag L ξ) H π M (sqfCoreK M) D A
  let g (_M D A _B : K[X]) := T D A^10
  have hde : d+e≤N := by omega
  have hlocal (D : MonicDegK K d) (A : MonicDegK K (N-d))
      (M : MonicDegK K e) (hM : M∈axisTwoTrueModuli R H D.val A.val) :
      w M.val D.val A.val ((D.val*A.val+H)/ₘ M.val) ≤
        (N:ℝ)^(6*J)*g M.val D.val A.val ((D.val*A.val+H)/ₘ M.val) :=
    axisTwo_diag_point_bound ρ β (compactAxisShortTag L ξ) hr hodd hroom hρ
      Hm hπ D A M (mem_filter.mp hM).2.2 (hp M (mem_filter.mp hM).1)
      (hW.2.1 M)
      (axisTwo_diag_short_tag L ξ (fun D E hE => (hW.2.2.1 D E hE).1)
        hW.2.2.2 A.property.1.ne_zero)
  rw [axisTwo_diag_eq_trueRows ρ S β (compactAxisShortTag L ξ) H π hroom hs, hroom]
  change axisTwoTrueRows N d H R w / (qK K:ℝ)^N ≤ _
  have hb : axisTwoTrueRows N d H R w ≤ (N:ℝ)^(6*J)*axisTwoTrueRows N d H R g := by
    rw [axisTwo_trueRows_swap Hm.monic Hm.natDegree_eq hde,
      axisTwo_trueRows_swap Hm.monic Hm.natDegree_eq hde]
    simp only [mul_sum]
    exact sum_le_sum fun D _ => sum_le_sum fun A _ => sum_le_sum fun M hM => hlocal D A M hM
  have hG := axisTwo_trueRows_moment Hm.monic Hm.natDegree_eq hde R 10 g (fun _ _ _ _ => le_rfl)
  apply (div_le_iff₀ (pow_pos qK_cast_pos _)).mpr
  refine (hb.trans (mul_le_mul_of_nonneg_left hG (by positivity))).trans_eq ?_
  change (N:ℝ)^(6*J)*(((N:ℝ)+2)^(2^24-1:ℕ)*(qK K:ℝ)^(N+1))=_
  rw [pow_succ (qK K:ℝ) N]
  exact (show ∀ x y z q : ℝ,x*(y*(z*q))=q*x*y*z by intros; ring) _ _ _ _

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.axisTwoDiagPoint
#print axioms SuperPolyChar2.Part64.axisTwo_diag_eq_trueRows
#print axioms SuperPolyChar2.Part64.axisTwo_diag_moment

