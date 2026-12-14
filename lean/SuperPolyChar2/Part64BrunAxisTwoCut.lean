import SuperPolyChar2.Part64BrunAxisTwoInsert
import SuperPolyChar2.Part63CompactAxisOuter

/-! Polynomial alpha clipping and the actual long-mode square cutoff. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part34 Part36b1b Part46f Part32a
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology BigOperators
noncomputable section
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {N d e J : ℕ} {H : K[X]}

omit [CharP K 2] in
theorem axisTwo_trueRows_norm_le (R : Finset (MonicDegK K e))
    (w : K[X]→K[X]→K[X]→K[X]→ℂ) :
    ‖axisTwoTrueRows N d H R w‖ ≤ axisTwoTrueRows N d H R (fun M D A B => ‖w M D A B‖) := by
  unfold axisTwoTrueRows
  refine (norm_sum_le _ _).trans <| sum_le_sum fun M _ => ?_
  refine (norm_sum_le _ _).trans <| sum_le_sum fun D _ => ?_
  by_cases h : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
  · rw [ite_eq_left h,ite_eq_left h]
    exact norm_sum_le _ _
  · rw [ite_eq_right h,ite_eq_right h,norm_zero]

omit [CharP K 2] in
private theorem gb_axisTwo_rows_scale (R : Finset (MonicDegK K e)) (c : ℝ)
    (w : K[X]→K[X]→K[X]→K[X]→ℝ) :
    axisTwoTrueRows N d H R w*c =
      axisTwoTrueRows N d H R (fun M D A B => w M D A B*c) := by
  unfold axisTwoTrueRows
  simp only [sum_mul]
  refine sum_congr rfl fun M _ => sum_congr rfl fun D _ => ?_
  by_cases h : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
  · rw [ite_eq_left h,ite_eq_left h,sum_mul]
  · simp [h]

set_option maxHeartbeats 850000 in
omit [CharP K 2] in
theorem axisTwo_trueCoeff_bound (hm : H.Monic) (hH : H.natDegree=N+1) (hde : d+e≤N)
    (R : Finset (MonicDegK K e)) (C : ℕ) (α β : K[X]→ℂ)
    (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ)
    (hα : ∀ B : MonicDegK K (N+1-e), ‖α B.val‖ ≤ compactDivisorMass B.val^C)
    (hβ : ∀ M : MonicDegK K e, ‖β M.val‖ ≤ compactDivisorMass M.val^C)
    (hL : ∀ D E, E∈L D → E.Monic)
    (hγ : ∀ D E, E∈L D → ‖γ D E‖ ≤ compactDivisorMass D^C * compactDivisorMass E^C)
    (D : MonicDegK K d) (A : MonicDegK K (N-d))
    (M : MonicDegK K e) (hM : M∈axisTwoTrueModuli R H D.val A.val) :
    let F := D.val*A.val
    let G := F+H
    let B := G /ₘ M.val
    let T := compactDivisorMass F * compactDivisorMass G
    ‖axisTwoTrueCoeff H α β (compactAxisShortTag L γ) M.val D.val A.val B‖ ≤ T^(4*C+1) ∧
      ‖α B‖ ≤ T^C := by
  let τ := compactDivisorMass (K:=K)
  let F := D.val*A.val
  let G := F+H
  let B := G /ₘ M.val
  let T := τ F*τ G
  change ‖axisTwoTrueCoeff H α β (compactAxisShortTag L γ) M.val D.val A.val B‖ ≤ T^(4*C+1) ∧
    ‖α B‖ ≤ T^C
  have hF : IsMonicOfDegree F N := by
    refine ⟨?_,D.property.1.mul A.property.1⟩
    dsimp only [F]
    rw [D.property.1.natDegree_mul A.property.1,D.property.2,A.property.2]
    omega
  have hG := axisOne_shift_degree hF (show IsMonicOfDegree H (N+1) from ⟨hH,hm⟩)
  have hdv : M.val∣G := by
    rw [axisTwoTrueModuli,mem_filter] at hM
    exact hM.2.2
  obtain ⟨hb,hB,_⟩ := compactBrun_quotient hG.monic M.property.1 hdv
  have hBdeg : B.natDegree=N+1-e := by
    change (G /ₘ M.val).natDegree=N+1-e
    rw [natDegree_divByMonic _ M.property.1]
    have hgdeg : G.natDegree=N+1 := hG.natDegree_eq
    rw [hgdeg,M.property.2]
  have hTF : τ F ≤ T := le_mul_of_one_le_right (compactDivisorMass_nonneg _) (compactDivisorMass_one_le hG.ne_zero)
  have hTG : τ G ≤ T := le_mul_of_one_le_left (compactDivisorMass_nonneg _) (compactDivisorMass_one_le hF.ne_zero)
  have hT : 0 ≤ T := (compactDivisorMass_nonneg _).trans hTF
  have hl (X : K[X]) (hX : X∣F) : τ X ≤ T := (compactDivisorMass_mono hX hF.ne_zero).trans hTF
  have hr (X : K[X]) (hX : X∣G) : τ X ≤ T := (compactDivisorMass_mono hX hG.ne_zero).trans hTG
  have hα' : ‖α B‖ ≤ T^C := (hα ⟨B,hb,hBdeg⟩).trans
    (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (hr _ ⟨M.val,by rw [mul_comm]; exact hB.symm⟩) _)
  have hβ' : ‖β M.val‖ ≤ T^C := (hβ M).trans
    (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (hr _ hdv) _)
  let S := (L D.val).filter (fun E => E∣A.val)
  have hS : S ⊆ monicDivisorsK A.val := by
    intro E hE
    exact (mem_monicDivisorsK A.property.1.ne_zero).mpr
      ⟨hL D.val E (mem_filter.mp hE).1,(mem_filter.mp hE).2⟩
  have hlabel (E : K[X]) (hE : E∈S) : τ E ≤ T :=
    hl E ((mem_filter.mp hE).2.trans (dvd_mul_left A.val D.val))
  have htag : ‖compactAxisShortTag L γ D.val A.val‖ ≤ T^(2*C+1) := by
    refine (norm_sum_le _ _).trans ?_
    refine (compact_axis_short_tag_norm (M:=D.val) S γ (hl D.val (dvd_mul_right ..))
      hlabel (fun E hE => hγ D.val E (mem_filter.mp hE).1)).trans ?_
    have he : (S.card:ℝ) ≤ τ A.val := by
      unfold τ compactDivisorMass
      exact_mod_cast (card_le_card hS)
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (he.trans (hl A.val (dvd_mul_left ..))) (pow_nonneg hT _)
  refine ⟨?_,hα'⟩
  unfold axisTwoTrueCoeff
  split
  · have hμ : ‖(muK A.val:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast abs_muK_le_one A.val
    simp only [norm_mul]
    have hβμ := (mul_le_mul_of_nonneg_left hμ (norm_nonneg (β M.val))).trans (by simpa only [mul_one] using hβ')
    have hβμG := mul_le_mul hβμ htag (norm_nonneg _) (pow_nonneg hT _)
    exact (mul_le_mul hα' hβμG (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)) (pow_nonneg hT _)).trans_eq (by
        rw [←pow_add,←pow_add]
        congr 1
        omega)
  · exact (norm_zero.trans_le (pow_nonneg hT _))

def axisTwoClipPower (B C : ℕ) : ℕ :=
  2*(2^((5*C+3)*2)-1)+B+2

omit [CharP K 2] in
private theorem gb_axisTwo_rows_sub (R : Finset (MonicDegK K e))
    (f g : K[X]→K[X]→K[X]→K[X]→ℂ) :
    axisTwoTrueRows N d H R f - axisTwoTrueRows N d H R g =
      axisTwoTrueRows N d H R (fun M D A B => f M D A B - g M D A B) := by
  unfold axisTwoTrueRows
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun M _ => ?_
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun D _ => ?_
  by_cases h : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,sum_sub_distrib]
  · simp [h]

set_option maxHeartbeats 1500000 in
theorem axisTwo_clip_error (hm : H.Monic) (hH : H.natDegree=N+1) (hde : d+e≤N)
    (hn : 2 ≤ N) (hq : qK K ≤ N) (R : Finset (MonicDegK K e)) (C B : ℕ)
    (α β : K[X]→ℂ) (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ)
    (hα : ∀ B : MonicDegK K (N+1-e), ‖α B.val‖ ≤ compactDivisorMass B.val^C)
    (hβ : ∀ M : MonicDegK K e, ‖β M.val‖ ≤ compactDivisorMass M.val^C)
    (hL : ∀ D E, E∈L D → E.Monic)
    (hγ : ∀ D E, E∈L D → ‖γ D E‖ ≤ compactDivisorMass D^C * compactDivisorMass E^C) :
    ‖(axisTwoTrueRows N d H R (axisTwoTrueCoeff H α β (compactAxisShortTag L γ)) -
      axisTwoTrueRows N d H R
        (axisTwoTrueCoeff H (compactAxisAlphaClip N (axisTwoClipPower B C) α) β
          (compactAxisShortTag L γ))) / (qK K:ℂ)^N‖ * (N:ℝ)^B ≤ 1 := by
  let p := axisTwoClipPower B C
  let tag := compactAxisShortTag L γ
  let f := fun M D A B =>
    axisTwoTrueCoeff H α β tag M D A B - axisTwoTrueCoeff H (compactAxisAlphaClip N p α) β tag M D A B
  have hpoint (D : MonicDegK K d) (A : MonicDegK K (N-d))
      (M : MonicDegK K e) (hM : M∈axisTwoTrueModuli R H D.val A.val) :
      ‖f M.val D.val A.val ((D.val*A.val+H)/ₘ M.val)‖*(N:ℝ)^p ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+H))^(5*C+1) := by
    let BB := (D.val*A.val+H)/ₘ M.val
    let T := compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+H)
    have ht : 0 ≤ T := mul_nonneg (compactDivisorMass_nonneg _) (compactDivisorMass_nonneg _)
    obtain ⟨hA,hB⟩ := axisTwo_trueCoeff_bound hm hH hde R C α β L γ hα hβ hL hγ D A M hM
    change ‖axisTwoTrueCoeff H α β tag M.val D.val A.val BB‖ ≤ T^(4*C+1) at hA
    change ‖α BB‖ ≤ T^C at hB
    change ‖f M.val D.val A.val BB‖*(N:ℝ)^p ≤ T^(5*C+1)
    by_cases hc : (N:ℝ)^p < ‖α BB‖
    · have hclip : axisTwoTrueCoeff H (compactAxisAlphaClip N p α) β tag M.val D.val A.val BB = 0 := by
        simp [axisTwoTrueCoeff,compactAxisAlphaClip,hc]
      dsimp only [f]
      rw [hclip,sub_zero]
      exact (mul_le_mul hA (hc.le.trans hB) (by positivity) (pow_nonneg ht _)).trans_eq (by
        rw [←pow_add]
        congr 1
        omega)
    · have hclip : axisTwoTrueCoeff H (compactAxisAlphaClip N p α) β tag M.val D.val A.val BB =
          axisTwoTrueCoeff H α β tag M.val D.val A.val BB := by
        simp only [axisTwoTrueCoeff,compactAxisAlphaClip,ite_eq_right hc]
      dsimp only [f]
      rw [hclip,sub_self,norm_zero,zero_mul]
      exact pow_nonneg ht _
  have hh := axisTwo_trueRows_moment hm hH hde R (5*C+1)
    (fun M D A B => ‖f M D A B‖*(N:ℝ)^p) hpoint
  let q : ℝ := qK K
  let E := 2^((5*C+3)*2)-1
  have hp : p=2*E+B+2 := rfl
  have hq0 : 0 < q := qK_cast_pos
  have hqN : q ≤ N := by dsimp only [q]; exact_mod_cast hq
  have hn' : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (0:ℝ) < N := by linarith
  have hP : ((N:ℝ)+2)^E ≤ (N:ℝ)^(2*E) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  change axisTwoTrueRows N d H R (fun M D A B => ‖f M D A B‖*(N:ℝ)^p) ≤
    ((N:ℝ)+2)^E*q^(N+1) at hh
  rw [←gb_axisTwo_rows_scale] at hh
  rw [gb_axisTwo_rows_sub R]
  change ‖axisTwoTrueRows N d H R f/(qK K:ℂ)^N‖*(N:ℝ)^B ≤ 1
  rw [norm_div,norm_pow,Complex.norm_natCast,div_mul_eq_mul_div]
  apply (div_le_iff₀ (pow_pos hq0 _)).mpr
  rw [one_mul]
  apply le_of_mul_le_mul_right _ (pow_pos hn0 (2*E+2))
  calc
    _ = ‖axisTwoTrueRows N d H R f‖*(N:ℝ)^p := by
      rw [mul_assoc,←pow_add,hp,show B+(2*E+2)=2*E+B+2 by omega]
    _ ≤ axisTwoTrueRows N d H R (fun M D A B => ‖f M D A B‖)*(N:ℝ)^p :=
      mul_le_mul_of_nonneg_right (axisTwo_trueRows_norm_le R f) (by positivity)
    _ ≤ ((N:ℝ)+2)^E*q^(N+1) := hh
    _ ≤ (N:ℝ)^(2*E)*q^(N+1) := mul_le_mul_of_nonneg_right hP (by positivity)
    _ ≤ q^N*(N:ℝ)^(2*E+2) := by
      have ht : q ≤ (N:ℝ)^2 := hqN.trans (by nlinarith)
      calc
        _ = ((N:ℝ)^(2*E)*q^N)*q := by rw [pow_succ q N,mul_assoc]
        _ ≤ ((N:ℝ)^(2*E)*q^N)*(N:ℝ)^2 := mul_le_mul_of_nonneg_left ht (by positivity)
        _ = _ := by rw [pow_add (N:ℝ) (2*E) 2]; ring

/-- Canonical set of kept square-part degrees. The displayed extra one
is the class coordinate reserved for traces. -/
def axisTwoSquareModes (N d e : ℕ) : Finset ℕ :=
  (range ((Nat.clog 2 N)^2+1)).filter fun b => 2*b+(d+1) ≤ e

theorem axisTwo_square_mode_fit {b : ℕ} (hb : b ∈ axisTwoSquareModes N d e) : 2*b+d+1 ≤ e := by
  have hh := (mem_filter.mp hb).2
  omega

private theorem gb_axisTwo_rows_card (hm : H.Monic) (hH : H.natDegree=N+1) (hde : d+e≤N)
    (R : Finset (MonicDegK K e)) :
    axisTwoTrueRows N d H R (fun _ _ _ _ => (1:ℝ)) ≤ (R.card:ℝ)*(qK K:ℝ)^(N-e) := by

  unfold axisTwoTrueRows
  calc
    _ ≤ ∑ M∈R, ∑ _D : MonicDegK K d,(qK K:ℝ)^(N-e-d) := by
      refine sum_le_sum fun M _ => sum_le_sum fun D _ => ?_
      by_cases hc : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
      · rw [ite_eq_left hc,axisTwo_A_B_reindex hm hH D M hde (fun _ _ => (1:ℝ))]
        have hcount := Part33a.card_monicDegK_ap_dvd (N:=N-d) (Q:=D.val) (D:=M.val) (C:=H)
          M.property.1 hc.1.symm (by rw [M.property.2];omega)
        change (axisTwoARows M.val D.val H (N-d)).card = _ at hcount
        rw [sum_const,nsmul_eq_mul,mul_one,hcount,M.property.2,Nat.cast_pow]
        rw [show N-d-e=N-e-d by omega]
      · rw [ite_eq_right hc]
        positivity
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,card_univ,card_monicDegK,Nat.cast_pow,←pow_add]
      rw [show d+(N-e-d)=N-e by omega]

set_option maxHeartbeats 1500000 in
theorem axisTwo_square_error (hm : H.Monic) (hH : H.natDegree=N+1) (hde : d+e≤N)
    (hn : 2 ≤ N) (hq : qK K ≤ N)
    (hgap : 3*(Nat.clog 2 N)^2+d≤e) (c B : ℕ)
    (hlarge : 2^(2*(2*(2^((c+2)*2)-1)+2*B+2)+1) ≤ N)
    (w : K[X]→K[X]→K[X]→K[X]→ℂ)
    (hw : ∀ (D : MonicDegK K d) (A : MonicDegK K (N-d))
      (M : MonicDegK K e), M∈axisTwoTrueModuli (univ : Finset (MonicDegK K e)) H D.val A.val →
      ‖w M.val D.val A.val ((D.val*A.val+H)/ₘ M.val)‖^2 ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+H))^c) :
    ‖(axisTwoTrueRows N d H (univ : Finset (MonicDegK K e)) w -
      axisTwoTrueRows N d H (compactAxisKept K e (axisTwoSquareModes N d e)) w) /
      (qK K:ℂ)^N‖*(N:ℝ)^B ≤ 1 := by
  let u := Nat.clog 2 N
  let R := compactAxisBadSquare K e (u^2)
  let E := 2^((c+2)*2)-1
  let q : ℝ := qK K
  let S := axisTwoSquareModes N d e
  let Q := (univ : Finset (MonicDegK K e))
  let G (M : MonicDegK K e) :=
    ∑ D : MonicDegK K d, if IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H then
      ∑ B∈axisTwoBRows M.val D.val H (N+1-e),w M.val D.val ((M.val*B.val+H)/ₘ D.val) B.val
      else 0
  have hu : 1 ≤ u := Nat.clog_pos (by decide) hn
  have ht : 2*u^2+(d+1) ≤ e := by
    have hu2 : 1 ≤ u^2 := one_le_pow₀ hu
    change 3*u^2+d ≤ e at hgap
    omega
  have hcut : compactAxisKept K e S = Q \ R := compact_axis_kept_eq K ht
  have hsub := sum_sdiff (f:=G) (subset_univ R)
  have hDiff : axisTwoTrueRows N d H Q w -
      axisTwoTrueRows N d H (compactAxisKept K e S) w = axisTwoTrueRows N d H R w := by
    unfold axisTwoTrueRows
    rw [hcut]
    change (∑ M∈Q,G M) - (∑ M∈Q \ R,G M) = _
    rw [←hsub,add_sub_cancel_left]
  have hA := axisTwo_trueRows_moment hm hH hde R c (fun M D A B => ‖w M D A B‖^2)
    (fun D A M hm => hw D A M (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2⟩))
  have hCS := axisTwo_trueRows_mul_cs (N:=N) (d:=d) (H:=H) R w (fun _ _ _ _ => 1)
  simp only [mul_one,norm_one,one_pow] at hCS
  have q0 : 0 < q := qK_cast_pos
  have hvc := gb_axisTwo_rows_card hm hH hde R
  have hcard : (R.card:ℝ) ≤ ((e:ℝ)+1)*q^e/q^(u^2) := by
    apply (le_div_iff₀ (pow_pos q0 _)).mpr
    dsimp only [q]
    exact_mod_cast compact_axis_bad_square_card K e (u^2)
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hn
  have N0 : 0 < (N:ℝ) := by linarith
  have hC : (R.card:ℝ)*q^(N-e) ≤ ((e:ℝ)+1)*q^N/q^(u^2) := by
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    rw [div_mul_eq_mul_div, mul_assoc,←pow_add,show e+(N-e)=N by omega]
  have hCS' : ‖axisTwoTrueRows N d H R w‖^2 ≤
      (((N:ℝ)+2)^E*q^(N+1))*(((e:ℝ)+1)*q^N/q^(u^2)) := by
    refine hCS.trans (mul_le_mul hA (hvc.trans hC) ?_ (by positivity))
    unfold axisTwoTrueRows
    refine sum_nonneg fun M _ => sum_nonneg fun D _ => ?_
    split
    · exact sum_nonneg fun _ _ => zero_le_one
    · exact le_rfl
  have hsc : ((N:ℝ)+1)^(2*E+2*B+2) ≤ q^(u^2) := by
    change _ ≤ (qK K:ℝ)^(u^2)
    exact_mod_cast compact_axis_clog_square_absorb (two_le_qK (K:=K)) hlarge
  have he' : (e:ℝ)+1 ≤ (N:ℝ)+1 := by exact_mod_cast (show e+1≤N+1 by omega)
  have hq' : q ≤ (N:ℝ)+1 := by dsimp only [q]; exact_mod_cast hq.trans (Nat.le_succ N)
  have hp2 : ((N:ℝ)+2)^E ≤ ((N:ℝ)+1)^(2*E) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have hpB : (N:ℝ)^(2*B) ≤ ((N:ℝ)+1)^(2*B) := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [hDiff,norm_div,norm_pow,Complex.norm_natCast,div_mul_eq_mul_div]
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow,div_pow,mul_pow,←pow_mul, Nat.mul_comm B 2,div_le_one (by positivity : 0 < (q^N)^2)]
  calc
    _ ≤ (((N:ℝ)+2)^E*q^(N+1))*(((e:ℝ)+1)*q^N/q^(u^2))*(N:ℝ)^(2*B) :=
      mul_le_mul_of_nonneg_right hCS' (by positivity)
    _ = (q^N)^2 * ((((N:ℝ)+2)^E*q)*((e:ℝ)+1)*(N:ℝ)^(2*B)/q^(u^2)) := by
      rw [pow_succ q N]
      ring
    _ ≤ (q^N)^2*1 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply (div_le_one (pow_pos q0 _)).mpr
      apply le_trans _ hsc
      rw [show 2*E+2*B+2=2*E+1+1+2*B by omega]
      simp only [pow_add,pow_one]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul hp2 hq' q0.le (by positivity)) he' (by positivity) (by positivity))
        hpB (by positivity) (by positivity)
    _ = _ := mul_one _

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.axisTwo_trueRows_norm_le
#print axioms SuperPolyChar2.Part64.axisTwo_trueCoeff_bound
#print axioms SuperPolyChar2.Part64.axisTwo_clip_error
#print axioms SuperPolyChar2.Part64.axisTwo_square_mode_fit
#print axioms SuperPolyChar2.Part64.axisTwo_square_error
