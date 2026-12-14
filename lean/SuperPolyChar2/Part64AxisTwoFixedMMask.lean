
import SuperPolyChar2.Part64AxisTwoAuxiliaryPrime
import SuperPolyChar2.Part64AxisTwoFixedMReindex

/-! The witness mask only charges axes dividing the two actual shifts. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J : ℕ}
attribute [local instance] fintypeMonicDegK
set_option maxHeartbeats 1500000

def axisTwoWeight (ρ : Fin J → ℕ) (r : ℕ) (s Q H A : K[X]) : ℂ :=
  (∑ π∈monicIrredFinsetK K r,
      if π∣(s^2*Q)*A*H then 0 else axisDivisorCount ρ (s^2*Q) (axisD (π*Q) A)) /
    ((Iq K r:ℂ)*(compactWitnessDensity ρ (s^2*Q):ℂ))

theorem axisTwo_weight_agrees (ρ : Fin J → ℕ) (r : ℕ) (s Q H E X₀ : K[X]) :
    axisTwoWeight ρ r s Q H (s^2*Q*X₀+E)=compactAxisWeight ρ r s Q H E X₀ := by
  rw [compactAxisWeight_eq]
  rfl

def axisTwoMaskBudget (ρ : Fin J → ℕ) (r : ℕ) (s Q H h : K[X]) (L : ℝ) : ℝ :=
  ((H.natDegree+h.natDegree:ℕ):ℝ)*L /
    ((Iq K r:ℝ)*compactWitnessDensity ρ (s^2*Q))

theorem axisTwo_mask_change {ρ : Fin J → ℕ} {r : ℕ} {s Q H h A : K[X]}
    (hr : 0 < r) (hH : H≠0) (hh : h≠0)
    (hp : 0 < compactWitnessDensity ρ (s^2*Q)) {L : ℝ} (hL : 0≤L)
    (cap : ∀ π∈monicIrredFinsetK K r, ‖axisDivisorCount ρ (s^2*Q) (axisD (π*Q) A)‖≤L) :
    ‖axisTwoWeight ρ r s Q H A-axisTwoWeight ρ r s Q h A‖ ≤
      axisTwoMaskBudget ρ r s Q H h L := by
  let S := monicIrredFinsetK K r
  let bad := S.filter fun π => π∣H*h
  let P := (s^2*Q)*A
  let V (π : K[X]) := axisDivisorCount ρ (s^2*Q) (axisD (π*Q) A)
  let f (π : K[X]) := (if π∣P*H then 0 else V π)-(if π∣P*h then 0 else V π)
  have zero (π : K[X]) (hπ : π∈S) (hbad : π∉bad) : f π=0 := by
    have hd : ¬π∣H*h := fun d => hbad (mem_filter.mpr ⟨hπ,d⟩)
    have ht : ¬π∣H := fun a => hd (dvd_mul_of_dvd_left a h)
    have ht' : ¬π∣h := fun a => hd (dvd_mul_of_dvd_right a H)
    have pr := (mem_monicIrredFinsetK_iff.mp hπ).2.1.prime
    simp only [f,pr.dvd_mul,ht,ht',or_false,sub_self]
  have Hb : (bad.card:ℝ) ≤ ((H.natDegree+h.natDegree:ℕ):ℝ) := by
    have h1 := Part33a.card_irred_dvd_le (mul_ne_zero hH hh) hr
    rw [natDegree_mul hH hh] at h1
    exact_mod_cast h1.trans (Nat.div_le_self ..)
  have row : ∀ π∈bad, ‖f π‖≤L := by
    intro π hπ
    have hc := cap π (mem_filter.mp hπ).1
    change ‖V π‖≤L at hc
    unfold f
    split <;> split <;>
      first | simpa only [sub_zero,zero_sub,norm_neg,sub_self,norm_zero] using hc
            | simpa only [sub_zero,zero_sub,norm_neg,sub_self,norm_zero] using hL
  have normB : ‖∑ π∈S,f π‖≤((H.natDegree+h.natDegree:ℕ):ℝ)*L := by
    rw [←sum_subset (filter_subset _ _) zero]
    refine (norm_sum_le _ _).trans ((sum_le_sum row).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right Hb hL
  unfold axisTwoWeight axisTwoMaskBudget
  rw [←sub_div,←sum_sub_distrib,norm_div,norm_mul,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  exact div_le_div_of_nonneg_right normB (by positivity)

def axisTwoWError (ρ : Fin J → ℕ) (r : ℕ) (s Q H : K[X]) (d a : ℕ) : ℝ :=
  ∑ D∈compactShortSide (s^2*Q) H d,
    ∑ A∈axisTwoARows (s^2*Q) D H ((s^2*Q).natDegree+a),
      ‖axisTwoWeight ρ r s Q H A.val-1‖^2


private theorem axisTwo_mask_point {f g : ℂ} {z : ℝ} (W : ‖f-g‖≤z) :
    ‖f-1‖^2≤2*‖g-1‖^2+2*z^2 := by
  have h := norm_add_le (f-g) (g-1)
  rw [show (f-g)+(g-1)=f-1 by ring] at h
  have u := h.trans (add_le_add W le_rfl)
  exact (pow_le_pow_left₀ (norm_nonneg _) u 2).trans (by nlinarith [sq_nonneg (z-‖g-1‖)])

private theorem axisTwo_mask_sums {ι T : Type*} [Fintype T]
    {S U : Finset ι} (sub : S⊆U) {B z : ℝ}
    (hc : (S.card:ℝ)≤B) {f g : ι→T→ℂ}
    (W : ∀ i∈S,∀ j,‖f i j-g i j‖≤z) :
    (∑ i∈S,∑ j : T,‖f i j-1‖^2) ≤
      2*(∑ i∈U,∑ j : T,‖g i j-1‖^2)+2*((Fintype.card T:ℝ)*B)*z^2 := by
  let Q (i : ι) := ∑ j : T,‖g i j-1‖^2
  calc
    _ ≤ ∑ i∈S,∑ j : T,(2*‖g i j-1‖^2+2*z^2) :=
        sum_le_sum (fun i hi => sum_le_sum (fun j _ => axisTwo_mask_point (W i hi j)))
    _ = 2*(∑ i∈S,Q i)+2*((Fintype.card T:ℝ)*(S.card:ℝ))*z^2 := by
      simp only [sum_add_distrib,←mul_sum,Q,sum_const,nsmul_eq_mul,card_univ]
      ring
    _ ≤ _ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg sub (f:=Q) (fun _ _ _ => by unfold Q;positivity)) (by norm_num)
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity)) (by norm_num))
          (sq_nonneg z)

/-- Exact P6 comparison: the left side is the true moving target box.
The lower-degree prime lift on the right is chosen once, for this
fixed M, with the full short degree d left inside the sum. -/
theorem axisTwo_w_fixedM_compare {ρ : Fin J → ℕ} {r d a : ℕ} {s Q H h : K[X]}
    (hs : s.Monic) (hq : Q.Monic) (hr : 0 < r) (hH : H≠0) (hi : Irreducible h)
    (hmod : s^2*Q∣h-H) (hd : d < h.natDegree) (he : (s^2*Q).natDegree < h.natDegree)
    (hroom : h.degree < (((s^2*Q).natDegree+d+a:ℕ):WithBot ℕ))
    (hp : 0 < compactWitnessDensity ρ (s^2*Q)) {L : ℝ} (hL : 0≤L)
    (cap : ∀ A : K[X], IsMonicOfDegree A ((s^2*Q).natDegree+a) →
      ∀ π∈monicIrredFinsetK K r,
        ‖axisDivisorCount ρ (s^2*Q) (axisD (π*Q) A)‖≤L) :
    axisTwoWError ρ r s Q H d a ≤ 2*compactWError ρ s Q h d a r +
      2*((qK K:ℝ)^a*(qK K:ℝ)^d)*(axisTwoMaskBudget ρ r s Q H h L)^2 := by
  let M := s^2*Q
  let e := M.natDegree
  let S := compactShortSide M H d
  let M' := compactShortSide M h d
  let z := axisTwoMaskBudget ρ r s Q H h L
  let E (D : K[X]) := (compactAxisLift M h D).2
  let F (D : K[X]) (X₀ : MonicDegK K a) := M*X₀.val+E D
  have mm : M.Monic := (hs.pow 2).mul hq
  have sub : S ⊆ M' := axisTwo_short_side_subset mm hi hd he
  have V (D : K[X]) (hD : D∈S) :
      ∀ X₀ : MonicDegK K a, IsMonicOfDegree (F D X₀) (e+a) := by
    obtain ⟨dm,mc,_⟩ := compactShortSide_mem.mp hD
    intro X₀
    have pd : (M*X₀.val).natDegree=e+a := by rw [mm.natDegree_mul X₀.property.1,X₀.property.2]
    have pm := mm.mul X₀.property.1
    have degreeE := (compact_axis_lift_stats mm dm mc hroom).2.2
    have lt : (E D).degree < (M*X₀.val).degree := by
      rw [degree_eq_natDegree pm.ne_zero,pd]
      exact degreeE
    exact ⟨(natDegree_add_eq_left_of_degree_lt lt).trans pd,pm.add_of_left lt⟩
  have eq (D : K[X]) (hD : D∈S) :
      (∑ A∈axisTwoARows M D H (e+a),‖axisTwoWeight ρ r s Q H A.val-1‖^2) =
        ∑ X₀ : MonicDegK K a,‖axisTwoWeight ρ r s Q H (F D X₀)-1‖^2 := by
    obtain ⟨dm,mc,_⟩ := compactShortSide_mem.mp hD
    exact axisTwo_A_native_row mm rfl dm mc hroom hmod (fun A => ‖axisTwoWeight ρ r s Q H A-1‖^2)

  have Torig : (∑ D∈M', ∑ X₀ : MonicDegK K a, ‖axisTwoWeight ρ r s Q h (F D X₀)-1‖^2)=
      compactWError ρ s Q h d a r := by
    unfold compactWError
    refine sum_congr rfl (fun D _ => sum_congr rfl (fun X₀ _ => ?_))
    change ‖axisTwoWeight ρ r s Q h (s^2*Q*X₀.val+(compactAxisLift (s^2*Q) h D).2)-1‖^2 = _
    rw [axisTwo_weight_agrees]
  have tB : (S.card:ℝ)≤(qK K:ℝ)^d := by
    exact_mod_cast compactShortSide_card M H d
  have tW := axisTwo_mask_sums sub tB
    (f:=fun D X₀ => axisTwoWeight ρ r s Q H (F D X₀))
    (g:=fun D X₀ => axisTwoWeight ρ r s Q h (F D X₀))
    (fun D hD X₀ => axisTwo_mask_change hr hH hi.ne_zero hp hL (cap _ (V D hD X₀)))
  rw [Torig,card_monicDegK,Nat.cast_pow] at tW
  unfold axisTwoWError
  exact (le_of_eq (sum_congr rfl eq)).trans tW

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.axisTwo_mask_change
#print axioms SuperPolyChar2.Part64.axisTwo_w_fixedM_compare
