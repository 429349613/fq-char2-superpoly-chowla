import SuperPolyChar2.Part64AxisOneGeometry
import SuperPolyChar2.Part63CompactAxisCoupled
import SuperPolyChar2.Part63CompactBrunReindex

/-!
# Actual source and unreindexed moments for Goldbach orientation one

All source gates are on the true polynomials `D,A,M,DA+H`, not on
the affine free variable. The divisor moment uses an injection into
the larger-degree monics, not a non-existent surjection to that box.
The explicit extra factor of `q` is accounted for before normalization.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Part63 Part36b1b Part34
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] {D M h : K[X]} {d l a : ℕ}
variable {W : Type*} [AddCommMonoid W]

/-- Original Orientation 1 polynomial sum; `α` includes the short-side
sign whenever this is specialized to an actual cofactor cell. -/
def axisOneSourceSum (n : ℕ) (h : K[X]) (d e : ℕ) (α β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) : ℂ :=
  ∑ D : MonicDegK K d, ∑ A : MonicDegK K (n-1-d),
    ∑ M ∈ (compactBrunDivs e (D.val*A.val+h)).filter
      (fun M => IsCoprime D.val M ∧ IsCoprime (D.val*M) h),
      if IsCoprime h A.val then
        β D.val * α A.val * (muK ((D.val*A.val+h)/ₘ M):ℂ) *
          tag M ((D.val*A.val+h)/ₘ M) else 0

omit [Fintype K] in
theorem axisOne_shift_degree {n : ℕ} {F : K[X]} (hF : IsMonicOfDegree F n)
    (hh : IsMonicOfDegree h (n+1)) : IsMonicOfDegree (F+h) (n+1) := by
  have hz : F.degree < h.degree := by
    rw [degree_eq_natDegree hF.ne_zero,degree_eq_natDegree hh.ne_zero,
      hF.natDegree_eq,hh.natDegree_eq,Nat.cast_lt]
    omega
  simpa only [add_comm F h] using
    (show IsMonicOfDegree (h+F) (n+1) from
      ⟨(natDegree_add_eq_left_of_degree_lt hz).trans hh.natDegree_eq,
        hh.monic.add_of_left hz⟩)

theorem axisOne_source_eq {n : ℕ} (hn : d+l≤n-1) (hpos : 1≤n)
    (hh : IsMonicOfDegree h n) (α β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) :
    axisOneSourceSum n h d l α β tag =
      compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l (n-1-d-l)
        (compactAxisCoupled h α β tag) := by
  unfold axisOneSourceSum compactAxisSourceSum
  rw [show l+(n-1-d-l)=n-1-d by omega]
  refine sum_congr rfl fun D _ => sum_congr rfl fun A _ => ?_
  have hn' : d+(n-1-d)+1=n := by omega
  have hprod : IsMonicOfDegree (D.val*A.val) (d+(n-1-d)) :=
    (show IsMonicOfDegree D.val d from ⟨D.property.2,D.property.1⟩).mul
      (show IsMonicOfDegree A.val (n-1-d) from ⟨A.property.2,A.property.1⟩)
  have hs := axisOne_shift_degree hprod (hn'.symm ▸ hh)
  have hsame : (compactBrunDivs l (D.val*A.val+h)).filter
      (fun M => IsCoprime D.val M ∧ IsCoprime (D.val*M) h) =
      compactAxisInnerSet D.val A.val h l := by
    ext M
    simp only [compactAxisInnerSet,mem_filter,mem_monicDivisorsK hs.ne_zero,
      mem_compactBrunDivs]
    constructor
    · rintro ⟨⟨hm,hd,hdiv⟩,_,hg⟩
      exact ⟨⟨hm,hdiv⟩,hd,hg⟩
    · rintro ⟨⟨hm,hd⟩,he,hg⟩
      have hC : IsCoprime D.val (D.val*A.val+h) := by
        rw [add_comm]
        exact hg.of_mul_left_left.add_mul_left_right A.val
      exact ⟨⟨hm,he,hd⟩,hC.of_isCoprime_of_dvd_right hd,hg⟩
  rw [hsame]
  refine sum_congr rfl fun M _ => ?_
  unfold compactAxisCoupled
  split_ifs <;> ring

theorem axisOne_full_sum (l a : ℕ) (hD : D.Monic)
    (hh : IsMonicOfDegree h (D.natDegree+(l+a)+1))
    (w : K[X] → K[X] → K[X] → W) :
    (∑ A : MonicDegK K (l+a), ∑ M ∈ compactAxisInnerSet D A.val h l,
      w A.val M ((D*A.val+h) /ₘ M)) =
    ∑ M ∈ compactShortSide D h l, ∑ X₀ : MonicDegK K a,
      w ((compactAxisLift D h M).1+M*X₀.val) M (D*X₀.val+(compactAxisLift D h M).2) := by
  have hne (A : MonicDegK K (l+a)) : D*A.val+h ≠ 0 :=
    (axisOne_shift_degree ((show IsMonicOfDegree D D.natDegree from ⟨rfl,hD⟩).mul
      (show IsMonicOfDegree A.val (l+a) from ⟨A.property.2,A.property.1⟩)) hh).ne_zero
  simp_rw [fun A => compact_axis_inner_eq (hne A) l, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun M hM => ?_
  rw [← sum_filter]
  obtain ⟨hm,hc,_⟩ := compactShortSide_mem.mp hM
  exact compact_axis_lift_sum a hm hc h (fun A F => w A M F)


theorem axisOne_shifted_product_moment (d a c : ℕ)
    (hh : IsMonicOfDegree h (d+a+1)) :
    (∑ D : MonicDegK K d, ∑ A : MonicDegK K a,
        (((monicDivisorsK (D.val*A.val)).card:ℝ) *
          ((monicDivisorsK (D.val*A.val+h)).card:ℝ))^c) ≤
        ((↑(d+a:ℕ):ℝ)+2)^(2^((c+1)*2)-1) * (qK K:ℝ)^(d+a+1) := by
  let T := fun X : K[X] => ((monicDivisorsK X).card:ℝ)
  let w := fun X : K[X] => (T X*T (X+h))^c
  refine (divisor_product_sum_le K d a w (by intro F; unfold w T; positivity)).trans ?_
  have hpoint (F : MonicDegK K (d+a)) :
      2 * (T F.val * w F.val) ≤ T F.val^((c+1)*2) + T (F.val+h)^((c+1)*2) := by
    have hf := (axisOne_shift_degree
      (show IsMonicOfDegree F.val (d+a) from ⟨F.property.2,F.property.1⟩) hh).ne_zero
    have hpos : 1 ≤ T (F.val+h) := by
      have hn : 0 < (monicDivisorsK (F.val+h)).card :=
        card_pos.mpr ⟨1,(mem_monicDivisorsK hf).mpr ⟨monic_one,one_dvd _⟩⟩
      unfold T
      exact_mod_cast (show 1 ≤ (monicDivisorsK (F.val+h)).card from hn)
    have ht : T F.val * w F.val ≤ T F.val^(c+1)*T (F.val+h)^(c+1) := by
      rw [← mul_pow,pow_succ]
      calc
        _ = (T F.val*T (F.val+h))^c * T F.val := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (by unfold T; positivity) hpos) (by unfold T; positivity)
    rw [pow_mul,pow_mul]
    nlinarith only [ht,sq_nonneg (T F.val^(c+1)-T (F.val+h)^(c+1))]
  have hsum := sum_le_sum (s := univ) (fun F _ => hpoint F)
  rw [← mul_sum,sum_add_distrib] at hsum
  let i : MonicDegK K (d+a) ↪ MonicDegK K (d+a+1) :=
    ⟨fun F =>
      let hF := axisOne_shift_degree
        (show IsMonicOfDegree F.val (d+a) from ⟨F.property.2,F.property.1⟩) hh
      ⟨F.val+h,hF.monic,hF.natDegree_eq⟩,
      fun _ _ he => Subtype.ext (add_right_cancel (congrArg Subtype.val he))⟩
  have hshift : (∑ F : MonicDegK K (d+a), T (F.val+h)^((c+1)*2)) ≤
      ∑ F : MonicDegK K (d+a+1), T F.val^((c+1)*2) := by
    change (∑ F : MonicDegK K (d+a), T (i F).val ^ ((c+1)*2)) ≤ _
    rw [← Finset.sum_map (s:=univ) i (fun F => T F.val ^ ((c+1)*2))]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  let N := (↑(d+a:ℕ):ℝ)+2
  let E := 2^((c+1)*2)-1
  let q : ℝ := qK K
  have hq : 1≤q := by unfold q; exact_mod_cast (show 1≤qK K from Fintype.card_pos)
  have h₀ : (∑ F : MonicDegK K (d+a), T F.val^((c+1)*2)) ≤ N^E*q^(d+a+1) :=
    (divisor_moment_real_le K ((c+1)*2) (d+a)).trans (by
      have hn : (↑(d+a:ℕ):ℝ)+1≤N := by unfold N; norm_num
      have he : d+a≤d+a+1 := Nat.le_succ _
      unfold E q
      gcongr)
  have h₁ : (∑ F : MonicDegK K (d+a+1), T (F.val)^((c+1)*2)) ≤ N^E*q^(d+a+1) := by
    unfold N E q
    push_cast
    convert divisor_moment_real_le K ((c+1)*2) (d+a+1) using 1
    push_cast
    ring
  have hs := hsum.trans (add_le_add h₀ (hshift.trans h₁))
  rw [← two_mul] at hs
  exact le_of_mul_le_mul_left hs (by norm_num : (0:ℝ)<2)


variable [CharP K 2]

omit [CharP K 2] in
theorem axisOne_lift_second (R : Finset (MonicDegK K d)) (l a c : ℕ)
    (hh : IsMonicOfDegree h (d+(l+a)+1))
    (w : K[X] → K[X] → K[X] → K[X] → ℂ)
    (hw : ∀ D ∈ R, ∀ A : MonicDegK K (l+a), ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖w D.val A.val M ((D.val*A.val+h) /ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    (∑ D ∈ R, ∑ M ∈ compactShortSide D.val h l, ∑ X₀ : MonicDegK K a,
      ‖compactAxisLiftedWeight h w D.val M X₀.val‖^2) ≤
      ((↑(d+(l+a):ℕ):ℝ)+2)^compactAxisLiftExponent c * (qK K:ℝ)^(d+(l+a)+1) := by
  let T := fun (D : MonicDegK K d) (A : MonicDegK K (l+a)) =>
    compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h)
  have hT (D A) : 0 ≤ T D A := mul_nonneg
    (compactDivisorMass_nonneg _) (compactDivisorMass_nonneg _)
  have hsum : (∑ D, ∑ A, T D A^(2*c+1)) ≤
      ((↑(d+(l+a):ℕ):ℝ)+2)^compactAxisLiftExponent c * (qK K:ℝ)^(d+(l+a)+1) :=
    axisOne_shifted_product_moment d (l+a) (2*c+1) hh
  refine le_trans ?_ hsum
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ R)
    (fun D _ _ => sum_nonneg fun A _ => pow_nonneg (hT D A) _))
  refine sum_le_sum fun D hD => ?_
  have hh' : IsMonicOfDegree h (D.val.natDegree+(l+a)+1) := by
    rwa [D.property.2]
  have he := axisOne_full_sum l a D.property.1 hh'
    (fun A M F => ‖w D.val A M F‖^2)
  refine le_trans (le_of_eq he.symm) ?_
  refine sum_le_sum fun A _ => ?_
  have hX := (D.property.1.mul A.property.1).ne_zero
  have hc : ((compactAxisInnerSet D.val A.val h l).card:ℝ) ≤ T D A :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans
      (le_mul_of_one_le_left (compactDivisorMass_nonneg _) (compactDivisorMass_one_le hX))
  refine (sum_le_sum (fun M hM => pow_le_pow_left₀ (norm_nonneg _) (hw D hD A M hM) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul,pow_succ' (T D A), Nat.mul_comm 2 c,pow_mul (T D A)]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)


private theorem compact_weight_sum_cs {ι : Type*} (S : Finset ι)
    (w : ι → ℂ) (b c : ι → ℝ) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hw : ∀ i ∈ S, ‖w i‖^2 ≤ b i*c i) :
    ‖∑ i ∈ S, w i‖^2 ≤ (∑ i ∈ S, b i)*(∑ i ∈ S, c i) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sum_sq_le_sum_mul_sum_of_sq_le_mul S hb hc hw)

open Part34



set_option maxHeartbeats 600000 in
theorem axisOne_insert_weight {J : ℕ} (R : Finset (MonicDegK K d)) (l a r c : ℕ)
    (ρ : Fin J → ℕ) (hh : IsMonicOfDegree h (d+(l+a)+1))
    (w : K[X] → K[X] → K[X] → K[X] → ℂ)
    (hw : ∀ D ∈ R, ∀ A : MonicDegK K (l+a), ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖w D.val A.val M ((D.val*A.val+h) /ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    ‖compactAxisInsertedSum h R l a r ρ w - compactAxisSourceSum h R l a w‖^2 ≤
      (((↑(d+(l+a):ℕ):ℝ)+2)^compactAxisLiftExponent c * (qK K:ℝ)^(d+(l+a)+1)) *
        ∑ D ∈ R, compactWError ρ (sqPartK D.val) (sqfCoreK D.val) h l a r := by
  let f := fun D M (X₀ : MonicDegK K a) => compactAxisLiftedWeight h w D M X₀.val
  let g := fun D M (X₀ : MonicDegK K a) =>
    compactAxisWeight ρ r (sqPartK D) (sqfCoreK D) h (compactAxisLift D h M).2 X₀.val - 1
  let B := fun (D : MonicDegK K d) =>
    ∑ M ∈ compactShortSide D.val h l, ∑ X₀, ‖f D.val M X₀‖^2
  let C := fun (D : MonicDegK K d) =>
    ∑ M ∈ compactShortSide D.val h l, ∑ X₀, ‖g D.val M X₀‖^2
  have hC (D : MonicDegK K d) :
      compactWError ρ (sqPartK D.val) (sqfCoreK D.val) h l a r = C D := by
    unfold compactWError
    rw [← (sqPartK_props D.property.1).2.2.2]
  let L := fun D => ∑ M ∈ compactShortSide D h l, ∑ X₀, f D M X₀ * g D M X₀
  have he :
      compactAxisInsertedSum h R l a r ρ w - compactAxisSourceSum h R l a w =
        ∑ D ∈ R, L D.val := by
    unfold compactAxisSourceSum compactAxisInsertedSum
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun D _ => ?_
    have hh' : IsMonicOfDegree h (D.val.natDegree+(l+a)+1) := by
      rwa [D.property.2]
    rw [axisOne_full_sum l a D.property.1 hh' (w D.val)]
    unfold L f g compactAxisLiftedWeight
    simp_rw [mul_sub,mul_one,sum_sub_distrib]
  rw [he]
  simp_rw [hC]
  have hpos (D : MonicDegK K d) : 0 ≤ C D := by unfold C; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (axisOne_lift_second R l a c hh w hw)
    (sum_nonneg fun D _ => hpos D))
  refine compact_weight_sum_cs R (fun D => L D.val) B C
    (fun D _ => by unfold B; positivity) (fun D _ => hpos D) ?_
  intro D _
  refine compact_weight_sum_cs (compactShortSide D.val h l)
    (fun M => ∑ X₀, f D.val M X₀*g D.val M X₀)
    (fun M => ∑ X₀, ‖f D.val M X₀‖^2)
    (fun M => ∑ X₀, ‖g D.val M X₀‖^2)
    (fun _ _ => by positivity) (fun _ _ => by positivity) ?_
  intro M _
  exact compact_weight_sum_cs univ (fun X₀ => f D.val M X₀*g D.val M X₀)
    (fun X₀ => ‖f D.val M X₀‖^2) (fun X₀ => ‖g D.val M X₀‖^2)
    (fun _ _ => by positivity) (fun _ _ => by positivity)
    (fun _ _ => by rw [norm_mul,mul_pow])


end
end SuperPolyChar2.Part64
