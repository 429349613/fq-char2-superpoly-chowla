import SuperPolyChar2.Part63S86CaseTwoFrequencyAggregate
import SuperPolyChar2.Part64CornerGeometry

/-!
# Two-scale heavy collar domination on an actual affine box

The moduli are packed at the common cap n, but all CRT normalizations
use the actual free degree m. Positivity allows imposing the monic
condition on the opposite polynomial without an additional loss.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part46h1 SuperPolyChar2.Part63 SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part63.EulerRelative SuperPolyChar2.Part52JointBinBound SuperPolyChar2.Part52LocalDensity
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK
set_option maxHeartbeats 1100000

def GoodPair (n : ℕ) (h F : K[X]) : Prop :=
  IsCoprime h F ∧ (F+h).Monic ∧ (F+h).natDegree ≤ n

private theorem pack_tags' {N : ℕ} {F : K[X]} (fm : F.Monic) (hN : F.natDegree ≤ N) (z : ℕ) (u : K[X]→ℝ)
    {B : ℝ} (hB : 1≤B) (u0 : ∀ P,0≤u P) (uB : ∀ P,u P≤B) :
    ∃ T∈tags K N z, tagPoly T∣F ∧
      (∏ P∈irredSuppK F,u P) ≤
        B^(qK K+99)*(B^202)^T.card*(∏ P∈primeBand K 2 z,divFactor u F P) := by
  obtain ⟨T,hTs,hTf,hTdeg,he⟩ := actual_pack_factor fm z u hB u0 uB
  refine ⟨T,mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩,hTf,he⟩
  · intro P hp
    obtain ⟨j,hj,hP⟩ := mem_biUnion.mp (hTs hp)
    exact mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans hN⟩,hP⟩
  have H (P : K[X]) (hp : P∈T) : P.Monic := by
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp (hTs hp)
    exact (mem_monicIrredFinsetK_iff.mp hd).1
  have e := natDegree_prod_of_monic T id H
  simp only [id_eq] at e
  rw [←e]
  exact hTdeg.trans (Nat.div_le_div_right hN)

omit [CharP K 2] in
private theorem primeBand_prime {L R : ℕ} {P : K[X]} (hp : P∈primeBand K L R) : Prime P := by
  obtain ⟨d,_,hd⟩ := mem_biUnion.mp hp
  exact (mem_monicIrredFinsetK_iff.mp hd).2.1.prime

theorem unequal_pair_packing {n m : ℕ} {h : K[X]} (hmN : m ≤ n)
    (zF zY : ℕ) (f y : K[X]→ℝ) {B C : ℝ} (hB : 1≤B) (hC : 1≤C)
    (f0 : ∀ P,0≤f P) (fB : ∀ P,f P≤B) (y0 : ∀ P,0≤y P) (yC : ∀ P,y P≤C)
    (f1 : ∀ P∈primeBand K 2 zF,f P≤1) (y1 : ∀ P∈primeBand K 2 zY,y P≤1) :
    let L := primeBand K 2 zF
    let R := primeBand K 2 zY
    let f' := fun P => min 1 (f P)
    let y' := fun P => min 1 (y P)
    (∑ F : MonicDegK K m, if GoodPair n h F.val then
      (∏ P∈irredSuppK F.val,f P)*(∏ P∈irredSuppK (F.val+h),y P) else 0) ≤
      (B^(qK K+99)*C^(qK K+99)) *
        ∑ T ∈ tags K n zF, ∑ U ∈ tags K n zY,
          if IsCoprime (tagPoly T) (tagPoly U) then
            ((B^202)^T.card*(C^202)^U.card) *
              ∑ F ∈ compactCRTLayer m (tagPoly T) (tagPoly U) h,
                prunedLocal h L R f' y' (tagPoly T) (tagPoly U) F.val
          else 0 := by
  intro L R f' y'
  let Const := B^(qK K+99)*C^(qK K+99)
  let box (T U : Finset K[X]) (F : MonicDegK K m) :=
    if IsCoprime (tagPoly T) (tagPoly U) ∧ F∈compactCRTLayer m (tagPoly T) (tagPoly U) h then
      ((B^202)^T.card*(C^202)^U.card) * prunedLocal h L R f' y' (tagPoly T) (tagPoly U) F.val
    else 0
  have B0 : 0≤B := by linarith only [hB]
  have C0 : 0≤C := by linarith only [hC]
  have fn (P : K[X]) : 0≤f' P := le_min (by norm_num) (f0 P)
  have yn (P : K[X]) : 0≤y' P := le_min (by norm_num) (y0 P)
  have fU (P : K[X]) : f' P≤1 := min_le_left _ _
  have yU (P : K[X]) : y' P≤1 := min_le_left _ _
  have box0 (T U : Finset K[X]) (F : MonicDegK K m) : 0 ≤ box T U F := by
    unfold box
    split
    · exact mul_nonneg (by positivity) (prunedLocal_nonneg h L R f' y' fn fU yn yU _ _ _)
    · exact le_rfl
  have lowF (F : K[X]) : (∏ P∈L,divFactor f F P)=(∏ P∈L,divFactor f' F P) := by
    apply prod_congr rfl
    intro P hp
    unfold divFactor
    rw [show f' P=f P from min_eq_right (f1 P hp)]
  have lowY (F : K[X]) : (∏ P∈R,divFactor y F P)=(∏ P∈R,divFactor y' F P) := by
    apply prod_congr rfl
    intro P hp
    unfold divFactor
    rw [show y' P=y P from min_eq_right (y1 P hp)]
  have term (F : MonicDegK K m) :
      (if GoodPair n h F.val then
        (∏ P∈irredSuppK F.val,f P)*(∏ P∈irredSuppK (F.val+h),y P) else 0) ≤
      Const*∑ T ∈ tags K n zF, ∑ U ∈ tags K n zY, box T U F := by
    by_cases fg : GoodPair n h F.val
    · rw [ite_eq_left fg]
      obtain ⟨T,hm,hT,HT⟩ := pack_tags' F.prop.1 (show F.val.natDegree ≤ n by rw [F.prop.2]; exact hmN) zF f hB f0 fB
      obtain ⟨U,um,hU,HU⟩ := pack_tags' fg.2.1 fg.2.2 zY y hC y0 yC
      have cop := pack_coprime fg.1 hT hU
      have mem : F ∈ compactCRTLayer m (tagPoly T) (tagPoly U) h :=
        mem_compactCRTLayer.mpr ⟨hT,hU⟩
      have loc := actual_low_factor_le (D:=tagPoly T) (M:=tagPoly U) (L:=L) (R:=R) fg.1
        (fun P hp => (mem_union.mp hp).elim primeBand_prime primeBand_prime) f' y' fn fU yn yU
      rw [←lowF,←lowY] at loc
      have positive : 0≤∏ P∈irredSuppK (F.val+h),y P := prod_nonneg fun P _ => y0 P
      have HT0 : 0≤B^(qK K+99)*(B^202)^T.card*(∏ P∈L,divFactor f F.val P) :=
        mul_nonneg (by positivity) (prod_nonneg fun P _ => by unfold divFactor; split_ifs <;> simp [f0 P])
      calc
        _ ≤ (B^(qK K+99)*(B^202)^T.card*(∏ P∈L,divFactor f F.val P))*
            (C^(qK K+99)*(C^202)^U.card*(∏ P∈R,divFactor y (F.val+h) P)) :=
          mul_le_mul HT HU positive HT0
        _ = Const*(((B^202)^T.card*(C^202)^U.card)*
            ((∏ P∈L,divFactor f F.val P)*(∏ P∈R,divFactor y (F.val+h) P))) := by unfold Const; ring
        _ ≤ Const*box T U F := by
          rw [show box T U F = _ from ite_eq_left ⟨cop,mem⟩]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left loc (by positivity)) (by unfold Const; positivity)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by unfold Const; positivity)
          apply (single_le_sum (fun V _ => box0 T V F) um).trans
          exact single_le_sum (fun V _ => sum_nonneg (fun W _ => box0 V W F)) hm
    · rw [ite_eq_right fg]
      exact mul_nonneg (by unfold Const; positivity) (sum_nonneg (fun T _ => sum_nonneg (fun U _ => box0 T U F)))
  apply (sum_le_sum (fun F _ => term F)).trans_eq
  rw [←mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro T _
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  by_cases cop : IsCoprime (tagPoly T) (tagPoly U)
  · rw [ite_eq_left cop]
    unfold box
    simp only [cop,true_and,←sum_filter,←mul_sum,filter_mem_eq_inter,univ_inter]
  · simp [box,cop]

omit [CharP K 2] in
theorem tagCoefficient' {n m zF zY : ℕ} {T U : Finset K[X]}
    (hT : T∈tags K n zF) (hU : U∈tags K n zY)
    (B C : ℝ) (deg : (tagPoly T).natDegree+(tagPoly U).natDegree≤ m) :
    ((B^202)^T.card*(C^202)^U.card)*(qK K:ℝ)^(m-((tagPoly T).natDegree+(tagPoly U).natDegree))*
      (2:ℝ)^(T.card+U.card) =
    (qK K:ℝ)^m * tagMass (2*B^202) T * tagMass (2*C^202) U := by
  let q : ℝ := qK K
  have q0 : q ≠ 0 := by dsimp [q]; exact_mod_cast Fintype.card_ne_zero (α:=K)
  let d := (tagPoly T).natDegree
  let e := (tagPoly U).natDegree
  unfold tagMass
  rw [tagFactor hT,tagFactor hU,mul_pow,mul_pow,show (2:ℝ)^(T.card+U.card)=2^T.card*2^U.card from pow_add ..]
  change (B^202)^T.card*(C^202)^U.card*q^(m-(d+e))*(2^T.card*2^U.card) =
    q^m*(2^T.card*(B^202)^T.card*(q^d)⁻¹)*(2^U.card*(C^202)^U.card*(q^e)⁻¹)
  rw [show q^m=q^(m-(d+e))*q^d*q^e by rw [←pow_add,←pow_add]; congr 1; omega]
  field_simp

theorem unequal_frequency_bound {n m zF zY : ℕ} {h : K[X]}
    (hmN : m≤n) (Nm : n≤2*m) (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1)∣h)
    (cut : 1000*max zF zY≤n) (f y : K[X]→ℝ) {B C : ℝ} (hB : 1≤B) (hC : 1≤C)
    (f0 : ∀ P,0≤f P) (fB : ∀ P,f P≤B) (y0 : ∀ P,0≤y P) (yC : ∀ P,y P≤C)
    (f1 : ∀ P∈primeBand K 2 zF,f P≤1) (y1 : ∀ P∈primeBand K 2 zY,y P≤1)
    (rbud : (∑ P∈primeBand K 2 zF ∪ primeBand K 2 zY,
      relax h (primeBand K 2 zF) (primeBand K 2 zY)
        (fun P => min 1 (f P)) (fun P => min 1 (y P)) P)≤1/4) :
    let A := 2*B^202
    let E := 2*C^202
    let K0 := (B^(qK K+99)*C^(qK K+99))*(18*(1+rate 4 1)) *
      (2*Real.exp 4)^2 * Real.exp A * Real.exp E
    (∑ F : MonicDegK K m, if GoodPair n h F.val then
      (∏ P∈irredSuppK F.val,f P)*(∏ P∈irredSuppK (F.val+h),y P) else 0) /
      (qK K:ℝ)^m ≤
      K0 * movingSingular h / (((zF:ℝ)+1)*((zY:ℝ)+1)) *
        (((n:ℝ)+1)/((zF:ℝ)+1))^A * (((n:ℝ)+1)/((zY:ℝ)+1))^E := by
  intro A E K0
  let L := primeBand K 2 zF
  let R := primeBand K 2 zY
  let f' := fun P => min 1 (f P)
  let y' := fun P => min 1 (y P)
  let q : ℝ := qK K
  let K1 := B^(qK K+99)*C^(qK K+99)
  let V := (18*(1+rate 4 1))*(∏ P∈L,(1-1/size P))*
      (∏ P∈R,(1-1/size P))*movingSingular h
  let Z := ∑ T ∈ tags K n zF, ∑ U ∈ tags K n zY,
    if IsCoprime (tagPoly T) (tagPoly U) then ((B^202)^T.card*(C^202)^U.card)*
      ∑ F ∈ compactCRTLayer m (tagPoly T) (tagPoly U) h,
        prunedLocal h L R f' y' (tagPoly T) (tagPoly U) F.val else 0
  have B0 : 0≤B := by linarith only [hB]
  have C0 : 0≤C := by linarith only [hC]
  have A0 : 0≤A := by dsimp [A]; positivity
  have E0 : 0≤E := by dsimp [E]; positivity
  have q0 : 0<q := by dsimp [q]; exact_mod_cast Fintype.card_pos (α:=K)
  have K10 : 0≤K1 := by dsimp [K1]; positivity
  have S0 : 0≤ movingSingular h := (by norm_num : (0:ℝ)≤1/9).trans (movingSingular_ge_ninth hadm)
  have m0 (S : Finset K[X]) :
      0≤∏ P∈S,(1-1/size P) := by
    apply prod_nonneg
    intro P hp
    have q2 : (2:ℝ)≤q := qK_cast_ge_two
    have hP : (1:ℝ)≤ size P := one_le_pow₀ (by linarith only [q2])
    exact sub_nonneg.mpr ((div_le_one (by unfold size; positivity)).mpr hP)
  have XL (z : ℕ) : ∀ P∈primeBand K 2 z, 2≤P.natDegree := by
    intro P hp
    obtain ⟨d,hd,hm⟩ := mem_biUnion.mp hp
    exact (mem_monicIrredFinsetK_iff.mp hm).2.2 ▸ (mem_Icc.mp hd).1
  have V0 : 0≤V := by
    unfold V
    have hL := m0 L
    have hR := m0 R
    unfold rate
    positivity
  have Zbound : Z ≤ q^m*V*(∑ T∈tags K n zF,tagMass A T)*(∑ U∈tags K n zY,tagMass E U) := by
    unfold Z
    conv_rhs =>
      rw [mul_assoc (q^m*V), sum_mul]
      simp only [mul_sum]
    apply sum_le_sum
    intro T hT
    apply sum_le_sum
    intro U hU
    by_cases cop : IsCoprime (tagPoly T) (tagPoly U)
    · rw [ite_eq_left cop]
      have dCap : (tagPoly T).natDegree≤n/100 := (tagPoly_degree hT).trans_le (mem_filter.mp hT).2
      have mCap : (tagPoly U).natDegree≤n/100 := (tagPoly_degree hU).trans_le (mem_filter.mp hU).2
      have bud : (tagPoly T).natDegree+(tagPoly U).natDegree+12*max zF zY≤ m := by omega
      have cert := actual_merged_sieve (tagPoly_monic hT) (tagPoly_monic hU) cop h0 hadm
        bud f' y' (fun P=>le_min (by norm_num) (f0 P)) (fun P=>min_le_left _ _)
          (fun P=>le_min (by norm_num) (y0 P)) (fun P=>min_le_left _ _) rbud
      dsimp only at cert
      rw [tagPoly_support hT,tagPoly_support hU] at cert
      have c := mul_le_mul_of_nonneg_left cert
        (show 0≤(B^202)^T.card*(C^202)^U.card by positivity)
      refine c.trans_eq ?_
      have factor := tagCoefficient' (m:=m) hT hU B C (by omega)
      calc
        _ = (((B^202)^T.card*(C^202)^U.card) *
            q^(m-((tagPoly T).natDegree+(tagPoly U).natDegree))*(2:ℝ)^(T.card+U.card))*V := by
          unfold V
          ring
        _ = _ := by rw [factor]; dsimp only [A,E]; ring
    · rw [ite_eq_right cop]
      exact mul_nonneg (mul_nonneg (by positivity) V0)
        (mul_nonneg (tagMass_nonneg A0 _) (tagMass_nonneg E0 _))
  have subF : tags K n zF ⊆ (primeBand K (zF+1) n).powerset := filter_subset _ _
  have M_F := (sum_le_sum_of_subset_of_nonneg subF (fun T _ _ => tagMass_nonneg A0 T)).trans
    (packed_tag_euler (K:=K) (n:=n) (z:=zF) (by omega) A0)
  have subY : tags K n zY ⊆ (primeBand K (zY+1) n).powerset := filter_subset _ _
  have M_Y := (sum_le_sum_of_subset_of_nonneg subY (fun T _ _ => tagMass_nonneg E0 T)).trans
    (packed_tag_euler (K:=K) (n:=n) (z:=zY) (by omega) E0)
  have mf := degreeTwo_mertens (K:=K) zF
  have my := degreeTwo_mertens (K:=K) zY
  have w0 : (0:ℝ)≤18*(1+rate 4 1) := by unfold rate; positivity
  have Vf : V ≤ (18*(1+rate 4 1))*
      ((2*Real.exp 4/((zF:ℝ)+1))*(2*Real.exp 4/((zY:ℝ)+1)))*movingSingular h := by
    unfold V
    rw [mul_assoc (18*(1+rate 4 1))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul mf my (m0 R) (by positivity)) w0) S0
  have H := unequal_pair_packing (h:=h) hmN zF zY f y hB hC f0 fB y0 yC f1 y1
  change _≤K1*Z at H
  apply (div_le_div_of_nonneg_right H (show 0≤q^m by positivity)).trans
  have R_F : 0≤∑ T∈tags K n zF,tagMass A T := sum_nonneg fun T _ => tagMass_nonneg A0 T
  have R_Y : 0≤∑ T∈tags K n zY,tagMass E T := sum_nonneg fun T _ => tagMass_nonneg E0 T
  have ZZ := Zbound.trans (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left Vf (show 0≤q^m by positivity))
      M_F R_F (by positivity))
    M_Y R_Y (by positivity))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ZZ K10) (show 0≤q^m by positivity)).trans_eq ?_
  unfold K0 K1
  field_simp

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.unequal_pair_packing
#print axioms SuperPolyChar2.Part64.unequal_frequency_bound