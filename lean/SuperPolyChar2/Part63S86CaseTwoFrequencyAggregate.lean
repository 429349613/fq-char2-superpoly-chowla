import SuperPolyChar2.Part63S86CaseTwoPairPacking
import SuperPolyChar2.Part63S86CaseTwoMertens

/-! Full finite Case 2 arithmetic bound for the actual F,F+h Fourier
product. The summation over both sets of independent packed tags is done.
What remains at the collar endpoint is the Fourier integral and the
separate Case 1 argument, not an unproved short-modulus estimate. -/

namespace SuperPolyChar2.Part63.S86CaseTwo

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open EulerRelative Part52JointBinBound Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

def tagMass (A : ℝ) (T : Finset K[X]) : ℝ := A^T.card * ∏ P∈T, 1/size P

omit [CharP K 2] in
theorem tagMass_nonneg {A : ℝ} (hA : 0≤A) (T : Finset K[X]) : 0≤tagMass A T := by
  unfold tagMass size
  positivity

omit [CharP K 2] in
theorem tagFactor {n z : ℕ} {T : Finset K[X]} (hT : T∈tags K n z) :
    (∏ P∈T, 1/size P) = ((qK K:ℝ)^(tagPoly T).natDegree)⁻¹ := by
  simp_rw [size,one_div,←inv_pow]
  rw [prod_pow_eq_pow_sum,tagPoly_degree hT]

omit [CharP K 2] in
/-- Recombining each CRT normalizing factor with the two packed-tag
weights exactly, before estimation. -/
theorem tagCoefficient {n zF zY : ℕ} {T U : Finset K[X]}
    (hT : T∈tags K n zF) (hU : U∈tags K n zY)
    (B C : ℝ) (deg : (tagPoly T).natDegree+(tagPoly U).natDegree≤n) :
    ((B^202)^T.card*(C^202)^U.card)*(qK K:ℝ)^(n-((tagPoly T).natDegree+(tagPoly U).natDegree))*
      (2:ℝ)^(T.card+U.card) =
    (qK K:ℝ)^n * tagMass (2*B^202) T * tagMass (2*C^202) U := by
  let q : ℝ := qK K
  have q0 : q ≠ 0 := by dsimp [q]; exact_mod_cast Fintype.card_ne_zero (α:=K)
  let d := (tagPoly T).natDegree
  let m := (tagPoly U).natDegree
  unfold tagMass
  rw [tagFactor hT,tagFactor hU,mul_pow,mul_pow,show (2:ℝ)^(T.card+U.card)=2^T.card*2^U.card from pow_add ..]
  change (B^202)^T.card*(C^202)^U.card*q^(n-(d+m))*(2^T.card*2^U.card) =
    q^n*(2^T.card*(B^202)^T.card*(q^d)⁻¹)*(2^U.card*(C^202)^U.card*(q^m)⁻¹)
  rw [show q^n=q^(n-(d+m))*q^d*q^m by rw [←pow_add,←pow_add]; congr 1; omega]
  field_simp

/-- The finite arithmetic estimate after summing both actual short tags.
The RHS is the two Mertens savings, just one singular series, and a
fixed polynomial cost in each cutoff ratio. It works for zF = 0, zY = 0
and for any moving admissible h. -/
theorem actual_frequency_bound {n zF zY : ℕ} {h : K[X]}
    (hh : h.degree<n) (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1)∣h)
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
    (∑ F : MonicDegK K n, if IsCoprime h F.val then
      (∏ P∈irredSuppK F.val,f P)*(∏ P∈irredSuppK (F.val+h),y P) else 0) /
      (qK K:ℝ)^n ≤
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
      ∑ F ∈ compactCRTLayer n (tagPoly T) (tagPoly U) h,
        prunedLocal h L R f' y' (tagPoly T) (tagPoly U) F.val else 0
  have B0 : 0≤B := by linarith only [hB]
  have C0 : 0≤C := by linarith only [hC]
  have A0 : 0≤A := by dsimp [A]; positivity
  have E0 : 0≤E := by dsimp [E]; positivity
  have q0 : 0<q := by dsimp [q]; exact_mod_cast Fintype.card_pos (α:=K)
  have K10 : 0≤K1 := by dsimp [K1]; positivity
  have S0 : 0≤movingSingular h := (by norm_num : (0:ℝ)≤1/9).trans (movingSingular_ge_ninth hadm)
  have m0 (S : Finset K[X]) :
      0≤∏ P∈S,(1-1/size P) := by
    apply prod_nonneg
    intro P hp
    have q2 : (2:ℝ)≤q := qK_cast_ge_two
    have hP : (1:ℝ)≤size P := one_le_pow₀ (by linarith only [q2])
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
  have Zbound : Z ≤ q^n*V*(∑ T∈tags K n zF,tagMass A T)*(∑ U∈tags K n zY,tagMass E U) := by
    unfold Z
    conv_rhs =>
      rw [mul_assoc (q^n*V), sum_mul]
      simp only [mul_sum]
    apply sum_le_sum
    intro T hT
    apply sum_le_sum
    intro U hU
    by_cases cop : IsCoprime (tagPoly T) (tagPoly U)
    · rw [ite_eq_left cop]
      have dCap : (tagPoly T).natDegree≤n/100 := (tagPoly_degree hT).trans_le (mem_filter.mp hT).2
      have mCap : (tagPoly U).natDegree≤n/100 := (tagPoly_degree hU).trans_le (mem_filter.mp hU).2
      have bud : (tagPoly T).natDegree+(tagPoly U).natDegree+12*max zF zY≤n := by omega
      have cert := actual_merged_sieve (tagPoly_monic hT) (tagPoly_monic hU) cop h0 hadm
        bud f' y' (fun P=>le_min (by norm_num) (f0 P)) (fun P=>min_le_left _ _)
          (fun P=>le_min (by norm_num) (y0 P)) (fun P=>min_le_left _ _) rbud
      dsimp only at cert
      rw [tagPoly_support hT,tagPoly_support hU] at cert
      have c := mul_le_mul_of_nonneg_left cert
        (show 0≤(B^202)^T.card*(C^202)^U.card by positivity)
      refine c.trans_eq ?_
      have factor := tagCoefficient hT hU B C (by omega)
      calc
        _ = (((B^202)^T.card*(C^202)^U.card) *
            q^(n-((tagPoly T).natDegree+(tagPoly U).natDegree))*(2:ℝ)^(T.card+U.card))*V := by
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
  have H := actual_pair_packing hh zF zY f y hB hC f0 fB y0 yC f1 y1
  change _≤K1*Z at H
  apply (div_le_div_of_nonneg_right H (show 0≤q^n by positivity)).trans
  have R_F : 0≤∑ T∈tags K n zF,tagMass A T := sum_nonneg fun T _ => tagMass_nonneg A0 T
  have R_Y : 0≤∑ T∈tags K n zY,tagMass E T := sum_nonneg fun T _ => tagMass_nonneg E0 T
  have ZZ := Zbound.trans (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left Vf (show 0≤q^n by positivity))
      M_F R_F (by positivity))
    M_Y R_Y (by positivity))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ZZ K10) (show 0≤q^n by positivity)).trans_eq ?_
  unfold K0 K1
  field_simp

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.tagCoefficient
#print axioms SuperPolyChar2.Part63.S86CaseTwo.actual_frequency_bound
