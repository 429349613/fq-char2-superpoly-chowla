import SuperPolyChar2.Part63S94Ch1CornerFourier
import SuperPolyChar2.Part63CompactCRTBrun
import SuperPolyChar2.Part63LowDiagonalGate

namespace SuperPolyChar2.Part63
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part36b1b Part46f Part46h1 Part53AdditiveVaughanArithmetic
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 650000

omit [CharP K 2] in
private theorem corner_conv_monic_congr {a a' b b' : K[X]→ℤ} {F : K[X]} (fm : F.Monic)
    (ha : ∀ D, D.Monic → a D=a' D) (hb : ∀ D,D.Monic → b D=b' D) :
    Part53AdditiveVaughanArithmetic.convolution a b F = Part53AdditiveVaughanArithmetic.convolution a' b' F := by
  unfold Part53AdditiveVaughanArithmetic.convolution
  apply sum_congr rfl
  intro D hD
  obtain ⟨dm,G,he⟩ := (mem_monicDivisorsK fm.ne_zero).mp hD
  have gm : G.Monic := dm.of_mul_monic_left (he ▸ fm)
  have hEq : F/ₘ D=G := by rw [he,mul_divByMonic_cancel_left _ dm]
  rw [hEq,ha D dm,hb G gm]

omit [CharP K 2] in
/-- Exact HB two-cut Möbius identity on the physical monic layer. -/
theorem corner_mobius_HB {F : K[X]} (fm : F.Monic) (fp : 0<F.natDegree) :
    muK F = -(Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution (cutWeight (F.natDegree/2) muK)
      (cutWeight (F.natDegree/2) muK)) (fun _ => 1) F) := by
  let n := F.natDegree
  let m (G : K[X]) := cutWeight (n/2) muK G
  let w (G : K[X]) := muK G-m G
  let I : K[X]→ℤ := fun _ => 1
  have hz (P : K[X]) (pm : P.Monic) (hp : P.natDegree≤n) : Part53AdditiveVaughanArithmetic.convolution w w P=0 := by
    unfold Part53AdditiveVaughanArithmetic.convolution
    apply sum_eq_zero
    intro D hD
    obtain ⟨dm,G,hP⟩ := (mem_monicDivisorsK pm.ne_zero).mp hD
    have gm := dm.of_mul_monic_left (hP ▸ pm)
    have he : P/ₘ D=G := by rw [hP,mul_divByMonic_cancel_left _ dm]
    have hdeg : D.natDegree+G.natDegree≤n := by
      rw [←dm.natDegree_mul gm,←hP]
      exact hp
    rw [he]
    by_cases hD : D.natDegree≤n/2
    · have hwD : w D=0 := by simp [w,m,cutWeight,hD]
      rw [hwD,zero_mul]
    · have hG : G.natDegree≤n/2 := by omega
      have hwG : w G=0 := by simp [w,m,cutWeight,hG]
      rw [hwG,mul_zero]
  have hz' : Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution w w) I F = 0 := by
    unfold Part53AdditiveVaughanArithmetic.convolution
    apply sum_eq_zero
    intro P hP
    obtain ⟨pm,pd⟩ := (mem_monicDivisorsK fm.ne_zero).mp hP
    change Part53AdditiveVaughanArithmetic.convolution w w P * I (F /ₘ P) = 0
    rw [hz P pm (natDegree_le_of_dvd pd fm.ne_zero),zero_mul]
  have hwI (D : K[X]) (dm : D.Monic) :
      Part53AdditiveVaughanArithmetic.convolution w I D = unitWeight D - Part53AdditiveVaughanArithmetic.convolution m I D := by
    rw [show w = fun P => muK P-m P from rfl,convolution_sub_left, convolution_mobius_one dm]
  have hx : Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution w w) I F =
      w F - Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution w m) I F := by
    rw [convolution_assoc w w I fm,corner_conv_monic_congr fm (fun _ _ => rfl) hwI,
      convolution_sub_right,convolution_comm w unitWeight fm,convolution_unit_left w fm,
      ←convolution_assoc w m I fm]
  have hmi : Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution muK m) I F = m F := by
    rw [corner_conv_monic_congr fm (fun D dm => convolution_comm muK m dm) (fun _ _ => rfl),
      convolution_assoc m muK I fm,corner_conv_monic_congr fm (fun _ _ => rfl)
        (fun D dm => convolution_mobius_one dm),convolution_comm m unitWeight fm,convolution_unit_left m fm]
  have hy : Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution w m) I F = m F-Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution m m) I F := by
    rw [corner_conv_monic_congr fm
      (fun D _ => convolution_sub_left muK m m D) (fun _ _ => rfl), convolution_sub_left,hmi]
  rw [hx,hy] at hz'
  have h0 : m F=0 := by
    dsimp only [m,cutWeight,n]
    rw [ite_eq_right (show ¬F.natDegree ≤ F.natDegree / 2 by omega)]
  change muK F-m F-(m F-Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution m m) I F)=0 at hz'
  rw [h0] at hz'
  linarith

/-- Triangular exact split of the actual signed inverse row. The two
short weights are the original Möbius cutoffs, not abstract replacements. -/
theorem cornerMobiusRow_HB (h : K[X]) {E : K[X]} (em : E.Monic) (B : AdjoinRoot E)
    {i : ℕ} (hi : 0 < i) :
    let m := cutWeight (i/2) (muK (K:=K))
    let g (D : K[X]) := if IsCoprime D h then cornerInversePhase em B D else 0
    cornerMobiusRow h em B i =
      -(∑ u ∈ range (i+1), ∑ Z ∈ monics K (i-u),
        ∑ a ∈ range (u+1), ∑ P ∈ monics K a, ∑ Q ∈ monics K (u-a),
          (m P:ℝ)*(m Q:ℝ)*g ((P*Q)*Z)) := by
  let m := cutWeight (i/2) (muK (K:=K))
  let g (D : K[X]) := if IsCoprime D h then cornerInversePhase em B D else 0
  let I : K[X]→ℤ := fun _ => 1
  have hA : cornerMobiusRow h em B i = ∑ D ∈ monics K i,(muK D:ℝ)*g D := by
    unfold cornerMobiusRow
    exact sum_congr rfl fun D _ => by
      by_cases hc : IsCoprime D h <;> simp [g,hc]
  change _ = -(∑ u ∈ range (i+1), ∑ Z ∈ monics K (i-u),
    ∑ a ∈ range (u+1), ∑ P ∈ monics K a, ∑ Q ∈ monics K (u-a), (m P:ℝ)*(m Q:ℝ)*g ((P*Q)*Z))
  rw [hA]
  have hHB (D : K[X]) (hD : D∈monics K i) : muK D=-(Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution m m) I D) := by
    obtain ⟨dm,dd⟩ := mem_monic_layer.mp hD
    simpa only [m,I,dd] using corner_mobius_HB dm (dd.symm ▸ hi)
  have hSumHB : (∑ D∈monics K i,(muK D:ℝ)*g D) =
      -(∑ D∈monics K i,(Part53AdditiveVaughanArithmetic.convolution
        (Part53AdditiveVaughanArithmetic.convolution m m) I D:ℝ)*g D) := by
    rw [←sum_neg_distrib]
    exact sum_congr rfl fun D hD => by rw [hHB D hD,Int.cast_neg,neg_mul]
  rw [hSumHB,phase_layer_convolution (Part53AdditiveVaughanArithmetic.convolution m m) I g]
  congr 1
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro Z _
  simpa only [I,Int.cast_one,mul_one] using phase_layer_convolution m m (fun R => g (R*Z)) u

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.corner_mobius_HB
#print axioms SuperPolyChar2.Part63.cornerMobiusRow_HB


namespace SuperPolyChar2.Part63
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part36b1b Part46f Part46h1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 650000

omit [Fintype K] in
private theorem corner_cofactor_congruence {E D C h : K[X]}
    (cm : C.Monic) (ch : C∣h) (ce : IsCoprime C E) (de : IsCoprime D E) (V : K[X]) :
    E∣(D*C)*V+h ↔ AdjoinRoot.mk E V =
      AdjoinRoot.mk E (h/ₘ C)*(↑((Part46l5.unit_mk_iff E D).mpr de).unit⁻¹ : AdjoinRoot E) := by
  let u := ((Part46l5.unit_mk_iff E D).mpr de).unit
  let a := AdjoinRoot.mk E (h/ₘ C)
  have hF : C*(h/ₘ C)=h := by
    have g := modByMonic_add_div h C
    rw [(modByMonic_eq_zero_iff_dvd cm).mpr ch,zero_add] at g
    exact g
  rw [show (D*C)*V+h = C*(D*V+h/ₘ C) by nth_rw 1 [←hF]; ring]
  rw [show E∣C*(D*V+h/ₘ C) ↔ E∣D*V+h/ₘ C from
    ⟨ce.symm.dvd_of_dvd_mul_left,fun e => dvd_mul_of_dvd_right e C⟩]
  rw [←sub_zero (D*V+h/ₘ C),←AdjoinRoot.mk_eq_mk,map_zero,map_add,map_mul]
  change (u:AdjoinRoot E)*AdjoinRoot.mk E V+a=0 ↔ AdjoinRoot.mk E V=a*(↑u⁻¹:AdjoinRoot E)
  have ha2 : a+a=0 := by
    dsimp only [a]
    rw [←map_add,CharTwo.add_self_eq_zero (h/ₘ C),map_zero]
  constructor
  · intro he
    have hh : (u:AdjoinRoot E)*AdjoinRoot.mk E V=a := by linear_combination he-ha2
    calc
      AdjoinRoot.mk E V = (↑u⁻¹:AdjoinRoot E)*((u:AdjoinRoot E)*AdjoinRoot.mk E V) := by
        rw [←mul_assoc,←Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]
      _ = a*(↑u⁻¹:AdjoinRoot E) := by rw [hh,mul_comm]
  · intro he
    rw [he, mul_left_comm (u:AdjoinRoot E) a,←Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
    exact ha2

theorem corner_physical_cofactor_count {n : ℕ} {E D C h : K[X]}
    (dm : D.Monic) (cm : C.Monic) (ch : C∣h) (ce : IsCoprime C E) (de : IsCoprime D E)
    (hn : (D*C).natDegree≤n) :
    (compactCRTLayer n (D*C) E h).card =
      ((univ : Finset (MonicDegK K (n-(D*C).natDegree))).filter (fun V =>
        AdjoinRoot.mk E V.val =
          AdjoinRoot.mk E (h/ₘ C)*(↑((Part46l5.unit_mk_iff E D).mpr de).unit⁻¹ : AdjoinRoot E))).card := by
  let A := D*C
  let s := n-A.natDegree
  have am : A.Monic := dm.mul cm
  have ha : A.natDegree≤n := hn
  symm
  refine card_bij (fun V _ => (⟨A*V.val,am.mul V.property.1,by
    rw [am.natDegree_mul V.property.1,V.property.2]
    change A.natDegree+(n-A.natDegree)=n
    omega⟩ : MonicDegK K n)) ?_ ?_ ?_
  · intro V hv
    refine mem_compactCRTLayer.mpr ⟨dvd_mul_right .., ?_⟩
    exact (corner_cofactor_congruence cm ch ce de V.val).mpr (mem_filter.mp hv).2
  · intro V _ W _ he
    have e := congrArg Subtype.val he
    exact Subtype.ext (mul_left_cancel₀ am.ne_zero e)
  · rintro F hF
    obtain ⟨hd,hE⟩ := mem_compactCRTLayer.mp hF
    obtain ⟨V,hV⟩ := hd
    have hm : V.Monic := am.of_mul_monic_left (hV ▸ F.property.1)
    have hdg := F.property.2
    rw [hV,am.natDegree_mul hm] at hdg
    have he : V.natDegree=s := by dsimp only [s]; omega
    let W : MonicDegK K s := ⟨V,hm,he⟩
    refine ⟨W,mem_filter.mpr ⟨mem_univ _,?_⟩,Subtype.ext hV.symm⟩
    exact (corner_cofactor_congruence cm ch ce de V).mp (hV ▸ hE)

/-- Actual long-modulus cell, including the exact zero-mode subtraction
and all nonzero η in the complementary affine box. No estimate is
invoked in this identity. -/
theorem corner_physical_nonzero_modes {n : ℕ} {E D C h : K[X]}
    (em : E.Monic) (dm : D.Monic) (cm : C.Monic) (ch : C∣h) (ce : IsCoprime C E)
    (de : IsCoprime D E) (hn : (D*C).natDegree≤n)
    (hs : n-(D*C).natDegree < E.natDegree) :
    let s := n-(D*C).natDegree
    let b := E.natDegree-s
    ((compactCRTLayer n (D*C) E h).card:ℝ)-((qK K:ℝ)^b)⁻¹ =
      ((qK K:ℝ)^b)⁻¹ *
      ∑ η ∈ (univ : Finset (degreeLT K b)).erase 0,
        evenPrimePhase em (-(AdjoinRoot.mk E (η.val*X^s))) *
          cornerInversePhase em (AdjoinRoot.mk E (η.val*(h/ₘ C))) D := by
  let s := n-(D*C).natDegree
  let b := E.natDegree-s
  let u : AdjoinRoot E := AdjoinRoot.mk E (h/ₘ C) *
    (↑((Part46l5.unit_mk_iff E D).mpr de).unit⁻¹ : AdjoinRoot E)
  let g (η : degreeLT K b) := evenPrimePhase em (-(AdjoinRoot.mk E (η.val*X^s))) *
    cornerInversePhase em (AdjoinRoot.mk E (η.val*(h/ₘ C))) D
  have hq := qK_cast_pos (K:=K)
  dsimp only
  change ((compactCRTLayer n (D*C) E h).card:ℝ)-((qK K:ℝ)^b)⁻¹ =
    ((qK K:ℝ)^b)⁻¹ * ∑ η ∈ (univ : Finset (degreeLT K b)).erase 0,g η
  rw [corner_physical_cofactor_count dm cm ch ce de hn,corner_short_monic_card em u hs,
    Real.rpow_neg hq.le,Real.rpow_natCast]
  have hterm (η : degreeLT K b) : cornerBoxChar em (u-AdjoinRoot.mk E (X^s)) b η=g η := by
    unfold g cornerInversePhase
    rw [dite_eq_left de,←even_laurent_phase_add]
    change evenPrimePhase em (AdjoinRoot.mk E η.val*(u-AdjoinRoot.mk E (X^s))) =
      evenPrimePhase em (-(AdjoinRoot.mk E (η.val*X^s)) +
        AdjoinRoot.mk E (η.val*(h/ₘ C))*(↑((Part46l5.unit_mk_iff E D).mpr de).unit⁻¹ : AdjoinRoot E))
    congr 1
    dsimp only [u]
    rw [map_mul,map_mul]
    ring
  change ((qK K:ℝ)^b)⁻¹ * (∑ η : degreeLT K b, cornerBoxChar em (u-AdjoinRoot.mk E (X^s)) b η) -
    ((qK K:ℝ)^b)⁻¹ = ((qK K:ℝ)^b)⁻¹ * ∑ η ∈ (univ : Finset (degreeLT K b)).erase 0, g η
  rw [sum_congr rfl (fun η _ => hterm η)]
  have hz : g 0=1 := by
    simp only [g,Submodule.coe_zero,zero_mul,map_zero,neg_zero,cornerInversePhase,dite_eq_left de]
    simp [evenPrimePhase,evenResidueBit]
  rw [←sum_erase_add _ g (mem_univ (0:degreeLT K b)),hz]
  ring

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.corner_physical_cofactor_count
#print axioms SuperPolyChar2.Part63.corner_physical_nonzero_modes


namespace SuperPolyChar2.Part63
open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part36b1b Part46f Part46h1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK
set_option maxHeartbeats 650000

omit [Fintype K] [CharP K 2] in
theorem corner_inverse_twist_gcd_le {E a W b : K[X]} (em : E.Monic) (hw : IsCoprime W E)
    (hb : AdjoinRoot.mk E b = AdjoinRoot.mk E a *
        (↑((Part46l5.unit_mk_iff E W).mpr hw).unit⁻¹ : AdjoinRoot E)) :
    (gcd E b).natDegree ≤ (gcd E a).natDegree := by
  let U := ((Part46l5.unit_mk_iff E W).mpr hw).unit
  have he : AdjoinRoot.mk E (b*W)=AdjoinRoot.mk E a := by
    rw [map_mul,hb]
    change AdjoinRoot.mk E a*(↑U⁻¹ : AdjoinRoot E)*AdjoinRoot.mk E W=_
    rw [←((Part46l5.unit_mk_iff E W).mpr hw).unit_spec,mul_assoc,←Units.val_mul,inv_mul_cancel,
      Units.val_one,mul_one]
  have hd := AdjoinRoot.mk_eq_mk.mp he
  have gD : gcd E b ∣ a := by
    have hh₁ : gcd E b ∣ b*W := (gcd_dvd_right E b).trans (dvd_mul_right ..)
    have hh₂ : gcd E b ∣ b*W-a := (gcd_dvd_left ..).trans hd
    simpa using dvd_sub hh₁ hh₂
  exact natDegree_le_of_dvd (dvd_gcd (gcd_dvd_left ..) gD)
    (ne_zero_of_dvd_ne_zero em.ne_zero (gcd_dvd_left ..))

omit [CharP K 2] in
private theorem corner_factor_sum {C : K[X]} (cm : C.Monic) {s : ℕ} (hd : C.natDegree ≤ s)
    (f : K[X]→ℝ) :
    (∑ D∈monics K s, if C∣D then f D else 0) = ∑ V∈monics K (s-C.natDegree),f (C*V) := by
  rw [←sum_filter]
  symm
  refine sum_bij (fun V _ => C*V) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro V hv
    obtain ⟨vm,vd⟩ := mem_monic_layer.mp hv
    exact mem_filter.mpr ⟨mem_monic_layer.mpr ⟨cm.mul vm,by rw [cm.natDegree_mul vm,vd];omega⟩,
      dvd_mul_right ..⟩
  · intro V _ W _ e
    exact mul_left_cancel₀ cm.ne_zero e
  · intro D hd'
    obtain ⟨hd',V,rfl⟩ := mem_filter.mp hd'
    obtain ⟨dm,dd⟩ := mem_monic_layer.mp hd'
    have vm := cm.of_mul_monic_left dm
    exact ⟨V,mem_monic_layer.mpr ⟨vm,by rw [cm.natDegree_mul vm] at dd;omega⟩,rfl⟩

theorem corner_inverseBox_twisted_bound {E : K[X]} (em : E.Monic) (es : Squarefree E)
    [Fintype (AdjoinRoot E)ˣ] (a : K[X]) {C : K[X]} (ce : IsCoprime C E) (s : ℕ) :
    |cornerInverseBox em (AdjoinRoot.mk E a*(↑((Part46l5.unit_mk_iff E C).mpr ce).unit⁻¹ : AdjoinRoot E)) s| ≤
      (qK K:ℝ)^(s-E.natDegree) *
      ((2:ℝ)^(normalizedFactors E).toFinset.card*Real.sqrt ((qK K:ℝ)^E.natDegree)*
        Real.sqrt ((qK K:ℝ)^(gcd E a).natDegree)) := by
  let β := AdjoinRoot.mk E a*(↑((Part46l5.unit_mk_iff E C).mpr ce).unit⁻¹ : AdjoinRoot E)
  obtain ⟨r,hr⟩ := AdjoinRoot.mk_surjective β
  change |cornerInverseBox em β s| ≤ _
  rw [←hr]
  apply (corner_inverseBox_squarefree_bound em es r s).trans
  have hg := corner_inverse_twist_gcd_le em ce hr
  have hq : 1≤(qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  gcongr

theorem corner_case1_free_row {E : K[X]} (em : E.Monic) (es : Squarefree E)
    [Fintype (AdjoinRoot E)ˣ] {h : K[X]} (hh : h≠0) (heh : IsCoprime E h)
    (a U : K[X]) (s : ℕ) :
    |∑ Z∈monics K s, if IsCoprime h (U*Z) then cornerInversePhase em (AdjoinRoot.mk E a) (U*Z) else 0| ≤
      ((monicDivisorsK h).card:ℝ)*(qK K:ℝ)^(s-E.natDegree) *
      ((2:ℝ)^(normalizedFactors E).toFinset.card*Real.sqrt ((qK K:ℝ)^E.natDegree)*
        Real.sqrt ((qK K:ℝ)^(gcd E a).natDegree)) := by
  let q : ℝ := qK K
  let M := monicDivisorsK h
  let L := (2:ℝ)^(normalizedFactors E).toFinset.card*Real.sqrt (q^E.natDegree)*
        Real.sqrt (q^(gcd E a).natDegree)
  let f (Z : K[X]) := cornerInversePhase em (AdjoinRoot.mk E a) (U*Z)
  have hq : 1≤q := by dsimp only [q]; linarith [qK_cast_ge_two (K:=K)]
  have hL : 0≤L := by dsimp only [L]; positivity
  change |∑ Z∈monics K s, if IsCoprime h (U*Z) then f Z else 0| ≤ (M.card:ℝ)*q^(s-E.natDegree)*L
  by_cases hup : IsCoprime h U
  · have e : (∑ Z∈monics K s, if IsCoprime h (U*Z) then f Z else 0) =
      ∑ R∈M, (muK R:ℝ) * ∑ Z∈monics K s,if R∣Z then f Z else 0 := by
      calc
        _ = ∑ Z∈monics K s, (if IsCoprime h Z then (1:ℝ) else 0)*f Z := by
          apply sum_congr rfl
          intro Z _
          rw [IsCoprime.mul_right_iff]
          by_cases hz : IsCoprime h Z <;> simp [hup,hz]
        _ = _ := by
          simp_rw [compactLow_unit_expand hh,sum_mul]
          rw [sum_comm]
          apply sum_congr rfl
          intro R _
          rw [mul_sum]
          exact sum_congr rfl fun Z _ => by by_cases hz : R∣Z <;> simp [hz]
    rw [e]
    apply (abs_sum_le_sum_abs ..).trans
    refine (sum_le_sum (g:=fun R => q^(s-E.natDegree)*L) (fun R hr => ?_)).trans_eq ?_
    · obtain ⟨rm,rh⟩ := (mem_monicDivisorsK hh).mp hr
      have re : IsCoprime R E := (heh.of_isCoprime_of_dvd_right rh).symm
      have hμ : |(muK R:ℝ)|≤1 := by exact_mod_cast abs_muK_le_one R
      rw [abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) hμ).trans
      by_cases hd : R.natDegree ≤ s
      · rw [corner_factor_sum rm hd f]
        by_cases ue : IsCoprime U E
        · have ce : IsCoprime (U*R) E := ue.mul_left re
          have hef (V : K[X]) : f (R*V) = cornerInversePhase em
              (AdjoinRoot.mk E a*(↑((Part46l5.unit_mk_iff E (U*R)).mpr ce).unit⁻¹ : AdjoinRoot E)) V := by
            dsimp only [f]
            rw [←mul_assoc,corner_inverse_mul em _ ce]
          simp_rw [hef]
          refine (corner_inverseBox_twisted_bound em es a ce (s-R.natDegree)).trans ?_
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (Nat.sub_le_sub_right (Nat.sub_le ..) _)) hL
        · have hz : (∑ V∈monics K (s-R.natDegree), f (R*V))=0 := by
            apply sum_eq_zero
            intro V _
            unfold f cornerInversePhase
            exact dite_eq_right (fun h => ue (IsCoprime.mul_left_iff.mp h).1)
          rw [hz,abs_zero]
          positivity
      · have hz : (∑ Z∈monics K s,if R∣Z then f Z else 0)=0 := by
          apply sum_eq_zero
          intro Z hz
          have hm := mem_monic_layer.mp hz
          rw [ite_eq_right (fun hh => hd (hm.2 ▸ natDegree_le_of_dvd hh hm.1.ne_zero))]
        rw [hz,abs_zero]
        positivity
    · rw [sum_const,nsmul_eq_mul,mul_assoc]
  · have hz : (∑ Z∈monics K s, if IsCoprime h (U*Z) then f Z else 0)=0 := by
      apply sum_eq_zero
      intro Z _
      rw [ite_eq_right (fun h => hup (IsCoprime.mul_right_iff.mp h).1)]
    rw [hz,abs_zero]
    positivity

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.corner_inverse_twist_gcd_le
#print axioms SuperPolyChar2.Part63.corner_inverseBox_twisted_bound
#print axioms SuperPolyChar2.Part63.corner_case1_free_row


namespace SuperPolyChar2.Part63
open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part36b1b Part46f Part46h1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 650000

omit [CharP K 2] in
def cornerModuli (h : K[X]) (j : ℕ) :=
  (monics K j).filter (fun E => Squarefree E ∧ IsCoprime E h)

def cornerModeRow (E η h C : K[X]) (i s : ℕ) : ℝ :=
  if em : E.Monic then (muK E:ℝ)*evenPrimePhase em (-(AdjoinRoot.mk E (η*X^s))) *
    cornerMobiusRow h em (AdjoinRoot.mk E (η*(h/ₘ C))) i else 0

omit [CharP K 2] in
def cornerCountDiff (h C : K[X]) (n i j : ℕ) : ℝ :=
  let b := j-(n-i-C.natDegree)
  ∑ E ∈ monics K j, ∑ D ∈ monics K i,
    if IsCoprime D h ∧ IsCoprime E h ∧ IsCoprime D E then
      (muK D:ℝ)*(muK E:ℝ)*(((compactCRTLayer n (D*C) E h).card:ℝ)-((qK K:ℝ)^b)⁻¹)
    else 0

/-- Fix one short gate divisor, keep its coefficient outside, and take
no absolute values until after the actual zero-mode subtraction. This
count is literally the legal gate row minus its uniform prediction. -/
theorem corner_countDiff_fourier {h C : K[X]} (cm : C.Monic) (ch : C∣h)
    {n i j : ℕ} (room : i+C.natDegree ≤ n) (cross : n < i+C.natDegree+j) :
    let s := n-i-C.natDegree
    let b := j-s
    cornerCountDiff h C n i j = ((qK K:ℝ)^b)⁻¹ *
      ∑ η ∈ (univ : Finset (degreeLT K b)).erase 0,
        ∑ E∈cornerModuli h j,cornerModeRow E η.val h C i s := by
  let s := n-i-C.natDegree
  let b := j-s
  change _ = ((qK K:ℝ)^b)⁻¹ *
    ∑ η ∈ (univ : Finset (degreeLT K b)).erase 0,∑ E∈cornerModuli h j,cornerModeRow E η.val h C i s
  rw [sum_comm, mul_sum]
  simp only [cornerCountDiff,cornerModuli,sum_filter]
  apply sum_congr rfl
  intro E hE
  obtain ⟨em,ed⟩ := mem_monic_layer.mp hE
  by_cases hp : Squarefree E ∧ IsCoprime E h
  · rw [ite_eq_left hp,mul_sum]
    simp only [cornerModeRow,dite_eq_left em,cornerMobiusRow]
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro D hD
    obtain ⟨dm,dd⟩ := mem_monic_layer.mp hD
    by_cases hc : IsCoprime D h ∧ IsCoprime D E
    · rw [ite_eq_left ⟨hc.1,hp.2,hc.2⟩]
      have ce : IsCoprime C E := (hp.2.of_isCoprime_of_dvd_right ch).symm
      have hdC : (D*C).natDegree=i+C.natDegree := by rw [dm.natDegree_mul cm,dd]
      have hsn : n-(D*C).natDegree=s := by rw [hdC]; dsimp [s]; omega
      have hsj : n-(D*C).natDegree<E.natDegree := by rw [hsn,ed]; dsimp [s]; omega
      have M := corner_physical_nonzero_modes em dm cm ch ce hc.2 (hdC.symm ▸ room) hsj
      dsimp only at M
      rw [hsn,ed] at M
      rw [M]
      simp only [ite_eq_left hc.1, mul_sum]
      apply sum_congr rfl
      intro η _
      ring
    · have hn : ¬(IsCoprime D h ∧ IsCoprime E h ∧ IsCoprime D E) :=
        fun H => hc ⟨H.1,H.2.2⟩
      rw [ite_eq_right hn]
      by_cases Hd : IsCoprime D h
      · have He : ¬IsCoprime D E := fun He => hc ⟨Hd,He⟩
        simp [Hd,cornerInversePhase,He]
      · simp [Hd]
  · rw [ite_eq_right hp]
    by_cases eh : IsCoprime E h
    · have ne : ¬Squarefree E := fun es => hp ⟨es,eh⟩
      simp [muK_of_not_squarefree ne]
    · simp [eh]

theorem corner_modeRow_abs_le {E η h C : K[X]} (em : E.Monic) (i s : ℕ) :
    |cornerModeRow E η h C i s| ≤
      |cornerMobiusRow h em (AdjoinRoot.mk E (η*(h/ₘ C))) i| := by
  rw [cornerModeRow,dite_eq_left em,abs_mul,abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  have hm : |(muK E:ℝ)| ≤ 1 := by exact_mod_cast abs_muK_le_one E
  have hψ : |evenPrimePhase em (-(AdjoinRoot.mk E (η*X^s)))| ≤ 1 := by
    change |if evenResidueBit em (-(AdjoinRoot.mk E (η*X^s)))=0 then (1:ℝ) else -1| ≤ 1
    split <;> norm_num
  calc
    _ ≤ 1*|evenPrimePhase em (-(AdjoinRoot.mk E (η*X^s)))| :=
      mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    _ ≤ 1 := by rwa [one_mul]

theorem corner_countDiff_abs_le {h C : K[X]} (cm : C.Monic) (ch : C∣h)
    {n i j : ℕ} (room : i+C.natDegree ≤ n) (cross : n < i+C.natDegree+j)
    {L : ℝ} (hL : 0 ≤ L)
    (hrow : ∀ η : K[X], η≠0 → η.natDegree < j-(n-i-C.natDegree) →
      (∑ E∈cornerModuli h j,
        |if em : E.Monic then cornerMobiusRow h em (AdjoinRoot.mk E (η*(h/ₘ C))) i else 0|) ≤ L) :
    |cornerCountDiff h C n i j| ≤ L := by
  let b := j-(n-i-C.natDegree)
  let A := (univ : Finset (degreeLT K b)).erase 0
  let q : ℝ := qK K
  let g (η : degreeLT K b) := ∑ E∈cornerModuli h j,cornerModeRow E η.val h C i (n-i-C.natDegree)
  have qb : 0<q^b := pow_pos (qK_cast_pos (K:=K)) _
  have B : ((A.card:ℕ):ℝ) ≤ q^b := by
    have H := Finset.card_le_card (erase_subset (0:degreeLT K b) univ)
    rw [card_univ,card_degreeLTK] at H
    dsimp only [q]
    exact_mod_cast H
  have H (η : degreeLT K b) (he : η∈A) : |g η| ≤ L := by
    have hn : η.val≠0 := by
      intro hz
      exact (mem_erase.mp he).1 (Subtype.ext hz)
    have hd := mem_degreeLT.mp η.property
    rw [degree_eq_natDegree hn] at hd
    have hd' : η.val.natDegree<b := by exact_mod_cast hd
    dsimp only [g]
    apply (abs_sum_le_sum_abs ..).trans
    refine (sum_le_sum (fun E hE => ?_)).trans (hrow η.val hn hd')
    obtain ⟨hE,_⟩ := mem_filter.mp hE
    have em := (mem_monic_layer.mp hE).1
    rw [dite_eq_left em]
    exact corner_modeRow_abs_le em i _
  have eq := corner_countDiff_fourier cm ch room cross
  dsimp only at eq
  change _ = (q^b)⁻¹ *∑ η∈A,g η at eq
  rw [eq,abs_mul,abs_of_pos (inv_pos.mpr qb)]
  apply (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans (sum_le_sum H)) (inv_nonneg.mpr qb.le)).trans
  rw [sum_const,nsmul_eq_mul]
  calc
    (q^b)⁻¹*((A.card:ℝ)*L) ≤ (q^b)⁻¹*(q^b*L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right B hL) (inv_nonneg.mpr qb.le)
    _ = L := by rw [←mul_assoc,inv_mul_cancel₀ qb.ne',one_mul]

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.corner_countDiff_fourier
#print axioms SuperPolyChar2.Part63.corner_modeRow_abs_le
#print axioms SuperPolyChar2.Part63.corner_countDiff_abs_le

namespace SuperPolyChar2.Part63
open Polynomial Finset UniqueFactorizationMonoid Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2C
open Part32a Part36b1b Part46f Part46h1 Part53AdditiveVaughanArithmetic
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 650000

def cornerHBTriple (E η h : K[X]) (i a b s : ℕ) : ℝ :=
  let m := cutWeight (i/2) (muK (K:=K))
  let g (D : K[X]) := if IsCoprime D h then
    if em : E.Monic then cornerInversePhase em (AdjoinRoot.mk E η) D else 0 else 0
  ∑ Z∈monics K s,∑ P∈monics K a,∑ Q∈monics K b,(m P:ℝ)*(m Q:ℝ)*g ((P*Q)*Z)

omit [CharP K 2] in
private theorem corner_card_monics (K : Type*) [Field K] [Fintype K] (s : ℕ) :
    (monics K s).card = qK K ^ s := by
  rw [monics,card_image_of_injective _ Subtype.val_injective,card_univ,card_monicDegK]

omit [CharP K 2] in
theorem corner_two_pow_factor_card_le {E : K[X]} (em : E.Monic) :
    (2:ℕ)^(normalizedFactors E).toFinset.card ≤ (monicDivisorsK E).card := by
  have eq : (normalizedFactors E).toFinset=irredSuppK E := by
    ext p
    rw [Multiset.mem_toFinset,Polynomial.mem_normalizedFactors_iff em.ne_zero,mem_irredSuppK_iff em.ne_zero]
    tauto
  rw [eq,card_monicDivisorsK_eq_prod em,←Finset.prod_const]
  exact Finset.prod_le_prod fun p hp => by have := multK_pos_of_mem_irredSuppK hp; omega

omit [Fintype K] [CharP K 2] in
theorem corner_twist_gcd_deg {E h C η : K[X]} (cm : C.Monic) (ch : C∣h)
    (heh : IsCoprime E h) (hη : η≠0) :
    (gcd E (η*(h/ₘ C))).natDegree ≤ η.natDegree := by
  have M : C*(h/ₘ C)=h := by
    have v := modByMonic_add_div h C
    rwa [(modByMonic_eq_zero_iff_dvd cm).mpr ch,zero_add] at v
  have hd : h/ₘ C∣h := by
    simpa only [M] using (dvd_mul_left (h/ₘ C) C)
  have he : IsCoprime E (h/ₘ C) := heh.of_isCoprime_of_dvd_right hd
  have dg : IsCoprime (gcd E (η*(h/ₘ C))) (h/ₘ C) := he.of_isCoprime_of_dvd_left (gcd_dvd_left ..)
  have dη : gcd E (η*(h/ₘ C))∣η := dg.dvd_of_dvd_mul_right (gcd_dvd_right ..)
  exact natDegree_le_of_dvd dη hη

/-- The long-free-factor rectangle buys at least a full tenth of its
total degree back after completion, even on the worst S94 edge. -/
theorem corner_case1_budget {q : ℝ} (hq : 1≤q) {n i j s d : ℕ}
    (hi : 499*n≤1000*i) (hj : 499*n≤1000*j) (hj' : 1000*j≤501*n)
    (hs : 3*i≤4*s) (hd : 400*d≤n+800) (hn : 100≤n) :
    q^(s-j)*Real.sqrt (q^j)*Real.sqrt (q^d) ≤ q^(s-n/10) := by
  have q0 : 0<q := by linarith
  have hx : 2*(s-j)+j+d ≤ 2*(s-n/10) := by
    by_cases c : s≤j <;> omega
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (pow_nonneg q0.le _),Real.sq_sqrt (pow_nonneg q0.le _),
    ←pow_mul,←pow_add,←pow_add,←pow_mul]
  exact pow_le_pow_right₀ hq (by omega)

theorem corner_case1_triple_pointwise {n i j a b s d : ℕ} {E η h : K[X]}
    (em : E.Monic) (es : Squarefree E) (eh : IsCoprime E h) (hh : h≠0)
    (ed : E.natDegree=j) (ht : a+b+s=i)
    (hi : 499*n≤1000*i) (hj : 499*n≤1000*j) (hj' : 1000*j≤501*n)
    (hs : 3*i≤4*s) (hn : 100≤n) (hη : (gcd E η).natDegree≤d) (hd : 400*d≤n+800) :
    |cornerHBTriple E η h i a b s| ≤
      ((monicDivisorsK h).card:ℝ)*((monicDivisorsK E).card:ℝ)*(qK K:ℝ)^(i-n/10) := by
  let _ : Fintype (AdjoinRoot E) := Part46l4.residueFintype em
  let _ : Fintype (AdjoinRoot E)ˣ := Fintype.ofFinite _
  let q : ℝ := qK K
  let m := cutWeight (i/2) (muK (K:=K))
  let G (P Q : K[X]) := ∑ Z∈monics K s,if IsCoprime h ((P*Q)*Z) then
    cornerInversePhase em (AdjoinRoot.mk E η) ((P*Q)*Z) else 0
  let H : ℝ := (monicDivisorsK h).card
  let T : ℝ := (monicDivisorsK E).card
  have hq : 1 ≤ q := by linarith [qK_cast_ge_two (K:=K)]
  have eq : cornerHBTriple E η h i a b s =
      ∑ P∈monics K a, ∑ Q∈monics K b,(m P:ℝ)*(m Q:ℝ)*G P Q := by
    unfold cornerHBTriple
    simp only [dite_eq_left em]
    rw [sum_comm]
    apply sum_congr rfl
    intro P _
    rw [sum_comm]
    apply sum_congr rfl
    intro Q _
    rw [mul_sum]
    exact sum_congr rfl fun Z _ => by
      by_cases c : IsCoprime h ((P*Q)*Z)
      · simp [c,c.symm,m]
      · simp [c,show ¬IsCoprime ((P*Q)*Z) h from fun e => c e.symm,m]
  have hM (P : K[X]) : |(m P:ℝ)|≤1 := by
    unfold m cutWeight
    split
    · exact_mod_cast abs_muK_le_one P
    · norm_num
  have R (P Q : K[X]) : |G P Q|≤H*T*q^(s-n/10) := by
    have h1 := corner_case1_free_row em es hh eh η (P*Q) s
    change |G P Q|≤H*q^(s-E.natDegree)*
      ((2:ℝ)^(normalizedFactors E).toFinset.card*Real.sqrt (q^E.natDegree)*
        Real.sqrt (q^(gcd E η).natDegree)) at h1
    refine h1.trans ?_
    rw [ed]
    have hf : (2:ℝ)^(normalizedFactors E).toFinset.card ≤ T := by
      dsimp only [T]
      exact_mod_cast corner_two_pow_factor_card_le em
    calc
      _ ≤ H*T*(q^(s-j)*Real.sqrt (q^j)*Real.sqrt (q^d)) := by
        have hg := Real.sqrt_le_sqrt (pow_le_pow_right₀ hq hη)
        calc
          _ = H*((2:ℝ)^(normalizedFactors E).toFinset.card)*
                (q^(s-j)*Real.sqrt (q^j)*Real.sqrt (q^(gcd E η).natDegree)) := by ring
          _ ≤ _ := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (corner_case1_budget hq hi hj hj' hs hd hn) (by positivity)
  rw [eq]
  apply (abs_sum_le_sum_abs ..).trans
  refine (sum_le_sum (g:=fun P => ∑ Q∈monics K b,H*T*q^(s-n/10)) (fun P _ => ?_)).trans_eq ?_
  · apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro Q _
    simp only [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (show |(m P:ℝ)| * |(m Q:ℝ)|≤1 by
      calc
        _ ≤ 1*|(m Q:ℝ)| := mul_le_mul_of_nonneg_right (hM P) (abs_nonneg _)
        _ ≤ 1 := by simpa only [one_mul] using hM Q)).trans (R P Q)
  · simp only [sum_const,nsmul_eq_mul,corner_card_monics,Nat.cast_pow]
    change q^a*(q^b*(H*T*q^(s-n/10)))=H*T*q^(i-n/10)
    calc
      _ = H*T*(q^a*q^b*q^(s-n/10)) := by ring
      _ = _ := by
        rw [←pow_add,←pow_add]
        have hh' : n/10 ≤ s := by omega
        congr 2
        omega

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.corner_two_pow_factor_card_le
#print axioms SuperPolyChar2.Part63.corner_twist_gcd_deg
#print axioms SuperPolyChar2.Part63.corner_case1_budget
#print axioms SuperPolyChar2.Part63.corner_case1_triple_pointwise