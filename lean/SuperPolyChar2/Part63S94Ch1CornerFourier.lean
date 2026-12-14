

import SuperPolyChar2.Part63EvenSquarefreeCRT
import SuperPolyChar2.Part63S94Ch2Euler

/-! Ch1 corner: the actual monic degree box in the absolute-trace
Laurent phase, including the exact nonzero frequency support. -/
namespace SuperPolyChar2.Part63
open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part25d1
open Part32a Part36b1b Part46f Part46h1 Part56KloostermanCRT
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 650000

def cornerBoxChar {E : K[X]} (em : E.Monic) (u : AdjoinRoot E) (b : ℕ) :
    AddChar (degreeLT K b) ℝ where
  toFun η := evenPrimePhase em (AdjoinRoot.mk E η.val * u)
  map_zero_eq_one' := by simp [evenPrimePhase,evenResidueBit]
  map_add_eq_mul' η η' := by
    change evenPrimePhase em (AdjoinRoot.mk E (η.val+η'.val)*u) = _
    rw [map_add,add_mul,even_laurent_phase_add]

omit [Fintype K] in
private theorem corner_phase_top {E : K[X]} (em : E.Monic) (a x : K[X]) :
    evenPrimePhase em (AdjoinRoot.mk E a * AdjoinRoot.mk E x) =
      binaryTraceChar ℝ (trK (((a*x) %ₘ E).coeff (E.natDegree-1))) := by
  rw [←map_mul]
  rfl

private theorem corner_trace_detect {z : K} (hz : z≠0) :
    ∃ t : K, binaryTraceChar ℝ (trK (t*z)) ≠ 1 := by
  obtain ⟨c,hc⟩ := trK_ne_zero (K:=K)
  have hc1 : trK c = 1 := by
    have bit : ∀ x : ZMod 2, x=0∨x=1 := by decide
    rcases bit (trK c) with h | h
    · exact (hc h).elim
    · exact h
  refine ⟨c/z,?_⟩
  rw [div_mul_cancel₀ _ hz,hc1]
  norm_num [binaryTraceChar]

/-- The trace dual of a degree box. The proof is the generic
Part54CStripAnnihilator.trivial_iff_mem_dual, specialized to the
absolute binary trace; no use is made of the trace of 1. -/
theorem corner_box_all_one_iff {E a : K[X]} (em : E.Monic) (ep : 0<E.natDegree)
    (ha : a.natDegree<E.natDegree) {b : ℕ} (hb : b≤E.natDegree) :
    (∀ η : degreeLT K b, cornerBoxChar em (AdjoinRoot.mk E a) b η = 1) ↔
      a ∈ degreeLT K (E.natDegree-b) := by
  have nowrap (p : K[X]) (hp : p.natDegree<E.natDegree) : p%ₘE=p :=
    modByMonic_eq_self_of_mem_degreeLTK em (mem_degreeLT.mpr
      (degree_le_natDegree.trans_lt (by exact_mod_cast hp)))
  constructor
  · intro H
    by_cases h0 : a=0
    · simp [h0]
    by_contra hbad
    have hna : ¬a.natDegree<E.natDegree-b := by
      intro h
      exact hbad (mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast h)))
    let j := E.natDegree-1-a.natDegree
    have hj : j<b := by dsimp [j]; omega
    have hdeg : a.natDegree+j=E.natDegree-1 := by dsimp [j]; omega
    obtain ⟨t,ht⟩ := corner_trace_detect (leadingCoeff_ne_zero.mpr h0)
    let η : K[X] := C t*X^j
    have hη : η.natDegree≤j := (natDegree_mul_le (p:=C t) (q:=X^j)).trans_eq (by simp)
    have hm : η ∈ degreeLT K b := mem_degreeLT.mpr
      (degree_le_natDegree.trans_lt (by exact_mod_cast hη.trans_lt hj))
    have hηa : (η*a).natDegree<E.natDegree := by
      have z := (natDegree_mul_le (p:=η) (q:=a)).trans (Nat.add_le_add_right hη _)
      omega
    have he := H ⟨η,hm⟩
    change evenPrimePhase em (AdjoinRoot.mk E η * AdjoinRoot.mk E a) = 1 at he
    rw [corner_phase_top em,nowrap _ hηa,←hdeg,
      show η*a = (C t*a)*X^j by dsimp [η]; ring,coeff_mul_X_pow,coeff_C_mul,coeff_natDegree] at he
    exact ht he
  · intro hLow η
    change evenPrimePhase em (AdjoinRoot.mk E η.val * AdjoinRoot.mk E a)=1
    rw [corner_phase_top em]
    by_cases h0 : a=0
    · simp [h0]
    by_cases hη : η.val=0
    · simp [hη]
    have ha' := mem_degreeLT.mp hLow
    rw [degree_eq_natDegree h0] at ha'
    have ha'' : a.natDegree<E.natDegree-b := WithBot.coe_lt_coe.mp ha'
    have hη' := mem_degreeLT.mp η.property
    rw [degree_eq_natDegree hη] at hη'
    have hη'' : η.val.natDegree<b := WithBot.coe_lt_coe.mp hη'
    have hp : (η.val*a).natDegree<E.natDegree-1 := by
      have hprod := natDegree_mul_le (p:=η.val) (q:=a)
      omega
    rw [nowrap _ (hp.trans_le (Nat.sub_le ..)),coeff_eq_zero_of_natDegree_lt hp,map_zero,
      AddChar.map_zero_eq_one]

theorem corner_short_box_orthogonality {E a : K[X]} (em : E.Monic) (ep : 0<E.natDegree)
    (ha : a.natDegree<E.natDegree) {b : ℕ} (hb : b≤E.natDegree) :
    (∑ η : degreeLT K b, cornerBoxChar em (AdjoinRoot.mk E a) b η) =
      if a ∈ degreeLT K (E.natDegree-b) then (qK K:ℝ)^b else 0 := by
  by_cases h : a ∈ degreeLT K (E.natDegree-b)
  · rw [ite_eq_left h]
    simp only [(corner_box_all_one_iff em ep ha hb).mpr h,sum_const,card_univ,nsmul_eq_mul,
      mul_one,card_degreeLTK,Nat.cast_pow]
  · rw [ite_eq_right h]
    apply additive_translate_zero
    intro he
    apply h ((corner_box_all_one_iff em ep ha hb).mp ?_)
    intro η
    rw [he]
    rfl

omit [CharP K 2] in
private theorem corner_monic_membership {a : ℕ} {F : K[X]} :
    F ∈ monics K a ↔ F-X^a ∈ degreeLT K a := by
  let e := degreeLTEquivMonicDegK K a
  constructor
  · intro h
    let Q : MonicDegK K a := ⟨F,mem_monic_layer.mp h⟩
    have he : (e (e.symm Q)).val=F := congrArg Subtype.val (e.apply_symm_apply Q)
    change X^a+(e.symm Q).val=F at he
    have he' : F-X^a=(e.symm Q).val := by rw [←he]; ring
    rw [he']
    exact (e.symm Q).property
  · intro h
    let y : degreeLT K a := ⟨F-X^a,h⟩
    have he : (e y).val=F := by change X^a+(F-X^a)=F; ring
    exact mem_monic_layer.mpr (he ▸ (e y).property)

omit [Fintype K] [CharP K 2] in
private theorem corner_mk_remainder {E : K[X]} (em : E.Monic) (u : AdjoinRoot E) :
    AdjoinRoot.mk E ((AdjoinRoot.modByMonicHom em) u) = u := by
  obtain ⟨x,rfl⟩ := AdjoinRoot.mk_surjective u
  rw [AdjoinRoot.modByMonicHom_mk]
  have e := congrArg (AdjoinRoot.mk E) (modByMonic_add_div x E)
  simpa only [map_add,map_mul,AdjoinRoot.mk_self,zero_mul,add_zero] using e

theorem corner_short_monic_card {E : K[X]} (em : E.Monic) (u : AdjoinRoot E)
    {k : ℕ} (hk : k<E.natDegree) :
    (((univ : Finset (MonicDegK K k)).filter (fun V => AdjoinRoot.mk E V.val=u)).card:ℝ) =
      (qK K:ℝ)^(-(E.natDegree-k:ℕ):ℝ) *
        ∑ η : degreeLT K (E.natDegree-k),
          cornerBoxChar em (u-AdjoinRoot.mk E (X^k)) (E.natDegree-k) η := by
  let b := E.natDegree-k
  let r := (AdjoinRoot.modByMonicHom em) u
  let y := r-X^k
  have hmk : AdjoinRoot.mk E r = u := corner_mk_remainder em u
  have ep : 0<E.natDegree := Nat.zero_le k |>.trans_lt hk
  have hr : r.natDegree<E.natDegree := by
    obtain ⟨x,hx⟩ := AdjoinRoot.mk_surjective u
    have he : r=x%ₘ E := by
      change (AdjoinRoot.modByMonicHom em) u=x%ₘ E
      rw [←hx,AdjoinRoot.modByMonicHom_mk]
    rw [he]
    apply natDegree_modByMonic_lt _ em
    intro e
    simp [e] at ep
  have hy : y.natDegree<E.natDegree := by
    dsimp only [y]
    exact (natDegree_sub_le _ _).trans_lt (max_lt hr ((natDegree_X_pow _).le.trans_lt hk))
  have hyEq : AdjoinRoot.mk E y = u-AdjoinRoot.mk E (X^k) := by
    dsimp only [y]
    rw [map_sub,hmk]
  have hk' : E.natDegree-b = k := by dsimp [b]; omega
  have hq : 0 < (qK K:ℝ) := qK_cast_pos
  change _ = _ * (∑ η : degreeLT K b, cornerBoxChar em (u-AdjoinRoot.mk E (X^k)) b η)
  rw [←hyEq,corner_short_box_orthogonality em ep hy (Nat.sub_le ..),hk']
  have hmem (V : MonicDegK K k) :
      AdjoinRoot.mk E V.val=u ↔ V.val=r := by
    constructor
    · intro he
      have eq := congrArg (AdjoinRoot.modByMonicHom em) he
      have hv : V.val ∈ degreeLT K E.natDegree := mem_degreeLT.mpr
        (degree_le_natDegree.trans_lt (by rw [V.property.2]; exact_mod_cast hk))
      rw [AdjoinRoot.modByMonicHom_mk,modByMonic_eq_self_of_mem_degreeLTK em hv] at eq
      exact eq
    · intro he
      rw [he,hmk]
  by_cases hyb : y ∈ degreeLT K k
  · rw [ite_eq_left hyb]
    have hrm := mem_monic_layer.mp (corner_monic_membership.mpr hyb)
    let V : MonicDegK K k := ⟨r,hrm⟩
    have hs : (univ : Finset (MonicDegK K k)).filter (fun W => AdjoinRoot.mk E W.val=u) = {V} := by
      ext W
      rw [mem_filter,mem_singleton]
      simp only [mem_univ,true_and,hmem]
      exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    rw [hs,card_singleton,Nat.cast_one,Real.rpow_neg hq.le,Real.rpow_natCast,inv_mul_cancel₀ (pow_ne_zero _ hq.ne')]
  · rw [ite_eq_right hyb,mul_zero]
    have hs : (univ : Finset (MonicDegK K k)).filter (fun W => AdjoinRoot.mk E W.val=u) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro V hV
      apply hyb
      have eq := (hmem V).mp (mem_filter.mp hV).2
      exact corner_monic_membership.mp (mem_monic_layer.mpr (eq ▸ V.property))
    rw [hs,card_empty,Nat.cast_zero]

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.corner_box_all_one_iff
#print axioms SuperPolyChar2.Part63.corner_short_box_orthogonality
#print axioms SuperPolyChar2.Part63.corner_short_monic_card


namespace SuperPolyChar2.Part63
open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part25d1
open Part32a Part33a Part36b1b Part46f Part46h1 Part56KloostermanCRT
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 650000

def cornerInversePhase {E : K[X]} (em : E.Monic) (B : AdjoinRoot E) (D : K[X]) : ℝ :=
  if hDE : IsCoprime D E then
    evenPrimePhase em (B * (↑((Part46l5.unit_mk_iff E D).mpr hDE).unit⁻¹ : AdjoinRoot E)) else 0

def cornerInverseBox {E : K[X]} (em : E.Monic) (B : AdjoinRoot E) (k : ℕ) : ℝ :=
  ∑ D ∈ monics K k, cornerInversePhase em B D

def cornerMobiusRow (h : K[X]) {E : K[X]} (em : E.Monic) (B : AdjoinRoot E) (i : ℕ) : ℝ :=
  ∑ D ∈ monics K i, if IsCoprime D h then (muK D:ℝ)*cornerInversePhase em B D else 0

omit [Fintype K] in
theorem corner_inverse_mul {E : K[X]} (em : E.Monic) (B : AdjoinRoot E)
    {D V : K[X]} (hd : IsCoprime D E) :
    cornerInversePhase em B (D*V) =
      cornerInversePhase em (B * (↑((Part46l5.unit_mk_iff E D).mpr hd).unit⁻¹ : AdjoinRoot E)) V := by
  unfold cornerInversePhase
  by_cases hv : IsCoprime V E
  · rw [dite_eq_left (hd.mul_left hv),dite_eq_left hv]
    let u := ((Part46l5.unit_mk_iff E D).mpr hd).unit
    let v := ((Part46l5.unit_mk_iff E V).mpr hv).unit
    let w := ((Part46l5.unit_mk_iff E (D*V)).mpr (hd.mul_left hv)).unit
    have hw : w=u*v := by
      apply Units.ext
      simp only [u,v,w,IsUnit.unit_spec,Units.val_mul,map_mul]
    change evenPrimePhase em (B*(↑w⁻¹:AdjoinRoot E))=evenPrimePhase em (B*(↑u⁻¹:AdjoinRoot E)*↑v⁻¹)
    rw [hw,mul_inv_rev,Units.val_mul]
    congr 1
    ring
  · rw [dite_eq_right (fun h => hv (IsCoprime.mul_left_iff.mp h).2),dite_eq_right hv]

theorem corner_inverseBox_units {E : K[X]} (em : E.Monic) [Fintype (AdjoinRoot E)ˣ]
    (B : AdjoinRoot E) (k : ℕ) :
    cornerInverseBox em B k =
      ∑ u : (AdjoinRoot E)ˣ,
        (((univ : Finset (MonicDegK K k)).filter fun W => AdjoinRoot.mk E W.val=(u:AdjoinRoot E)).card:ℝ) *
          evenPrimePhase em (B*(↑u⁻¹:AdjoinRoot E)) := by
  rw [cornerInverseBox,monics,sum_image Subtype.val_injective.injOn]
  have he (W : MonicDegK K k) :
      cornerInversePhase em B W.val =
        ∑ u : (AdjoinRoot E)ˣ, if AdjoinRoot.mk E W.val=(u:AdjoinRoot E) then
          evenPrimePhase em (B*(↑u⁻¹:AdjoinRoot E)) else 0 := by
    unfold cornerInversePhase
    by_cases hc : IsCoprime W.val E
    · rw [dite_eq_left hc]
      let u := ((Part46l5.unit_mk_iff E W.val).mpr hc).unit
      have hu : (u : AdjoinRoot E)=AdjoinRoot.mk E W.val := ((Part46l5.unit_mk_iff E W.val).mpr hc).unit_spec
      rw [sum_eq_single u]
      · rw [ite_eq_left hu.symm]
      · intro v _ hv
        rw [ite_eq_right (fun he : AdjoinRoot.mk E W.val=(v:AdjoinRoot E) =>
          hv (Units.ext (he.symm.trans hu.symm)))]
      · simp
    · rw [dite_eq_right hc]
      symm
      apply sum_eq_zero
      intro u _
      rw [ite_eq_right (fun he : AdjoinRoot.mk E W.val=(u:AdjoinRoot E) =>
        hc ((Part46l5.unit_mk_iff E W.val).mp (he.symm ▸ u.isUnit)))]
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => by rw [←sum_filter,sum_const,nsmul_eq_mul]

omit [Fintype K] in
private theorem corner_phase_abs {E : K[X]} (em : E.Monic) (z : AdjoinRoot E) :
    |evenPrimePhase em z| = 1 := by
  have bit : ∀ x : ZMod 2, x=0∨x=1 := by decide
  rcases bit (evenResidueBit em z) with h | h <;> norm_num [evenPrimePhase,h,binaryTraceChar]

theorem corner_inverseBox_short_formula {E : K[X]} (em : E.Monic) [Fintype (AdjoinRoot E)ˣ]
    (B : AdjoinRoot E) {k : ℕ} (hk : k<E.natDegree) :
    cornerInverseBox em B k =
      ((qK K:ℝ)^(E.natDegree-k))⁻¹ *
        ∑ η : degreeLT K (E.natDegree-k),
          evenPrimePhase em (-(AdjoinRoot.mk E (η.val*X^k))) *
          complete (evenPrimePhase em) (AdjoinRoot.mk E η.val) B := by
  rw [corner_inverseBox_units]
  simp_rw [corner_short_monic_card em _ hk,Real.rpow_neg (qK_cast_pos (K:=K)).le,
    Real.rpow_natCast,mul_assoc,←mul_sum,sum_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro η _
  rw [complete,mul_sum]
  apply sum_congr rfl
  intro u _
  change evenPrimePhase em (AdjoinRoot.mk E η.val*((u:AdjoinRoot E)-AdjoinRoot.mk E (X^k))) *
      evenPrimePhase em (B*(↑u⁻¹:AdjoinRoot E)) =
      evenPrimePhase em (-(AdjoinRoot.mk E (η.val*X^k))) *
      evenPrimePhase em (AdjoinRoot.mk E η.val*(u:AdjoinRoot E)+B*(↑u⁻¹:AdjoinRoot E))
  rw [←even_laurent_phase_add,←even_laurent_phase_add]
  congr 1
  rw [map_mul]
  ring

theorem corner_inverseBox_long_formula {E : K[X]} (em : E.Monic) [Fintype (AdjoinRoot E)ˣ]
    (B : AdjoinRoot E) {k : ℕ} (hk : E.natDegree≤k) :
    cornerInverseBox em B k = (qK K:ℝ)^(k-E.natDegree) * complete (evenPrimePhase em) 0 B := by
  rw [corner_inverseBox_units,complete,mul_sum]
  apply sum_congr rfl
  intro u _
  obtain ⟨r,hr⟩ := AdjoinRoot.mk_surjective (u:AdjoinRoot E)
  have he (D : MonicDegK K k) : AdjoinRoot.mk E D.val=(u:AdjoinRoot E) ↔
      E∣(1:K[X])*D.val+-r := by
    rw [←hr,AdjoinRoot.mk_eq_mk,one_mul,sub_eq_add_neg]
  have hE : ((univ : Finset (MonicDegK K k)).filter (fun W => AdjoinRoot.mk E W.val=(u:AdjoinRoot E))) =
      ((univ : Finset (MonicDegK K k)).filter fun W => E∣(1:K[X])*W.val+-r) := by
    ext V; simp only [mem_filter,mem_univ,true_and,he]
  rw [hE,card_monicDegK_ap_dvd em isCoprime_one_left hk,Nat.cast_pow,zero_mul,zero_add]

theorem corner_inverseBox_squarefree_bound {E : K[X]} (em : E.Monic) (es : Squarefree E)
    [Fintype (AdjoinRoot E)ˣ] (a : K[X]) (k : ℕ) :
    |cornerInverseBox em (AdjoinRoot.mk E a) k| ≤
      (qK K:ℝ)^(k-E.natDegree) *
      ((2:ℝ)^(normalizedFactors E).toFinset.card * Real.sqrt ((qK K:ℝ)^E.natDegree) *
        Real.sqrt ((qK K:ℝ)^(gcd E a).natDegree)) := by
  let q : ℝ := qK K
  let C := (2:ℝ)^(normalizedFactors E).toFinset.card * Real.sqrt (q^E.natDegree) *
    Real.sqrt (q^(gcd E a).natDegree)
  have hq : 0 < q := qK_cast_pos
  have hq' : 1≤q := by dsimp only [q]; linarith [qK_cast_ge_two (K:=K)]
  have hC : 0≤C := by dsimp only [C]; positivity
  have hbound (b : K[X]) :
      |complete (evenPrimePhase em) (AdjoinRoot.mk E b) (AdjoinRoot.mk E a)| ≤ C := by
    apply (even_squarefree_complete_bound_gcd em es b a).trans
    have hG := natDegree_le_of_dvd (dvd_gcd (gcd_dvd_left E _) ((gcd_dvd_right E _).trans
      (gcd_dvd_right b a))) (ne_zero_of_dvd_ne_zero em.ne_zero (gcd_dvd_left E a))
    have hr := Real.sqrt_le_sqrt (pow_le_pow_right₀ hq' hG)
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  by_cases hk : k<E.natDegree
  · rw [corner_inverseBox_short_formula em (AdjoinRoot.mk E a) hk,abs_mul,abs_of_nonneg
      (inv_nonneg.mpr (pow_nonneg hq.le _))]
    let b := E.natDegree-k
    have hs : |∑ η : degreeLT K b, evenPrimePhase em (-(AdjoinRoot.mk E (η.val*X^k))) *
        complete (evenPrimePhase em) (AdjoinRoot.mk E η.val) (AdjoinRoot.mk E a)| ≤ q^b*C := by
      apply (abs_sum_le_sum_abs ..).trans
      calc
        _ ≤ ∑ _η : degreeLT K b,C := sum_le_sum fun η _ => by
          rw [abs_mul,corner_phase_abs,one_mul]
          exact hbound η.val
        _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,card_degreeLTK,Nat.cast_pow]
    change (q^b)⁻¹ * _ ≤ _
    refine (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (pow_nonneg hq.le _))).trans_eq ?_
    rw [Nat.sub_eq_zero_of_le hk.le,pow_zero,one_mul,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hq.ne'),one_mul]
  · rw [corner_inverseBox_long_formula em (AdjoinRoot.mk E a) (Nat.le_of_not_gt hk),abs_mul,
      abs_of_nonneg (pow_nonneg hq.le _)]
    simpa only [map_zero] using mul_le_mul_of_nonneg_left (hbound 0) (pow_nonneg hq.le _)

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.corner_inverse_mul
#print axioms SuperPolyChar2.Part63.corner_inverseBox_units
#print axioms SuperPolyChar2.Part63.corner_inverseBox_short_formula
#print axioms SuperPolyChar2.Part63.corner_inverseBox_long_formula
#print axioms SuperPolyChar2.Part63.corner_inverseBox_squarefree_bound
