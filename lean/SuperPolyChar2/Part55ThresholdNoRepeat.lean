import SuperPolyChar2.Part55ThresholdActualSwitch

/-! # Repeated factors on the signed Chen subtraction band -/
namespace SuperPolyChar2.Part55ThresholdNoRepeat

open Polynomial Filter Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part55SwitchTriple Part55SwitchProfile Part55ActualSwitched Part55UniversalMertens
open Part55SwitchSieveAssembly Part55SwitchDegreeIntegral Part55ChenThreshold Part47e
open scoped Topology Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
private theorem localSieveProduct_pos (z : ℕ) (h : K[X]) :
    0<localSieveProduct z h := by
  unfold localSieveProduct
  refine prod_pos (fun p hp=>?_ )
  rw [sievePlaces_filter] at hp
  have O : (1:ℝ)<residueUnitCount p := by exact_mod_cast (mem_filter.mp hp).2.2
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ O)

private theorem poly_geometric (r : ℝ) (r0 : 0≤r) (r1 : r<1) (A : ℕ) :
    Tendsto (fun n : ℕ=>((n:ℝ)+1)^A*r^n) atTop (𝓝 0) := by
  have t := (tendsto_pow_const_mul_const_pow_of_lt_one A r0 r1).const_mul ((2:ℝ)^A)
  have B : Tendsto (fun n : ℕ=>((2:ℝ)^A)*((n:ℝ)^A*r^n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using t
  apply squeeze_zero' (Eventually.of_forall fun _=>by positivity) _ B
  filter_upwards [eventually_ge_atTop 1] with n n1
  rw [←mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith [show (1:ℝ)≤n by exact_mod_cast n1]) _) (by positivity)

private theorem scale_lower (h : K[X]) (hn : h≠0) :
    ∀ᶠ n : ℕ in atTop, (qK K:ℝ)^n/(4*correctionBound h*(n:ℝ)^2) ≤ scale h n := by
  have MM := (universal_mertens (K:=K)).comp ordinary_tends
  have Ep := Real.exp_pos (-Real.eulerMascheroniConstant)
  have p : 0<correctionBound h := by unfold correctionBound; positivity
  filter_upwards [MM.eventually_const_le (show Real.exp (-Real.eulerMascheroniConstant)/2<
        Real.exp (-Real.eulerMascheroniConstant) by linarith),
    eventually_ge_atTop 1] with n m nn
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have zl : (zDegree n:ℝ)≤n := by
    exact_mod_cast (show zDegree n≤n by unfold zDegree; omega)
  have Vp := (localSieveProduct_pos (zDegree n) h).le
  have U := local_mertens_lower (zDegree n) h hn
  have FV : Real.exp (-Real.eulerMascheroniConstant)/2 ≤
        (n:ℝ)*(correctionBound h*localSieveProduct (zDegree n) h) :=
    m.trans ((mul_le_mul_of_nonneg_left U (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right zl (mul_nonneg p.le Vp)))
  have FV' : 1/(2*correctionBound h*(n:ℝ)) ≤
      Real.exp Real.eulerMascheroniConstant*localSieveProduct (zDegree n) h := by
    have k := mul_le_mul_of_nonneg_left FV (Real.exp_pos Real.eulerMascheroniConstant).le
    rw [Real.exp_neg,←mul_div_assoc,mul_inv_cancel₀ (Real.exp_pos _).ne'] at k
    apply (div_le_iff₀ (by positivity)).mpr
    calc (1:ℝ) = 2*(1/2) := by norm_num
         _ ≤ 2*(Real.exp Real.eulerMascheroniConstant*((n:ℝ)*
                 (correctionBound h * localSieveProduct (zDegree n) h))) :=
             mul_le_mul_of_nonneg_left k (by norm_num)
         _ = _ := by ring
  have qpow : (qK K:ℝ)^n ≤ 2*((n:ℝ)*(Iq K n:ℝ)) := by
    exact_mod_cast Iq_lower_bound (K:=K) nn
  have Q : ((qK K:ℝ)^n)/(2*(n:ℝ))≤Iq K n := by
    apply (div_le_iff₀ (by positivity)).mpr
    exact qpow.trans_eq (by ring)
  calc _ = ((qK K:ℝ)^n/(2*(n:ℝ)))*(1/(2*correctionBound h*(n:ℝ))) := by
           rw [div_mul_div_comm,mul_one]
           congr 1
           ring
       _ ≤ _ := (mul_le_mul Q FV' (by positivity) (by positivity)).trans_eq (by unfold scale; ring)
/-- A repeated factor in the actual signed-Chen band has degree at least
the lower roughness cutoff. Counting every degree-n row with such a square
factor only enlarges the event. -/
theorem repeat_count_le {n : ℕ} (h : K[X]) (hn : h.natDegree < n) :
    repeatCount h n ≤ 2 * (qK K:ℝ)^(n-zDegree n) := by
  let S := (monicIrredFinsetK K n).filter
    (fun P => Part55Chen.repeatBand (zDegree n) (yDegree n) (P+h))
  have incl : S ⊆ repeatRows n (zDegree n) h := by
    intro P hP
    obtain ⟨pall,rb⟩ := mem_filter.mp hP
    obtain ⟨pm,_,pd⟩ := mem_monicIrredFinsetK_iff.mp pall
    have Fmon : (P+h).Monic := pm.add_of_left (degree_lt_degree (pd ▸ hn))
    have Fdeg : (P+h).natDegree = n := (natDegree_add_eq_left_of_natDegree_lt (pd ▸ hn)).trans pd
    let M := (normalizedFactors (P+h)).filter (fun p => zDegree n ≤ p.natDegree ∧ p.natDegree < yDegree n)
    have nd : ¬M.Nodup := rb.2
    rw [Multiset.nodup_iff_count_le_one] at nd
    push Not at nd
    obtain ⟨Q,hQ⟩ := nd
    have Qmemb : Q ∈ M := Multiset.count_pos.mp (by omega)
    obtain ⟨Qfac,band⟩ := Multiset.mem_filter.mp Qmemb
    have Qi := irreducible_of_normalized_factor Q Qfac
    have Qn := normalize_normalized_factor Q Qfac
    have Qm : Q.Monic := by simpa only [Qn] using Polynomial.monic_normalize Qi.ne_zero
    have Sq : Q^2 ∣ P+h := by
      rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero 2 Qi.ne_zero) Fmon.ne_zero,
        normalizedFactors_pow, normalizedFactors_irreducible Qi, Qn, Multiset.le_iff_count]
      intro a
      by_cases eq : a=Q
      · subst a
        have cc : Multiset.count Q M ≤ Multiset.count Q (normalizedFactors (P+h)) :=
          Multiset.count_le_of_le Q (Multiset.filter_le _ _)
        simpa only [Multiset.count_nsmul, Multiset.count_singleton_self, mul_one] using
          (show 2 ≤ Multiset.count Q (normalizedFactors (P+h)) by omega)
      · simp [eq]
    have D := natDegree_le_of_dvd Sq Fmon.ne_zero
    rw [Qm.natDegree_pow,Fdeg] at D
    refine mem_biUnion.mpr ⟨Q.natDegree,mem_Icc.mpr ⟨band.1,by omega⟩,?_⟩
    exact mem_biUnion.mpr ⟨Q,mem_monicIrredFinsetK_iff.mpr ⟨Qm,Qi,rfl⟩,mem_filter.mpr ⟨pall,Sq⟩⟩
  have c : repeatCount h n = (S.card:ℝ) := by
    rw [repeatCount,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [c]
  exact (Nat.cast_le.mpr (card_le_card incl)).trans (repeat_rows_bound n (zDegree n) h)

theorem repeat_band_eventually (h : K[X]) (hn : h≠0) :
    ∀ᶠ n in atTop, repeatCount h n ≤ tolerance * scale h n := by
  let q : ℝ := qK K
  let r : ℝ := q⁻¹
  let C := correctionBound h
  have cp : 0<C := by unfold C correctionBound; positivity
  have qp : 0<q := qK_cast_pos (K:=K)
  have q2 : 2≤q := qK_cast_ge_two
  have G := ((poly_geometric r (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) 2).comp
    ordinary_tends).const_mul (8*C*400)
  have L : Tendsto (fun n : ℕ=>8*C*400*((zDegree n:ℝ)+1)^2*r^(zDegree n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_assoc,mul_zero] using G
  have tp : 0<tolerance := by norm_num [tolerance]
  filter_upwards [L.eventually_le_const tp, scale_lower h hn,
    eventually_ge_atTop 1, eventually_gt_atTop h.natDegree] with n G1 low nn hd
  have pn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have zn : zDegree n ≤ n := by unfold zDegree; omega
  have NN : n ≤ 20*(zDegree n + 1) := by unfold zDegree; omega
  have Nr : (n:ℝ) ≤ 20*((zDegree n:ℝ)+1) := by exact_mod_cast NN
  have A := pow_le_pow_left₀ pn.le Nr 2
  rw [show (20*((zDegree n:ℝ)+1))^2 = 400*((zDegree n:ℝ)+1)^2 by ring] at A
  have B := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right A
    (show 0≤r^zDegree n by positivity)) (show 0≤8*C by positivity)
  have v : 8*C*(n:ℝ)^2*r^zDegree n ≤ tolerance := by
    calc _ = 8*C*((n:ℝ)^2*r^zDegree n) := by ring
         _ ≤ _ := B
         _ = _ := by ring
         _ ≤ _ := G1
  have pE : (0:ℝ)<q^n/(4*C*(n:ℝ)^2) := div_pos (pow_pos qp _) (by positivity)
  have ss : 0 < scale h n := pE.trans_le low
  have U : q^(n-zDegree n)/q^n = r^zDegree n := by
    rw [show q^n=q^(n-zDegree n)*q^(zDegree n) by rw [←pow_add,Nat.sub_add_cancel zn]]
    rw [div_mul_eq_div_div,div_self (pow_pos qp _).ne',one_div,←inv_pow]
  apply (div_le_iff₀ ss).mp
  calc repeatCount h n / scale h n ≤ (2*q^(n-zDegree n))/scale h n :=
         div_le_div_of_nonneg_right (repeat_count_le h hd) ss.le
       _ ≤ (2*q^(n-zDegree n))/(q^n/(4*C*(n:ℝ)^2)) :=
         div_le_div_of_nonneg_left (by positivity) pE low
       _ = 8*C*(n:ℝ)^2*r^zDegree n := by
         rw [div_div_eq_mul_div, ←U]
         ring
       _ ≤ tolerance := v
theorem fixed_shift_twin_at_5207_no_switch_or_repeat (h : K[X]) (hn : h ≠ 0) (T : ℕ → Tables K)
    (good : ∀ᶠ n in atTop, (T n).Good (zDegree n) (yDegree n))
    (lowerBracket : ∀ᶠ n in atTop, ∀ P ∈ monicIrredFinsetK K n,
      (T n).lower (P+h) ≤ if Part55Chen.roughFactors (zDegree n) (P+h) then 1 else 0)
    (upperBracket : ∀ᶠ n in atTop, ∀ P ∈ monicIrredFinsetK K n,
      ∀ p ∈ Part55Chen.polyBand (zDegree n) (yDegree n) (P+h), 0 ≤ (T n).upper (P+h) p)
    (upperRough : ∀ᶠ n in atTop, ∀ P ∈ monicIrredFinsetK K n,
      Part55Chen.roughFactors (zDegree n) (P+h) →
      ∀ p ∈ Part55Chen.polyBand (zDegree n) (yDegree n) (P+h), 1 ≤ (T n).upper (P+h) p)
    (genuineSieveTableProfile : ∀ᶠ n in atTop,
      (normalizedf (level/z0)-middleModel normalizedF-tolerance/2)*Part55ActualSwitched.scale h n ≤
        ∑ m ∈ (T n).support, (T n).coeff m*primeModel n m)
    (ordinaryBV5207 : ∀ᶠ n in atTop,
      (∀ m ∈ (T n).support, m.Monic ∧ Squarefree m ∧ IsCoprime (-h) m ∧
        m.natDegree ≤ ordinaryLevelDegree n) ∧
      (∑ m ∈ (T n).support, Part52PrimeDiscrepancy.discrepancy n m (-h)) ≤
        (tolerance/2)*Part55ActualSwitched.scale h n)
    (sameShiftSignedLiouville : ∀ᶠ n in atTop, signed h n (chenWeight n (T n).lower (T n).upper) ≤ tolerance*Part55ActualSwitched.scale h n) :
    ∀ᶠ n in atTop, Part55ActualSwitched.scale h n/50000 ≤ ((Part55ConditionalTwin.twinLayer h n).card:ℝ) ∧
      (Part55ConditionalTwin.twinLayer h n).Nonempty := by
  exact Part55ThresholdActualSwitch.fixed_shift_twin_at_5207_actual_switch h hn T
    good lowerBracket upperBracket upperRough genuineSieveTableProfile ordinaryBV5207
    sameShiftSignedLiouville (repeat_band_eventually h hn)

end SuperPolyChar2.Part55ThresholdNoRepeat

#print axioms SuperPolyChar2.Part55ThresholdNoRepeat.repeat_count_le
#print axioms SuperPolyChar2.Part55ThresholdNoRepeat.repeat_band_eventually
#print axioms SuperPolyChar2.Part55ThresholdNoRepeat.fixed_shift_twin_at_5207_no_switch_or_repeat
