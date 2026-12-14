import SuperPolyChar2.Part63CompactBrunReindex
import SuperPolyChar2.Part63DivisorSubmultiplicative
import SuperPolyChar2.Part48e2DivisorMoment
import SuperPolyChar2.Part63CompactBrunLimit

/-! Truncated tag weights are only exp(O(log² n)), while the dropped
short-square incidence is exp(-c log⁴ n). No higher divisor moment is
needed once the two untruncated divisor multiplicities are retained. -/
namespace SuperPolyChar2.Part63
open Filter Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

abbrev compactBrunTau (F : K[X]) : ℝ := (Part36b1b.monicDivisorsK F).card

def compactBrunEnvelope (n R : ℕ) : ℝ := (((R+1)*(n+1)^R : ℕ) : ℝ)

theorem compactBrunEnvelope_one_le (n R : ℕ) : 1 ≤ compactBrunEnvelope n R := by
  unfold compactBrunEnvelope
  exact_mod_cast (show 1 ≤ (R+1)*(n+1)^R from Nat.succ_le_of_lt (by positivity))

private theorem compactBrun_trunc_card {ι : Type*} (J : Finset ι) {n R : ℕ} (hJ : J.card ≤ n) :
    (J.powerset.filter (fun S => S.card ≤ R)).card ≤ (R+1)*(n+1)^R := by
  have hs : J.powerset.filter (fun S => S.card ≤ R) ⊆
      (range (R+1)).biUnion (fun r => J.powersetCard r) := by
    intro S hS
    obtain ⟨hS,hcard⟩ := mem_filter.mp hS
    exact mem_biUnion.mpr ⟨S.card,mem_range.mpr (Nat.lt_succ_of_le hcard),
      mem_powersetCard.mpr ⟨mem_powerset.mp hS,rfl⟩⟩
  calc
    _ ≤ ∑ r ∈ range (R+1),(J.powersetCard r).card :=
      (card_le_card hs).trans card_biUnion_le
    _ ≤ ∑ _ ∈ range (R+1),(n+1)^R := by
      apply sum_le_sum
      intro r hr
      rw [card_powersetCard]
      exact (Nat.choose_le_pow ..).trans <|
        (Nat.pow_le_pow_left (hJ.trans (Nat.le_succ n)) _).trans <|
        Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (mem_range.mp hr))
    _ = _ := by simp

omit [Fintype K] in
private theorem compactBrun_band_dvd_card {I : Finset K[X]} {F : K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hF : F.Monic) :
    (I.filter (· ∣ F)).card ≤ F.natDegree := by
  let S := I.filter (· ∣ F)
  have facts (P : K[X]) (hp : P ∈ S) := hI P (mem_filter.mp hp).1
  have hM (P : K[X]) (hp : P ∈ S) := (facts P hp).1
  have hprod : (∏ P ∈ S,P) ∣ F := by
    refine Finset.prod_dvd_of_coprime ?_ (fun P hp => (mem_filter.mp hp).2)
    intro P hp Q hq hpq
    apply (facts P hp).2.coprime_iff_not_dvd.mpr
    intro h
    exact hpq (eq_of_monic_of_associated (facts P hp).1 (facts Q hq).1
      ((facts P hp).2.associated_of_dvd (facts Q hq).2 h))
  change S.card ≤ F.natDegree
  refine le_trans ?_ (natDegree_le_of_dvd hprod hF.ne_zero)
  rw [natDegree_prod_of_monic _ _ hM]
  calc
    _ = ∑ _ ∈ S,1 := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro P hp
      exact Irreducible.natDegree_pos (facts P hp).2

omit [Fintype K] in
private theorem compactBrun_select_card {T : Finset (Finset K[X])}
    {J : Finset K[X]} {F : K[X]} {n R : ℕ}
    (hI : ∀ P ∈ J, P.Monic ∧ Irreducible P) (hF : F.Monic) (hn : F.natDegree ≤ n)
    (hs : ∀ S ∈ T, S ⊆ J ∧ S.card ≤ R ∧ (∏ P ∈ S,P) ∣ F) :
    T.card ≤ (R+1)*(n+1)^R := by
  have hsub : T ⊆ (J.filter (· ∣ F)).powerset.filter (fun S => S.card ≤ R) := by
    intro S hS
    obtain ⟨hS,hsc,hdiv⟩ := hs S hS
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hsc⟩
    intro P hp
    exact mem_filter.mpr ⟨hS hp,(dvd_prod_of_mem (fun P : K[X] => P) hp).trans hdiv⟩
  exact (card_le_card hsub).trans
    (compactBrun_trunc_card _ ((compactBrun_band_dvd_card hI hF).trans hn))

omit [Fintype K] in
theorem compactBrunU_abs_envelope {I : Finset K[X]} {F : K[X]} {n R : ℕ}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hF : F.Monic) (hn : F.natDegree ≤ n) :
    |compactBrunU I R F| ≤ compactBrunEnvelope n R := by
  simp only [compactBrunU,compactBrunWeight,one_mul,← sum_filter]
  let T := I.powerset.filter (fun S => S.card ≤ R ∧ (∏ P ∈ S,P) ∣ F)
  calc
    _ ≤ ∑ S ∈ T, |(-1:ℝ)^S.card| := abs_sum_le_sum_abs _ _
    _ = T.card := by simp
    _ ≤ _ := by
      unfold compactBrunEnvelope
      exact_mod_cast compactBrun_select_card hI hF hn (R := R) (T := T) (fun S hS => by
        obtain ⟨hs,hcard,hd⟩ := mem_filter.mp hS
        exact ⟨mem_powerset.mp hs,hcard,hd⟩)

omit [Fintype K] in
theorem compactBrunTagsOn_abs_envelope {I : Finset K[X]} {F : K[X]} {n R e : ℕ}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hF : F.Monic) (hn : F.natDegree ≤ n)
    (a : K[X] → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ A, A.Monic → A.natDegree ≤ n → |a A| ≤ C) :
    |compactBrunTagsOn I R e a F| ≤ compactBrunEnvelope n R * C := by
  simp only [compactBrunTagsOn,← sum_filter]
  let T := (compactBrunTags I R e).filter (fun S => (∏ P ∈ S,P) ∣ F)
  calc
    _ ≤ ∑ S ∈ T, |a (F /ₘ (∏ P ∈ S,P))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ T,C := by
      apply sum_le_sum
      intro S hS
      obtain ⟨hs,hd⟩ := mem_filter.mp hS
      have hS' := (mem_compactBrunTags.mp hs).1
      obtain ⟨hA,_,hdeg⟩ :=
        compactBrun_quotient hF (compactBrun_tag_squarefree I hI hS').1 hd
      exact ha _ hA (by omega)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hC
      unfold compactBrunEnvelope
      exact_mod_cast compactBrun_select_card hI hF hn (R := R) (T := T) (fun S hS => by
        obtain ⟨hs,hd⟩ := mem_filter.mp hS
        have hs' := mem_compactBrunTags.mp hs
        exact ⟨hs'.1,hs'.2.2.1,hd⟩)

theorem compactBrunRow_envelope {F : K[X]} {n i : ℕ}
    (hF : F.Monic) (hn : F.natDegree ≤ n) (a b : K[X] → ℝ) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ D, D.Monic → D.natDegree ≤ n → |a D| ≤ A)
    (hb : ∀ D, D.Monic → D.natDegree ≤ n → |b D| ≤ B) :
    |compactBrunRow i a b F| ≤ compactBrunTau F * (A*B) := by
  unfold compactBrunRow
  calc
    _ ≤ ∑ D ∈ compactBrunDivs i F, |a D * b (F /ₘ D)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ compactBrunDivs i F,A*B := by
      apply sum_le_sum
      intro D hD
      obtain ⟨hm,_,hd⟩ := mem_compactBrunDivs.mp hD
      obtain ⟨hm',_,hdeg⟩ := compactBrun_quotient hF hm hd
      rw [abs_mul]
      exact mul_le_mul (ha D hm (by omega)) (hb _ hm' (by omega)) (abs_nonneg _) hA
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hA hB)
      exact_mod_cast card_le_card (fun D hd =>
        (Part36b1b.mem_monicDivisorsK hF.ne_zero).mpr
        ⟨(mem_compactBrunDivs.mp hd).1,(mem_compactBrunDivs.mp hd).2.2⟩ :
          compactBrunDivs i F ⊆ Part36b1b.monicDivisorsK F)

attribute [local instance] fintypeMonicDegK

private theorem compactBrun_square_sum_eq (n : ℕ) {Q : K[X]} (hm : Q.Monic)
    (hq : Q.natDegree ≤ n) (f : K[X] → ℝ) :
    (∑ F : MonicDegK K n, if Q ∣ F.val then f F.val else 0) =
      ∑ V : MonicDegK K (n-Q.natDegree), f (Q*V.val) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun V _ => (⟨Q*V.val, hm.mul V.property.1, by
    rw [hm.natDegree_mul V.property.1,V.property.2]; omega⟩ : MonicDegK K n))
  · intro V _
    exact mem_filter.mpr ⟨mem_univ _,dvd_mul_right ..⟩
  · intro V _ W _ he
    exact Subtype.ext (mul_left_cancel₀ hm.ne_zero (congrArg Subtype.val he))
  · intro F hf
    have h := (mem_filter.mp hf).2
    obtain ⟨hm',he,hd⟩ := compactBrun_quotient F.property.1 hm h
    refine ⟨⟨F.val /ₘ Q,hm',?_⟩,mem_univ _,Subtype.ext he⟩
    have hi := F.property.2
    omega
  · intros
    rfl

/-- Weighted short-square incidence. This uses only the already
formalized monic-layer *second* divisor moment. -/
theorem compactBrun_square_second_moment (n : ℕ) {P : K[X]}
    (hm : P.Monic) (hp : Irreducible P) :
    (∑ F : MonicDegK K n, if P^2 ∣ F.val then compactBrunTau F.val^2 else 0) ≤
      9 * ((n+1:ℕ):ℝ)^3 * (qK K:ℝ)^n * (compactBrunNorm P)^2 := by
  by_cases hd : (P^2).natDegree ≤ n
  · rw [compactBrun_square_sum_eq n (hm.pow 2) hd (fun G => compactBrunTau G^2)]
    have hdom (V : MonicDegK K (n-(P^2).natDegree)) :
        compactBrunTau (P^2*V.val)^2 ≤ 9 * (compactBrunTau V.val)^2 := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ compactBrunTau (P^2*V.val))
        (show compactBrunTau (P^2*V.val) ≤ 3*(compactBrunTau V.val) by
          exact_mod_cast divisor_card_prime_square_mul_le hm hp V.property.1) 2
      nlinarith only [h]
    calc
      _ ≤ ∑ V : MonicDegK K (n-(P^2).natDegree), 9 * compactBrunTau V.val^2 :=
        sum_le_sum fun V _ => hdom V
      _ ≤ 9 * (((n-(P^2).natDegree+1:ℕ):ℝ)^3 * (qK K:ℝ)^(n-(P^2).natDegree)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (Part48e.divisor_second_moment (K := K)
          (n-(P^2).natDegree)) (by norm_num)
      _ ≤ _ := by
        have hq : (0:ℝ) < qK K := by exact_mod_cast Fintype.card_pos
        have hrate : (qK K:ℝ)^(n-(P^2).natDegree) =
            (qK K:ℝ)^n * (compactBrunNorm P)^2 := by
          rw [compactBrunNorm,one_div_pow, ← pow_mul, mul_comm P.natDegree 2, mul_one_div]
          rw [← natDegree_pow P 2]
          apply (eq_div_iff (by positivity)).mpr
          rw [← pow_add, Nat.sub_add_cancel hd]
        rw [hrate]
        have hk : ((n-(P^2).natDegree+1:ℕ):ℝ)^3 ≤ ((n+1:ℕ):ℝ)^3 :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show n-(P^2).natDegree+1 ≤ n+1 by omega)) _
        calc
          _ ≤ 9 * (((n+1:ℕ):ℝ)^3 * ((qK K:ℝ)^n * (compactBrunNorm P)^2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (by positivity)) (by norm_num)
          _ = _ := by ring
  · have hz : ∀ F : MonicDegK K n, ¬ P^2 ∣ F.val := by
      intro F hF
      exact hd ((natDegree_le_of_dvd hF F.property.1.ne_zero).trans_eq F.property.2)
    simp only [hz,ite_false,sum_const_zero]
    positivity

theorem compactBrun_bad_second_moment (n : ℕ) {I : Finset K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) :
    (∑ F : MonicDegK K n, if compactBrunGood I F.val then 0 else compactBrunTau F.val^2) ≤
      9 * ((n+1:ℕ):ℝ)^3 * (qK K:ℝ)^n * (∑ P ∈ I,(compactBrunNorm P)^2) := by
  calc
    _ ≤ ∑ F : MonicDegK K n, ∑ P ∈ I, if P^2 ∣ F.val then compactBrunTau F.val^2 else 0 := by
      apply sum_le_sum
      intro F _
      by_cases hg : compactBrunGood I F.val
      · rw [ite_eq_left hg]
        exact sum_nonneg (fun P _ => by split_ifs <;> positivity)
      · rw [ite_eq_right hg]
        unfold compactBrunGood at hg
        push Not at hg
        obtain ⟨P,hP,hd⟩ := hg
        have hz (Q : K[X]) (_ : Q ∈ I) :
            0 ≤ (if Q^2 ∣ F.val then compactBrunTau F.val^2 else (0:ℝ)) := by
          split_ifs <;> positivity
        exact (show (compactBrunTau F.val)^2 =
          (if P^2 ∣ F.val then compactBrunTau F.val^2 else (0:ℝ)) from
          (ite_eq_left hd).symm).le.trans (single_le_sum hz hP)
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      exact sum_le_sum (fun P hp => compactBrun_square_second_moment n (hI P hp).1 (hI P hp).2)

/-- Weighted bad short-square rows before restoring the four actual
Möbius terms. Here the other row is unconditioned and truly shifted. -/
theorem compactBrun_bad_cross [CharP K 2] {n : ℕ} {h : K[X]} (hd : h.degree < n)
    {I : Finset K[X]} (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) :
    (∑ F : MonicDegK K n, if compactBrunGood I F.val ∧ compactBrunGood I (F.val+h)
      then 0 else compactBrunTau F.val * compactBrunTau (F.val+h)) ≤
      6 * ((n+1:ℕ):ℝ)^3 * (qK K:ℝ)^n * Real.sqrt (∑ P ∈ I,(compactBrunNorm P)^2) := by
  let a (F : K[X]) : ℝ := if compactBrunGood I F then 0 else compactBrunTau F
  let b (F : K[X]) : ℝ := compactBrunTau F
  let M : ℝ := ((n+1:ℕ):ℝ)^3 * (qK K:ℝ)^n
  let W : ℝ := ∑ P ∈ I,(compactBrunNorm P)^2
  have hW : 0 ≤ W := sum_nonneg fun _ _ => sq_nonneg _
  have hM : 0 ≤ M := by positivity
  have hA : (∑ F : MonicDegK K n, (a F.val)^2) ≤ 9*M*W := by
    have h := compactBrun_bad_second_moment n hI
    rw [mul_assoc 9] at h
    refine le_trans (le_of_eq (sum_congr rfl ?_)) h
    intro F _
    unfold a
    split_ifs <;> simp
  have hB : (∑ F : MonicDegK K n,(b (F.val+h))^2) ≤ M := by
    have hs : (∑ F : MonicDegK K n,(b (F.val+h))^2) = ∑ F : MonicDegK K n,(b F.val)^2 := by
      apply Fintype.sum_equiv (monicMovingShift hd)
      intro F
      rfl
    rw [hs]
    exact Part48e.divisor_second_moment n
  have hleft : (∑ F : MonicDegK K n, a F.val * b (F.val+h)) ≤ 3*M*Real.sqrt W := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (MonicDegK K n))
      (fun F => a F.val) (fun F => b (F.val+h))
    have hb' : (∑ F : MonicDegK K n,a F.val*b (F.val+h))^2 ≤ (3*M*Real.sqrt W)^2 :=
      hcs.trans <| (mul_le_mul hA hB (sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity : 0 ≤ 9*M*W)).trans_eq (by
          rw [mul_pow,Real.sq_sqrt hW]
          ring)
    have he := Real.sqrt_le_sqrt hb'
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity : 0 ≤ 3*M*Real.sqrt W)] at he
    exact (le_abs_self _).trans he
  have hright : (∑ F : MonicDegK K n, b F.val * a (F.val+h)) ≤ 3*M*Real.sqrt W := by
    refine (le_of_eq ?_).trans hleft
    apply Fintype.sum_equiv (monicMovingShift hd)
    intro F
    change b F.val * a (F.val+h) = a (F.val+h) * b ((F.val+h)+h)
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero,mul_comm]
  calc
    _ ≤ ∑ F : MonicDegK K n, (a F.val * b (F.val+h) + b F.val * a (F.val+h)) := by
      apply sum_le_sum
      intro F _
      by_cases hF : compactBrunGood I F.val <;> by_cases hG : compactBrunGood I (F.val+h)
      · simp [a,b,hF,hG]
      · simp [a,b,hF,hG]
      · simp [a,b,hF,hG]
      · simp only [a,b,hF,hG,false_and,ite_false]
        exact le_add_of_nonneg_right (by positivity)
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact (add_le_add hleft hright).trans_eq (by unfold M W; ring)

private theorem compactBrun_row_envelopes {I : Finset K[X]} {F : K[X]} {n R i e : ℕ}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hF : F.Monic) (hn : F.natDegree ≤ n) :
    let C := compactBrunTau F * (compactBrunEnvelope n R)^2
    |compactBrunPlain i F| ≤ C ∧ |compactBrunShort I R i F| ≤ C ∧
      |compactBrunDouble I R i F| ≤ C ∧ |compactBrunDown I R i e F| ≤ C ∧
      |compactBrunUp I R i e F| ≤ C := by
  intro C
  let H := compactBrunEnvelope n R
  have h1 : 1 ≤ H := compactBrunEnvelope_one_le n R
  have h0 : 0 ≤ H := (by norm_num : (0:ℝ) ≤ 1).trans h1
  have h2 : H ≤ H^2 := by simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right h1 h0
  have hτ : 0 ≤ compactBrunTau F := by positivity
  have hO : ∀ G : K[X], G.Monic → G.natDegree ≤ n → |(1:ℝ)| ≤ 1 :=
    fun _ _ _ => by norm_num
  have hm (G : K[X]) (_ : G.Monic) (_ : G.natDegree ≤ n) : |compactBrunMu G| ≤ 1 := by
    exact_mod_cast abs_muK_le_one G
  have hU (G : K[X]) (hg : G.Monic) (hGn : G.natDegree ≤ n) :
      |compactBrunU I R G| ≤ H := compactBrunU_abs_envelope hI hg hGn
  have hBoth (G : K[X]) (hg : G.Monic) (hd : G.natDegree ≤ n) :
      |compactBrunMu G * compactBrunU I R G| ≤ H := by
    rw [abs_mul, ← one_mul (a := H)]
    exact mul_le_mul (hm G hg hd) (hU G hg hd) (abs_nonneg _) (by norm_num)
  have hDown (G : K[X]) (hg : G.Monic) (hd : G.natDegree ≤ n) :
      |compactBrunMu G * compactBrunTagsOn I R e (fun _ => 1) G| ≤ H := by
    rw [abs_mul, ← one_mul (a := H)]
    have ht : |compactBrunTagsOn I R e (fun _ => 1) G| ≤ H := by
      simpa only [mul_one] using
        compactBrunTagsOn_abs_envelope (e := e) hI hg hd (fun _ => 1) (by norm_num) hO
    exact mul_le_mul (hm G hg hd) ht (abs_nonneg _) (by norm_num)
  have hUp (G : K[X]) (hg : G.Monic) (hd : G.natDegree ≤ n) :
      |compactBrunTagsOn I R e (compactBrunU I R) G| ≤ H^2 := by
    simpa only [pow_two] using
      compactBrunTagsOn_abs_envelope hI hg hd (compactBrunU I R) h0 hU
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine (compactBrunRow_envelope hF hn _ _ (by norm_num) (by norm_num) hO hm).trans ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (h1.trans h2) hτ
  · refine (compactBrunRow_envelope hF hn _ _ h0 (by norm_num) hU hm).trans ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 hτ
  · simpa only [C,pow_two] using compactBrunRow_envelope (i := i) hF hn
      (compactBrunU I R) (fun G => compactBrunMu G * compactBrunU I R G) h0 h0 hU hBoth
  · refine (compactBrunRow_envelope hF hn _ _ (by norm_num) h0 hO hDown).trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_left h2 hτ
  · simpa only [mul_one] using compactBrunRow_envelope hF hn
      (compactBrunTagsOn I R e (compactBrunU I R)) compactBrunMu (sq_nonneg H) (by norm_num) hUp hm

/-- The short-square error's only large pointwise factors are two
ordinary divisor counts; all tag weights have the explicit envelope. -/
theorem compactBrunCorrection_abs_le {I : Finset K[X]} {n R z i j : ℕ} {F G : K[X]}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P)
    (hF : F.Monic) (hG : G.Monic) (hf : F.natDegree ≤ n) (hg : G.natDegree ≤ n) :
    |compactBrunCorrection I R z i j F G| ≤
      if compactBrunGood I F ∧ compactBrunGood I G then 0 else
        ((4:ℝ)*((R*z+1:ℕ):ℝ)+2) * (compactBrunEnvelope n R)^4 *
          (compactBrunTau F * compactBrunTau G) := by
  let H := compactBrunEnvelope n R
  let A := compactBrunTau F * H^2
  let B := compactBrunTau G * H^2
  have h (x y : ℝ) (hx : |x| ≤ A) (hy : |y| ≤ B) : |x*y| ≤ A*B := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have hFr (e : ℕ) := compactBrun_row_envelopes (R := R) (i := i) (e := e) hI hF hf
  have hGr (e : ℕ) := compactBrun_row_envelopes (R := R) (i := j) (e := e) hI hG hg
  unfold compactBrunCorrection
  split_ifs with hgood
  · norm_num
  · have hplain := h _ _ (hFr 0).1 (hGr 0).1
    have hdouble := h _ _ (hFr 0).2.2.1 (hGr 0).2.2.1
    have hfour : |compactBrunFourAt I R z i j F G| ≤ ((R*z+1:ℕ):ℝ)*(4*(A*B)) := by
      unfold compactBrunFourAt
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ ∈ range (R*z+1), 4*(A*B) := by
          apply sum_le_sum
          intro e _
          obtain ⟨_,hFs,hFb,hFd,hFu⟩ := hFr e
          obtain ⟨hGp,hGs,_,hGd,hGu⟩ := hGr e
          have hb1 := h _ _ hFd hGp
          have hb2 := h _ _ hFs hGd
          have hb3 := h _ _ hFu hGs
          have hb4 := h _ _ hFb hGu
          exact ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hb1 hb2)) hb3))
            hb4)).trans_eq (by ring)
        _ = _ := by simp
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    refine (add_le_add ((abs_add_le _ _).trans (add_le_add hplain hfour)) hdouble).trans_eq ?_
    unfold A B H
    ring

/-- Restoring the discarded short-square rows is controlled in the
same ungated mass. The original correction itself keeps J_h. -/
theorem compactBrunActualCorrection_le [CharP K 2] {n : ℕ} {h : K[X]}
    (hd : h.degree < n) {I : Finset K[X]} (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P)
    (R z i j : ℕ) :
    |∑ F : MonicDegK K n, if IsCoprime h F.val then
      compactBrunCorrection I R z i j F.val (F.val+h) else 0| ≤
    (((4:ℝ)*((R*z+1:ℕ):ℝ)+2) * (compactBrunEnvelope n R)^4) *
      (6 * ((n+1:ℕ):ℝ)^3 * (qK K:ℝ)^n * Real.sqrt (∑ P ∈ I,(compactBrunNorm P)^2)) := by
  let C := ((4:ℝ)*((R*z+1:ℕ):ℝ)+2) * (compactBrunEnvelope n R)^4
  have hC : 0 ≤ C := by positivity
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (compactBrun_bad_cross hd hI) hC)
  rw [mul_sum]
  apply sum_le_sum
  intro F _
  have hF := F.property
  have hG : (F.val+h).Monic ∧ (F.val+h).natDegree = n := (monicMovingShift hd F).property
  have H := compactBrunCorrection_abs_le (R := R) (z := z) (i := i) (j := j)
    hI hF.1 hG.1 hF.2.le hG.2.le
  by_cases hc : IsCoprime h F.val
  · rw [ite_eq_left hc]
    simpa only [mul_ite,mul_zero,C] using H
  · rw [ite_eq_right hc,abs_zero]
    exact mul_nonneg hC (by split_ifs <;> positivity)

/-- L² mass of the short band, with no lower bound on z required. -/
theorem compactBrunBand_sqrt_mass [CharP K 2] {n u z : ℕ}
    (hn : 1 ≤ n) (hz : z ≤ n) :
    Real.sqrt (∑ P ∈ compactBrunBand K (30*u^4) z,(compactBrunNorm P)^2) ≤
      ((n+1:ℕ):ℝ) / (2:ℝ)^(15*u^4) := by
  let I := compactBrunBand K (30*u^4) z
  have hq : (2:ℝ) ≤ qK K := qK_cast_ge_two (K := K)
  have h0 : (1:ℝ) < qK K := by linarith
  have hIsub : I ⊆ smoothPrimesK K n := by
    intro P hP
    obtain ⟨hp,hirr,_,hdeg⟩ := mem_compactBrunBand.mp hP
    exact mem_smoothPrimesK_iff.mpr ⟨hp,hirr,hdeg.trans hz⟩
  have hmass := compactBrun_band_mass I hn hIsub
  have hP (P : K[X]) (hp : P ∈ I) :
      compactBrunNorm P ≤ 1 / (2:ℝ)^(30*u^4) := by
    unfold compactBrunNorm
    apply one_div_le_one_div_of_le (by positivity)
    exact (pow_le_pow_left₀ (by norm_num) hq _).trans
      (pow_le_pow_right₀ h0.le (mem_compactBrunBand.mp hp).2.2.1)
  have hsingle : ∑ P ∈ I,(compactBrunNorm P)^2 ≤
      (Real.log n + 1) / (2:ℝ)^(30*u^4) := by
    calc
      _ ≤ ∑ P ∈ I, compactBrunNorm P * (1 / (2:ℝ)^(30*u^4)) := by
        apply sum_le_sum
        intro P hp
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (hP P hp) (by unfold compactBrunNorm; positivity)
      _ ≤ _ := by
        rw [← sum_mul,mul_one_div]
        exact div_le_div_of_nonneg_right hmass (by positivity)
  have hN : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hlog : Real.log n + 1 ≤ ((n+1:ℕ):ℝ)^2 := by
    have h : Real.log n ≤ (n:ℝ)-1 := Real.log_le_sub_one_of_pos (by positivity)
    have hs : ((n+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ)^2 := by
      simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hN (by positivity)
    exact (show Real.log n+1 ≤ ((n+1:ℕ):ℝ) by push_cast; linarith).trans hs
  calc
    _ ≤ Real.sqrt (((n+1:ℕ):ℝ)^2 / (2:ℝ)^(30*u^4)) :=
      Real.sqrt_le_sqrt (hsingle.trans (div_le_div_of_nonneg_right hlog (by positivity)))
    _ = _ := by rw [← show ((2:ℝ)^(15*u^4))^2 = (2:ℝ)^(30*u^4) by rw [← pow_mul]; congr 1; omega,
        ← div_pow,Real.sqrt_sq (by positivity)]

/-- Whole-cell correction is negligible even when multiplied by n⁴,
so this pays separately for every compact cell and its n² weight. -/
theorem compactBrunActualCorrection_scaled [CharP K 2] {n u i j : ℕ} {h : K[X]}
    (hd : h.degree < n) (hn : 1 ≤ n) (hu : 22 ≤ u) (hn2 : n ≤ 2^u) (hbudget : 30*u^7 ≤ n) :
    ((n+1:ℕ):ℝ)^4 * |∑ F : MonicDegK K n, if IsCoprime h F.val then
      compactBrunCorrection (compactBrunBand K (30*u^4) (n/u^3)) (24*u) (n/u^3)
        i j F.val (F.val+h) else 0| / (qK K:ℝ)^n ≤ 36 / (2:ℝ)^u := by
  let R := 24*u
  let z := n/u^3
  let I := compactBrunBand K (30*u^4) z
  let N : ℝ := ((n+1:ℕ):ℝ)
  let Q : ℝ := (qK K:ℝ)^n
  let C := ((4:ℝ)*((R*z+1:ℕ):ℝ)+2) * (compactBrunEnvelope n R)^4
  let S := Real.sqrt (∑ P ∈ I,(compactBrunNorm P)^2)
  have hz : z ≤ n := Nat.div_le_self .. 
  have hR : R ≤ n := by
    have hu' : u ≤ u^7 := le_self_pow₀ (by omega : 1 ≤ u) (by decide)
    dsimp only [R]
    omega
  have hN : (1:ℝ) ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hQ : 0 < Q := by dsimp [Q]; exact pow_pos (by exact_mod_cast Fintype.card_pos) n
  have hC : 0 ≤ C := by positivity
  have hRt : ((R*z+1:ℕ):ℝ) ≤ N^2 := by
    dsimp [N]
    exact_mod_cast (show R*z+1 ≤ (n+1)^2 from by
      have h1 := Nat.mul_le_mul hR hz
      nlinarith)
  have hEnv : compactBrunEnvelope n R ≤ N^(R+1) := by
    unfold compactBrunEnvelope N
    push_cast
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hR) (by positivity)
  have hone : 1 ≤ N^2 := one_le_pow₀ hN
  have hEnv0 : 0 ≤ compactBrunEnvelope n R := by unfold compactBrunEnvelope; positivity
  have hC' : C ≤ 6*N^2*(N^(R+1))^4 := by
    apply mul_le_mul (by linarith) (pow_le_pow_left₀ hEnv0 hEnv _)
      (by positivity) (by positivity)
  have hS : S ≤ N / (2:ℝ)^(15*u^4) := compactBrunBand_sqrt_mass hn hz
  have hI (P : K[X]) (hP : P ∈ I) : P.Monic ∧ Irreducible P :=
    ⟨(mem_compactBrunBand.mp hP).1,(mem_compactBrunBand.mp hP).2.1⟩
  have herr := compactBrunActualCorrection_le hd hI R z i j
  let t := 4+2+(R+1)*4+3+1
  have hN2 : N ≤ (2:ℝ)^(u+1) := by
    dsimp [N]
    have hlt : n+1 ≤ 2^(u+1) := by
      rw [pow_succ]
      have hp : 0 < 2^u := by positivity
      omega
    exact_mod_cast hlt
  have ht : t ≤ 110*u := by dsimp [t,R]; omega
  have ht' : (u+1)*t+u ≤ 15*u^4 := by
    have hu2 : 16 ≤ u^2 := Nat.pow_le_pow_left (by omega : 4 ≤ u) 2
    have hlin : u ≤ u^2 := le_self_pow₀ (by omega : 1 ≤ u) (by decide)
    have hU : (u+1)*t ≤ 220*u^2 := by
      exact (Nat.mul_le_mul (by omega : u+1 ≤ 2*u) ht).trans_eq (by ring)
    calc
      _ ≤ 221*u^2 := by omega
      _ ≤ (15*u^2)*u^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  calc
    _ ≤ (N^4 * (C * (6*N^3*Q*S))) / Q := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left herr (by positivity)) hQ.le
    _ = N^4 * C * (6*N^3*S) := by field_simp
    _ ≤ N^4 * (6*N^2*(N^(R+1))^4) * (6*N^3*(N/(2:ℝ)^(15*u^4))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hC' (by positivity))
        (mul_le_mul_of_nonneg_left hS (by positivity)) (by positivity) (by positivity)
    _ = 36 * N^t / (2:ℝ)^(15*u^4) := by
      unfold t
      simp only [pow_add,pow_mul,pow_one]
      ring
    _ ≤ 36 * ((2:ℝ)^(u+1))^t / (2:ℝ)^(15*u^4) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN2 _) (by norm_num)) (by positivity)
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      simp only [← pow_mul,mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ht') (by norm_num)

/-- The exact signed correction from the four moves, with the original
unit gate and the prescribed S94 parameters. -/
def compactBrunActualCorrection (n u i j : ℕ) (h : K[X]) : ℝ :=
  ∑ F : MonicDegK K n, if IsCoprime h F.val then
    compactBrunCorrection (compactBrunBand K (30*u^4) (n/u^3)) (24*u) (n/u^3)
      i j F.val (F.val+h) else 0

/-- The entire square-heavy restoration is negligible, even before
restricting the cells to the thin seam. -/
theorem compactBrunActualCorrection_uniform [CharP K 2] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ h : K[X], h.degree < n →
      ∀ T ⊆ ((range (n+1)) ×ˢ (range (n+1))),
        (n:ℝ)^2 * (∑ p ∈ T, |compactBrunActualCorrection n (Nat.clog 2 n)
          p.1 p.2 h / (qK K:ℝ)^n|) < ε := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).comp compactBrun_clog_atTop
  have ht' := ht.const_mul 36
  rw [mul_zero] at ht'
  filter_upwards [compactBrun_clog_budget, ht'.eventually (gt_mem_nhds hε)] with n H hsmall
  intro h hd T hT
  obtain ⟨hn,hu,hn2,hbud⟩ := H
  let u := Nat.clog 2 n
  let N := ((n+1:ℕ):ℝ)
  let q := (qK K:ℝ)^n
  have hN : 0 < N := by dsimp [N]; positivity
  have hq : 0 < q := pow_pos (by exact_mod_cast Fintype.card_pos) n
  have hsmall' : 36 / (2:ℝ)^u < ε := by simpa only [Function.comp_apply, one_div_pow,mul_one_div] using hsmall
  have hcard : (T.card:ℝ) ≤ N^2 := by
    dsimp only [N]
    exact_mod_cast (show T.card ≤ (n+1)^2 from (card_le_card hT).trans_eq (by simp [pow_two]))
  have hpoint (p : ℕ × ℕ) :
      |compactBrunActualCorrection n u p.1 p.2 h / q| ≤
        36 / ((2:ℝ)^u*N^4) := by
    have hs := compactBrunActualCorrection_scaled (i := p.1) (j := p.2) hd hn hu hn2 hbud
    rw [abs_div,abs_of_pos hq]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = (2:ℝ)^u * (N^4 * |compactBrunActualCorrection n u p.1 p.2 h| / q) := by ring
      _ ≤ (2:ℝ)^u * (36 / (2:ℝ)^u) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 36 := by field_simp
  have hsum : (∑ p ∈ T, |compactBrunActualCorrection n u p.1 p.2 h / q|) ≤
      N^2 * (36 / ((2:ℝ)^u*N^4)) := by
    calc
      _ ≤ ∑ _ ∈ T, 36 / ((2:ℝ)^u*N^4) := sum_le_sum fun p _ => hpoint p
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hnle : (n:ℝ)^2 ≤ N^2 := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [N]
    exact_mod_cast Nat.le_succ n
  calc
    _ ≤ N^2 * (∑ p ∈ T, |compactBrunActualCorrection n u p.1 p.2 h / q|) :=
      mul_le_mul_of_nonneg_right hnle (sum_nonneg fun _ _ => abs_nonneg _)
    _ ≤ N^2 * (N^2 * (36 / ((2:ℝ)^u*N^4))) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 36 / (2:ℝ)^u := by field_simp
    _ < ε := hsmall'

end
end SuperPolyChar2.Part63
