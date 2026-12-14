import SuperPolyChar2.Part63S94Ch2Euler

/-! S94 Ch1: the exact h-gated double Euler main term. The small
finite-indexing helper proofs below match Ch2; they are local to this
module, so the already-audited Ch2 source remains untouched. -/

namespace SuperPolyChar2.Part63
open Polynomial Finset UniqueFactorizationMonoid Filter EulerRelative
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open Part36b1b Part46f Part46h1
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 1000000

private theorem ch2_geom_le {u : ℝ} (hu : 0 ≤ u) (hu₁ : u < 1) (J : ℕ) :
    (∑ e ∈ range J, u^e) ≤ 1/(1-u) := by
  apply (le_div_iff₀ (sub_pos.mpr hu₁)).mpr
  rw [show (∑ e ∈ range J, u^e)*(1-u) = -((∑ e ∈ range J, u^e)*(u-1)) by ring,
    geom_sum_mul]
  linarith only [pow_nonneg hu J]


private theorem ch2_powForm_monic {s : Finset K[X]} (hm : ∀ P ∈ s,P.Monic)
    (e : s → ℕ) : (ch2PowForm s e).Monic :=
  monic_prod_of_monic _ _ (fun P _ => (hm P.val P.property).pow _)


private theorem ch2_powForm_mult {s : Finset K[X]}
    (hm : ∀ P ∈ s,P.Monic) (hi : ∀ P ∈ s,Irreducible P)
    (e : s → ℕ) (P : K[X]) :
    multK (ch2PowForm s e) P = if hp : P ∈ s then e ⟨P,hp⟩ else 0 := by
  have sm (Q : s) : (Q.val ^ e Q).Monic := (hm Q Q.property).pow _
  have hsum (u : Finset s) : multK (∏ Q ∈ u, Q.val ^ e Q) P =
      ∑ Q ∈ u, multK (Q.val ^ e Q) P := by
    induction u using Finset.induction_on with
    | empty => simp [multK]
    | @insert Q u hQu ih =>
      rw [prod_insert hQu,sum_insert hQu]
      have hun := (monic_prod_of_monic u _ (fun V _ => sm V)).ne_zero
      unfold multK at ih ⊢
      rw [normalizedFactors_mul (sm Q).ne_zero hun,Multiset.count_add,ih]
  have hl (Q : s) : multK (Q.val ^ e Q) P = if P=Q.val then e Q else 0 := by
    unfold multK
    rw [(hi Q Q.property).normalizedFactors_pow,(hm Q Q.property).normalize_eq_self,
      Multiset.count_replicate]
    by_cases hQP : Q.val = P
    · simp [hQP]
    · simp [hQP,Ne.symm hQP]
  unfold ch2PowForm
  rw [hsum]
  simp_rw [hl]
  by_cases hp : P ∈ s
  · rw [dite_eq_left hp,sum_eq_single (⟨P,hp⟩ : s)]
    · simp
    · intro Q _ hQ
      exact ite_eq_right (fun h => hQ (Subtype.ext h.symm))
    · simp
  · rw [dite_eq_right hp]
    apply sum_eq_zero
    intro Q _
    have hh : P ≠ Q.val := fun he => hp (he.symm ▸ Q.property)
    rw [ite_eq_right hh]


private theorem ch2_powForm_support {s : Finset K[X]}
    (hm : ∀ P ∈ s,P.Monic) (hi : ∀ P ∈ s,Irreducible P) (e : s → ℕ) :
    irredSuppK (ch2PowForm s e) = (univ.filter fun P : s => e P ≠ 0).image Subtype.val := by
  have hf := (ch2_powForm_monic hm e).ne_zero
  ext P
  simp only [mem_image,mem_filter,mem_univ,true_and]
  constructor
  · intro hp
    have hpos := multK_pos_of_mem_irredSuppK hp
    rw [ch2_powForm_mult hm hi] at hpos
    split at hpos
    · next h => exact ⟨⟨P,h⟩,hpos.ne',rfl⟩
    · omega
  · rintro ⟨Q,hQ,rfl⟩
    refine (mem_irredSuppK_iff hf).mpr ⟨hm Q Q.property,hi Q Q.property,?_⟩
    apply (dvd_iff_multK_pos (hm Q Q.property) (hi Q Q.property).prime hf).mpr
    rw [ch2_powForm_mult hm hi,dite_eq_left Q.property]
    exact Nat.pos_of_ne_zero hQ


private theorem ch2_powForm_injective {s : Finset K[X]}
    (hm : ∀ P ∈ s,P.Monic) (hi : ∀ P ∈ s,Irreducible P) :
    Function.Injective (ch2PowForm s) := by
  intro e f hef
  funext P
  have h := congrArg (fun F => multK F P.val) hef
  simpa [ch2_powForm_mult hm hi, P.property] using h


variable [Fintype K]

private theorem ch2_sqfree_divisor_powerset {F : K[X]} (hm : F.Monic) (v : K[X] → ℝ) :
    (∑ D ∈ (monicDivisorsK F).filter Squarefree, v D) =
      ∑ U ∈ (irredSuppK F).powerset, v (∏ p ∈ U,p) := by
  classical
  let T := irredSuppK F
  let prodP := fun U : Finset K[X] => ∏ p ∈ U,p
  have stats {U : Finset K[X]} (hu : U ⊆ T) :
      (prodP U).Monic ∧ Squarefree (prodP U) ∧ irredSuppK (prodP U)=U ∧ prodP U ∣ F := by
    have hm' (p) (hp:p∈U) := monic_of_mem_irredSuppK (hu hp)
    have hprime (p) (hp:p∈U) := prime_of_mem_irredSuppK (hu hp)
    exact ⟨monic_prod_of_monic U id hm', squarefree_of_monic_prod_primes_K U hm' hprime,
      irredSuppK_prod_monic_primes U (fun p h => ⟨hm' p h,hprime p h⟩),
      (prod_monic_primes_dvd_iff_K hm' hprime F).mpr (fun p h =>
        ((mem_irredSuppK_iff hm.ne_zero).mp (hu h)).2.2)⟩
  have setEq : (monicDivisorsK F).filter Squarefree = T.powerset.image prodP := by
    ext D
    constructor
    · intro hd
      obtain ⟨hd,hs⟩ := mem_filter.mp hd
      obtain ⟨hD,hDF⟩ := (mem_monicDivisorsK hm.ne_zero).mp hd
      have nd := (squarefree_iff_nodup_normalizedFactors hD.ne_zero).mp hs
      have H : prodP (irredSuppK D) = D := by
        unfold prodP
        unfold irredSuppK Finset.prod
        rw [Multiset.toFinset_val,Multiset.map_id',Multiset.dedup_eq_self.mpr nd]
        exact (prod_normalizedFactors_eq hD.ne_zero).trans hD.normalize_eq_self
      refine mem_image.mpr ⟨irredSuppK D,mem_powerset.mpr ?_, H⟩
      intro p hp
      obtain ⟨pm,pi,pd⟩ := (mem_irredSuppK_iff hD.ne_zero).mp hp
      exact (mem_irredSuppK_iff hm.ne_zero).mpr ⟨pm,pi,pd.trans hDF⟩
    · intro hi
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hi
      obtain ⟨hmU,hs,_,hD⟩ := stats (mem_powerset.mp hU)
      exact mem_filter.mpr ⟨(mem_monicDivisorsK hm.ne_zero).mpr ⟨hmU,hD⟩,hs⟩
  have inj : Set.InjOn prodP T.powerset := by
    intro U hU V hV eq
    exact (stats (mem_powerset.mp hU)).2.2.1.symm.trans
      ((congrArg irredSuppK eq).trans (stats (mem_powerset.mp hV)).2.2.1)
  rw [setEq,sum_image inj]


private theorem ch2_monic_layer_sums (n : ℕ) (v : K[X] → ℝ) :
    (∑ d ∈ range (n+1), ∑ F ∈ monics K d, v F) =
      ∑ F ∈ monicDegLeFinsetK K n, v F := by
  have hmap (F : K[X]) (hf : F ∈ monicDegLeFinsetK K n) : F.natDegree ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (mem_monicDegLeFinsetK.mp hf).2)
  rw [←sum_fiberwise_of_maps_to hmap v]
  apply sum_congr rfl
  intro d hd
  congr 1
  ext F
  simp only [mem_filter,mem_monicDegLeFinsetK,mem_monic_layer]
  exact ⟨fun ⟨fm,fd⟩ => ⟨⟨fm,fd.symm ▸ Nat.lt_succ_iff.mp (mem_range.mp hd)⟩,fd⟩,
    fun ⟨a,b⟩ => ⟨a.1,b⟩⟩


variable [CharP K 2]

private theorem ch2_prefix_layer_card {S : Finset K[X]}
    (hm : ∀ P ∈ S, P.Monic) (hi : ∀ P ∈ S, Irreducible P) (d : ℕ) :
    (S.filter fun P => P.natDegree = d).card ≤ qK K ^ d := by
  let U := S.filter fun P => P.natDegree = d
  by_cases hd : 0 < d
  · have hs : U ⊆ monicIrredFinsetK K d := by
      intro P hp
      obtain ⟨hg,hdg⟩ := mem_filter.mp hp
      exact mem_monicIrredFinsetK_iff.mpr ⟨hm P hg,hi P hg,hdg⟩
    have hc : U.card ≤ Iq K d := card_le_card hs
    calc
      _ ≤ d * U.card := by simpa using Nat.mul_le_mul_right U.card hd
      _ ≤ d * Iq K d := Nat.mul_le_mul_left _ hc
      _ ≤ _ := Iq_upper_bound hd
  · have hU : U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro P hP
      obtain ⟨hP,hdeg⟩ := mem_filter.mp hP
      exact hd (hdeg ▸ (hi P hP).natDegree_pos)
    simp [show S.filter (fun P => P.natDegree = d) = U from rfl,hU]


private theorem ch2_prefix_exp_sum (d : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    (∑ P ∈ movingPrimePrefix K d, (t/(qK K:ℝ))^P.natDegree) ≤ 1/(1-t) := by
  let S := movingPrimePrefix K d
  let q : ℝ := qK K
  have hq : 0 < q := by dsimp [q]; exact_mod_cast (qK_pos (K:=K))
  have hs (P : K[X]) (hp : P ∈ S) := mem_movingPrimePrefix.mp hp
  have hmap : ∀ P ∈ S,P.natDegree ∈ range (d+1) := by
    intro P hp
    exact mem_range.mpr (Nat.lt_succ_of_le (hs P hp).2.2)
  apply le_trans _ (ch2_geom_le ht ht' (d+1))
  rw [←sum_fiberwise_of_maps_to hmap]
  apply sum_le_sum
  intro i _
  let U := S.filter fun P => P.natDegree=i
  have hu : (U.card:ℝ) ≤ q^i := by
    dsimp only [U,q]
    exact_mod_cast ch2_prefix_layer_card (fun P hp => (hs P hp).1)
      (fun P hp => (hs P hp).2.1) i
  calc
    _ = ∑ _P ∈ U,(t/q)^i := sum_congr rfl fun P hp => by rw [(mem_filter.mp hp).2]
    _ = (U.card:ℝ)*(t/q)^i := by rw [sum_const,nsmul_eq_mul]
    _ ≤ q^i*(t/q)^i := mul_le_mul_of_nonneg_right hu (pow_nonneg (div_nonneg ht hq.le) _)
    _ = t^i := by rw [←mul_pow,mul_div_cancel₀ _ hq.ne']


end

end SuperPolyChar2.Part63
namespace SuperPolyChar2.Part63

open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open Part36b1b Part46f Part46h1 EulerRelative
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 650000

/-- Coprime gate factor on precisely the primes meeting the shift. -/
def ch1HitFactor (h : K[X]) : ℝ :=
  ∏ P ∈ irredSuppK h, (1-(size P)⁻¹)

/-- The physical Möbius rows after resolving the h-gate. The unfactored
CRT+Möbius density is connected separately. -/
def ch1PairKernel (h D E : K[X]) : ℝ :=
  if IsCoprime D h ∧ IsCoprime E h ∧ IsCoprime D E
    then (muK D:ℝ)*(muK E:ℝ) else 0

def ch1Coeff (h : K[X]) (i j : ℕ) : ℝ :=
  (qK K:ℝ)⁻¹^i * ((qK K:ℝ)⁻¹^j *
    ∑ D ∈ monics K i, ∑ E ∈ monics K j, ch1PairKernel h D E)

def ch1Cum (h : K[X]) (a b : ℕ) : ℝ :=
  ch1HitFactor h * ∑ i ∈ range (a+1), ∑ j ∈ range (b+1), ch1Coeff h i j

private theorem ch1_divisor_average (v : K[X] → ℝ) (a : ℕ) :
    (∑ i ∈ range (a+1), (qK K:ℝ)⁻¹^i * ∑ D ∈ monics K i, v D) =
      (qK K:ℝ)⁻¹^a * ∑ F ∈ monics K a, ∑ D ∈ monicDivisorsK F, v D := by
  rw [←Part53AdditiveVaughanArithmetic.pair_layer (fun D _ => v D),mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro D _
  have hq : (qK K:ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=K)).ne'
  have hii : i ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hc {d : ℕ} : (monics K d).card = qK K ^ d := by
    rw [monics,card_image_of_injective _ Subtype.val_injective,card_univ,card_monicDegK]
  rw [sum_const,nsmul_eq_mul,hc,Nat.cast_pow,inv_pow,inv_pow,
    show (qK K:ℝ)^a = (qK K:ℝ)^i*(qK K:ℝ)^(a-i) by
      rw [←pow_add,Nat.add_sub_of_le hii],
    mul_inv_rev]
  calc
    _ = ((qK K:ℝ)^(a-i))⁻¹ * (qK K:ℝ)^(a-i)*(((qK K:ℝ)^i)⁻¹*v D) := by
      rw [inv_mul_cancel₀ (pow_ne_zero _ hq),one_mul]
    _ = _ := by ring

theorem ch1_cum_divisor_average (h : K[X]) (a b : ℕ) :
    ch1Cum h a b = ch1HitFactor h *
      ((qK K:ℝ)⁻¹^a * ((qK K:ℝ)⁻¹^b *
        ∑ F ∈ monics K a, ∑ G ∈ monics K b,
          ∑ D ∈ monicDivisorsK F, ∑ E ∈ monicDivisorsK G,ch1PairKernel h D E)) := by
  let Y (D : K[X]) := (qK K:ℝ)⁻¹^b *
    ∑ G ∈ monics K b, ∑ E ∈ monicDivisorsK G, ch1PairKernel h D E
  unfold ch1Cum
  have he : (∑ i ∈ range (a+1), ∑ j ∈ range (b+1), ch1Coeff h i j) =
      ∑ i ∈ range (a+1), (qK K:ℝ)⁻¹^i * ∑ D ∈ monics K i, Y D := by
    apply sum_congr rfl
    intro i _
    simp only [ch1Coeff,←mul_sum]
    congr 1
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro D _
    simpa only [Y,mul_sum] using ch1_divisor_average (fun E => ch1PairKernel h D E) b
  rw [he,ch1_divisor_average]
  congr 1
  simp only [Y,mul_sum]
  apply sum_congr rfl
  intro F _
  rw [sum_comm]

omit [Fintype K] in
private theorem ch1_coprime_prod_iff {U : Finset K[X]} {h : K[X]}
    (hi : ∀ P ∈ U,Irreducible P) :
    IsCoprime (∏ P ∈ U,P) h ↔ ∀ P ∈ U, ¬ P∣h := by
  constructor
  · intro hc P hp
    exact (hi P hp).coprime_iff_not_dvd.mp (hc.of_isCoprime_of_dvd_left (dvd_prod_of_mem id hp))
  · intro H
    exact IsCoprime.prod_left (fun P hp => (hi P hp).coprime_iff_not_dvd.mpr (H P hp))

omit [Fintype K] in
private theorem ch1_coprime_prod_pair {U V : Finset K[X]}
    (hm : ∀ P ∈ U,P.Monic) (hi : ∀ P ∈ U,Irreducible P)
    (hn : ∀ P ∈ V,P.Monic) (hj : ∀ P ∈ V,Irreducible P) :
    IsCoprime (∏ P ∈ U,P) (∏ P ∈ V,P) ↔ Disjoint U V := by
  rw [ch1_coprime_prod_iff hi]
  constructor
  · intro hc
    apply disjoint_left.mpr
    intro P pU pV
    exact hc P pU (dvd_prod_of_mem id pV)
  · intro hd P pU
    apply (hi P pU).coprime_iff_not_dvd.mp
    apply IsCoprime.prod_right
    intro Q qV
    apply (hi P pU).coprime_iff_not_dvd.mpr
    intro pq
    have eq := Polynomial.eq_of_monic_of_associated (hm P pU) (hn Q qV)
      ((hi P pU).associated_of_dvd (hj Q qV) pq)
    exact disjoint_left.mp hd pU (eq.symm ▸ qV)

omit [Fintype K] in
private theorem ch1_mu_prod {U : Finset K[X]} (hm : ∀ P ∈ U,P.Monic)
    (hi : ∀ P ∈ U,Irreducible P) :
    (muK (∏ P ∈ U,P) : ℝ) = (-1:ℝ)^U.card := by
  have hu : (∏ P ∈ U,P).Monic := monic_prod_of_monic U id hm
  have hs := squarefree_of_monic_prod_primes_K U hm (fun P hp => (hi P hp).prime)
  have hn := (squarefree_iff_nodup_normalizedFactors hu.ne_zero).mp hs
  have hc : (normalizedFactors (∏ P ∈ U,P)).card = U.card := by
    rw [←Multiset.toFinset_card_of_nodup hn]
    exact congrArg Finset.card (irredSuppK_prod_monic_primes U
      (fun P hp => ⟨hm P hp,(hi P hp).prime⟩))
  rw [muK,ite_eq_left hs,hc]
  norm_num

omit [Fintype K] in
private theorem ch1_collapse_inner (U V : Finset K[X]) :
    (∑ B ∈ V.powerset, if Disjoint U B then (-1:ℝ)^B.card else 0) =
      if V ⊆ U then 1 else 0 := by
  rw [←sum_filter]
  have H : V.powerset.filter (fun B => Disjoint U B) = (V\U).powerset := by
    ext B
    simp only [mem_filter,mem_powerset]
    exact ⟨fun ⟨hb,hd⟩ P hp => mem_sdiff.mpr ⟨hb hp,fun hpu => disjoint_left.mp hd hpu hp⟩,
      fun hb => ⟨fun P hp => (mem_sdiff.mp (hb hp)).1,
        disjoint_left.mpr (fun P hpu hpb => (mem_sdiff.mp (hb hpb)).2 hpu)⟩⟩
  rw [H]
  simp only [←sdiff_eq_empty_iff_subset]
  have hp (A : Finset K[X]) : (-1:ℝ)^A.card = ∏ _P ∈ A,(-1:ℝ) := (prod_const _).symm
  simp_rw [hp,←prod_one_add,show (1:ℝ)+(-1)=0 by norm_num]
  by_cases he : V\U=∅
  · simp [he]
  · rw [ite_eq_right he]
    obtain ⟨P,hP⟩ := nonempty_iff_ne_empty.mpr he
    exact prod_eq_zero hP rfl

omit [Fintype K] in
private theorem ch1_collapse_full (U V : Finset K[X]) :
    (∑ A ∈ U.powerset, ∑ B ∈ V.powerset, if Disjoint A B then
      (-1:ℝ)^A.card*(-1:ℝ)^B.card else 0) =
      if U=V then (-1:ℝ)^U.card else 0 := by
  let F (U V : Finset K[X]) :=
    ∑ A ∈ U.powerset, ∑ B ∈ V.powerset, if Disjoint A B then
      (-1:ℝ)^A.card*(-1:ℝ)^B.card else 0
  have hF (U V : Finset K[X]) : F U V =
      ∑ A ∈ U.powerset, (-1:ℝ)^A.card * (if V ⊆ A then 1 else 0) := by
    dsimp only [F]
    apply sum_congr rfl
    intro A _
    rw [←ch1_collapse_inner,mul_sum]
    exact sum_congr rfl fun B _ => by by_cases h : Disjoint A B <;> simp [h]
  have hz (U V : Finset K[X]) (hn : ¬V ⊆ U) : F U V = 0 := by
    rw [hF]
    apply sum_eq_zero
    intro A hA
    rw [ite_eq_right (fun hs => hn (hs.trans (mem_powerset.mp hA))),mul_zero]
  change F U V = _
  by_cases he : U=V
  · subst V
    rw [ite_eq_left rfl,hF,sum_eq_single_of_mem U (mem_powerset.mpr le_rfl)]
    · simp
    · intro A hA hne
      have hh : ¬U⊆A := fun h => hne (subset_antisymm (mem_powerset.mp hA) h)
      rw [ite_eq_right hh,mul_zero]
  · rw [ite_eq_right he]
    by_cases hVU : V⊆U
    · have hc : F U V = F V U := by
        unfold F
        rw [sum_comm]
        exact sum_congr rfl fun B _ => sum_congr rfl fun A _ => by
          by_cases h : Disjoint A B
          · simp [h,h.symm,mul_comm]
          · have h' : ¬Disjoint B A := fun d => h d.symm
            simp [h,h']
      rw [hc]
      exact hz V U (fun h => he (subset_antisymm h hVU))
    · exact hz U V hVU

def ch1MissSupport (h F : K[X]) : Finset K[X] :=
  (irredSuppK F).filter fun P => ¬ P ∣ h

theorem ch1_pair_divisors (h : K[X]) {F G : K[X]} (fm : F.Monic) (gm : G.Monic) :
    (∑ D ∈ monicDivisorsK F, ∑ E ∈ monicDivisorsK G, ch1PairKernel h D E) =
      if ch1MissSupport h F = ch1MissSupport h G then (-1:ℝ)^(ch1MissSupport h F).card else 0 := by
  let U := irredSuppK F
  let V := irredSuppK G
  let X := ch1MissSupport h F
  let Y := ch1MissSupport h G
  let f (A B : Finset K[X]) := if Disjoint A B then (-1:ℝ)^A.card*(-1:ℝ)^B.card else 0
  have hswap : (∑ D ∈ monicDivisorsK F, ∑ E ∈ monicDivisorsK G, ch1PairKernel h D E) =
      ∑ D ∈ (monicDivisorsK F).filter Squarefree, ∑ E ∈ (monicDivisorsK G).filter Squarefree,
        ch1PairKernel h D E := by
    rw [sum_filter]
    refine sum_congr rfl fun D _ => ?_
    by_cases hD : Squarefree D
    · rw [ite_eq_left hD,sum_filter]
      refine sum_congr rfl fun E _ => ?_
      by_cases hE : Squarefree E
      · rw [ite_eq_left hE]
      · simp [hE,ch1PairKernel,muK]
    · simp [hD,ch1PairKernel,muK]
  rw [hswap,ch2_sqfree_divisor_powerset fm]
  have hX (A : Finset K[X]) (ha : A ∈ U.powerset) :
      (∀ P ∈ A, ¬P∣h) ↔ A ∈ X.powerset := by
    change _ ↔ A ∈ (U.filter _).powerset
    simp only [mem_powerset,subset_iff,mem_filter]
    exact ⟨fun hs P hp => ⟨mem_powerset.mp ha hp,hs P hp⟩,fun hs P hp => (hs hp).2⟩
  have hY (B : Finset K[X]) (hb : B ∈ V.powerset) :
      (∀ P ∈ B, ¬P∣h) ↔ B ∈ Y.powerset := by
    change _ ↔ B ∈ (V.filter _).powerset
    simp only [mem_powerset,subset_iff,mem_filter]
    exact ⟨fun hs P hp => ⟨mem_powerset.mp hb hp,hs P hp⟩,fun hs P hp => (hs hp).2⟩
  have hXA : U.powerset.filter (· ∈ X.powerset) = X.powerset := by
    ext A
    exact mem_filter.trans ⟨And.right,fun hp =>
      ⟨mem_powerset.mpr ((mem_powerset.mp hp).trans (filter_subset ..)),hp⟩⟩
  have hYB : V.powerset.filter (· ∈ Y.powerset) = Y.powerset := by
    ext B
    exact mem_filter.trans ⟨And.right,fun hp =>
      ⟨mem_powerset.mpr ((mem_powerset.mp hp).trans (filter_subset ..)),hp⟩⟩
  rw [←ch1_collapse_full X Y,←hXA,←hYB,sum_filter]
  apply sum_congr rfl
  intro A ha
  rw [ch2_sqfree_divisor_powerset gm,sum_filter]
  have am (P) (hp : P ∈ A) := monic_of_mem_irredSuppK (mem_powerset.mp ha hp)
  have ai (P) (hp : P ∈ A) := irreducible_of_mem_irredSuppK (mem_powerset.mp ha hp)
  have hrow (B : Finset K[X]) (hb : B ∈ V.powerset) :
      ch1PairKernel h (∏ P ∈ A,P) (∏ P ∈ B,P) =
        if A ∈ X.powerset then (if B ∈ Y.powerset then f A B else 0) else 0 := by
    have bm (P) (hp : P ∈ B) := monic_of_mem_irredSuppK (mem_powerset.mp hb hp)
    have bi (P) (hp : P ∈ B) := irreducible_of_mem_irredSuppK (mem_powerset.mp hb hp)
    rw [ch1PairKernel,ch1_coprime_prod_iff ai,ch1_coprime_prod_iff bi,hX A ha,hY B hb,
      ch1_coprime_prod_pair am ai bm bi,ch1_mu_prod am ai,ch1_mu_prod bm bi]
    by_cases hA : A ∈ X.powerset <;> by_cases hB : B ∈ Y.powerset <;> simp [f,hA,hB]
  rw [sum_congr rfl hrow]
  by_cases hA : A ∈ X.powerset <;> simp [hA,f]

theorem ch1_cum_support (h : K[X]) (a b : ℕ) :
    ch1Cum h a b = ch1HitFactor h *
      ((qK K:ℝ)⁻¹^a * ((qK K:ℝ)⁻¹^b *
        ∑ F ∈ monics K a, ∑ G ∈ monics K b,
          if ch1MissSupport h F = ch1MissSupport h G then
            (-1:ℝ)^(ch1MissSupport h F).card else 0)) := by
  rw [ch1_cum_divisor_average]
  congr 3
  apply sum_congr rfl
  intro F hf
  apply sum_congr rfl
  intro G hg
  exact ch1_pair_divisors h (mem_monic_layer.mp hf).1 (mem_monic_layer.mp hg).1

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.ch1_cum_divisor_average
#print axioms SuperPolyChar2.Part63.ch1_pair_divisors
#print axioms SuperPolyChar2.Part63.ch1_cum_support


namespace SuperPolyChar2.Part63

open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open Part36b1b Part46f Part46h1 EulerRelative
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 700000

/-- This is the full CRT density, after summing the exact Möbius h-gate;
the prime-prime compatible residue condition is retained, with the
full lcm of the three moduli in the denominator. -/
def ch1RawKernel (h D E : K[X]) : ℝ :=
  if gcd D E ∣ h then (muK D:ℝ)*(muK E:ℝ) *
    ∑ S ∈ monicDivisorsK h, (muK S:ℝ) / (qK K:ℝ)^(lcm (lcm D E) S).natDegree
  else 0

omit [Fintype K] in
private theorem ch1_support_product {F : K[X]} (fm : F.Monic) (fs : Squarefree F) :
    (∏ P ∈ irredSuppK F,P) = F := by
  have nd := (squarefree_iff_nodup_normalizedFactors fm.ne_zero).mp fs
  unfold irredSuppK Finset.prod
  rw [Multiset.toFinset_val,Multiset.map_id',Multiset.dedup_eq_self.mpr nd]
  exact (prod_normalizedFactors_eq fm.ne_zero).trans fm.normalize_eq_self

omit [Fintype K] in
private theorem ch1_gcd_condition {D E h : K[X]} (dm : D.Monic) (em : E.Monic)
    (ds : Squarefree D) :
    gcd D E ∣ h ↔ ∀ P ∈ irredSuppK D∩irredSuppK E, P ∣ h := by
  let g := gcd D E
  have gn := ne_zero_of_dvd_ne_zero dm.ne_zero (gcd_dvd_left D E)
  have gm : g.Monic := (normalize_eq_self_iff_monic gn).mp (_root_.normalize_gcd D E)
  have gs : Squarefree g := ds.squarefree_of_dvd (gcd_dvd_left ..)
  have G : irredSuppK g = irredSuppK D∩irredSuppK E := by
    ext P
    rw [mem_inter,mem_irredSuppK_iff gn,mem_irredSuppK_iff dm.ne_zero,
      mem_irredSuppK_iff em.ne_zero]
    exact ⟨fun ⟨pm,pi,pd⟩ => ⟨⟨pm,pi,pd.trans (gcd_dvd_left ..)⟩,
      ⟨pm,pi,pd.trans (gcd_dvd_right ..)⟩⟩,
      fun ⟨⟨pm,pi,pd⟩,⟨_,_,pe⟩⟩ => ⟨pm,pi,dvd_gcd pd pe⟩⟩
  change g∣h ↔ _
  rw [←G]
  conv_lhs => rw [←ch1_support_product gm gs]
  exact prod_monic_primes_dvd_iff_K (fun _ hp => monic_of_mem_irredSuppK hp)
    (fun _ hp => prime_of_mem_irredSuppK hp) h

omit [Fintype K] in
private theorem ch1_lcm_support {D E : K[X]}
    (dm : D.Monic) (em : E.Monic) (ds : Squarefree D) (es : Squarefree E) :
    lcm D E = ∏ P ∈ irredSuppK D ∪ irredSuppK E,P := by
  let U := irredSuppK D
  let V := irredSuppK E
  let W := U∪V
  let P := ∏ p ∈ W,p
  have wm (p) (hp : p ∈ W) : p.Monic := by
    rcases mem_union.mp hp with hl | hr
    · exact monic_of_mem_irredSuppK hl
    · exact monic_of_mem_irredSuppK hr
  have wp (p) (hp : p ∈ W) : Prime p := by
    rcases mem_union.mp hp with hl | hr
    · exact prime_of_mem_irredSuppK hl
    · exact prime_of_mem_irredSuppK hr
  have dP : D∣P := by
    rw [←ch1_support_product dm ds, prod_monic_primes_dvd_iff_K
      (fun _ hp => monic_of_mem_irredSuppK hp) (fun _ hp => prime_of_mem_irredSuppK hp)]
    exact fun p hp => dvd_prod_of_mem id (mem_union_left _ hp)
  have eP : E∣P := by
    rw [←ch1_support_product em es, prod_monic_primes_dvd_iff_K
      (fun _ hp => monic_of_mem_irredSuppK hp) (fun _ hp => prime_of_mem_irredSuppK hp)]
    exact fun p hp => dvd_prod_of_mem id (mem_union_right _ hp)
  have HP : P∣lcm D E := (prod_monic_primes_dvd_iff_K wm wp _).mpr (fun p hp => by
    rcases mem_union.mp hp with hl | hr
    · exact ((mem_irredSuppK_iff dm.ne_zero).mp hl).2.2.trans (dvd_lcm_left ..)
    · exact ((mem_irredSuppK_iff em.ne_zero).mp hr).2.2.trans (dvd_lcm_right ..))
  have Pm := monic_prod_of_monic W id wm
  have haveN := ne_zero_of_dvd_ne_zero Pm.ne_zero (lcm_dvd dP eP)
  exact Polynomial.eq_of_monic_of_associated
    ((normalize_eq_self_iff_monic haveN).mp (_root_.normalize_lcm D E))
    Pm (associated_of_dvd_dvd (lcm_dvd dP eP) HP)

omit [Fintype K] in
private theorem ch1_lcm_deg_three {D E S : K[X]}
    (dm : D.Monic) (em : E.Monic) (sm : S.Monic)
    (ds : Squarefree D) (es : Squarefree E) (ss : Squarefree S) :
    (lcm (lcm D E) S).natDegree =
      ∑ P ∈ (irredSuppK D∪irredSuppK E)∪irredSuppK S,P.natDegree := by
  let U := irredSuppK D∪irredSuppK E
  let W := U∪irredSuppK S
  have isu (P : K[X]) (hp : P ∈ U) : P.Monic ∧ Prime P := by
    rcases mem_union.mp hp with hl | hr
    · exact ⟨monic_of_mem_irredSuppK hl,prime_of_mem_irredSuppK hl⟩
    · exact ⟨monic_of_mem_irredSuppK hr,prime_of_mem_irredSuppK hr⟩
  have hW (P : K[X]) (hp : P ∈ W) : P.Monic := by
    rcases mem_union.mp hp with hl | hr
    · exact (isu P hl).1
    · exact monic_of_mem_irredSuppK hr
  have um : (∏ P∈U,P).Monic := monic_prod_of_monic U id (fun P hp => (isu P hp).1)
  have us : Squarefree (∏ P∈U,P) :=
    squarefree_of_monic_prod_primes_K U (fun P hp => (isu P hp).1) (fun P hp => (isu P hp).2)
  rw [ch1_lcm_support dm em ds es]
  change (lcm (∏ P∈U,P) S).natDegree = ∑ P ∈ W,P.natDegree
  rw [ch1_lcm_support um sm us ss,irredSuppK_prod_monic_primes U isu,
    natDegree_prod_of_monic W (fun P => P) hW]

private theorem ch1_mobius_gate_collapse (h : K[X]) (hh : h ≠ 0) {D E : K[X]}
    (dm : D.Monic) (em : E.Monic) (ds : Squarefree D) (es : Squarefree E) :
    (∑ S ∈ monicDivisorsK h, (muK S:ℝ)/(qK K:ℝ)^(lcm (lcm D E) S).natDegree) =
      if Disjoint (irredSuppK h) (irredSuppK D∪irredSuppK E) then
        ((qK K:ℝ)^(lcm D E).natDegree)⁻¹*ch1HitFactor h else 0 := by
  let H := irredSuppK h
  let W := irredSuppK D∪irredSuppK E
  let q : ℝ := qK K
  let v (P : K[X]) := if P∈W then (1:ℝ) else (q^P.natDegree)⁻¹

  have w (P : K[X]) (hp : P∈W) : P.Monic := by
    rcases mem_union.mp hp with hl | hr
    · exact monic_of_mem_irredSuppK hl
    · exact monic_of_mem_irredSuppK hr
  -- The subset formula is unchanged for a nonmonic shift: normalize h
  -- before enumerating its monic squarefree divisors.
  have hnn : normalize h ≠ 0 := by simpa using hh
  have hm : (normalize h).Monic := (normalize_eq_self_iff_monic hnn).mp (normalize_idem h)
  have hNH : irredSuppK (normalize h) = H := by
    ext P
    rw [mem_irredSuppK_iff hnn,mem_irredSuppK_iff hh,dvd_normalize_iff]
  have hdiv : monicDivisorsK h = monicDivisorsK (normalize h) := by
    ext S
    rw [mem_monicDivisorsK hh,mem_monicDivisorsK hnn,dvd_normalize_iff]
  have hr : (∑ S ∈ monicDivisorsK h, (muK S:ℝ)/q^(lcm (lcm D E) S).natDegree) =
      (q^(lcm D E).natDegree)⁻¹*∏ P ∈ H,(1 + -v P) := by
    calc
      _ = ∑ S ∈ (monicDivisorsK (normalize h)).filter Squarefree,
          (muK S:ℝ)/q^(lcm (lcm D E) S).natDegree := by
        rw [hdiv,sum_filter]
        refine sum_congr rfl fun S _ => ?_
        by_cases hs : Squarefree S <;> simp [hs,muK]
      _ = ∑ U ∈ H.powerset, (muK (∏ P ∈ U,P):ℝ)/q^(lcm (lcm D E) (∏ P ∈ U,P)).natDegree := by
        rw [ch2_sqfree_divisor_powerset hm,hNH]
      _ = _ := by
        rw [prod_one_add,mul_sum]
        apply sum_congr rfl
        intro U hU
        have um (P) (hp : P∈U) := monic_of_mem_irredSuppK (mem_powerset.mp hU hp)
        have up (P) (hp : P∈U) := prime_of_mem_irredSuppK (mem_powerset.mp hU hp)
        have um' : (∏ P ∈ U,P).Monic := monic_prod_of_monic U id um
        rw [ch1_mu_prod um (fun P hp => (up P hp).irreducible), ch1_lcm_deg_three dm em
          um' ds es (squarefree_of_monic_prod_primes_K U um up),
          irredSuppK_prod_monic_primes U (fun P hp => ⟨um P hp,up P hp⟩),
          ch1_lcm_support dm em ds es,natDegree_prod_of_monic W (fun P => P) w]
        have hsum : (∑ P ∈ W∪U,P.natDegree) = (∑ P ∈ W,P.natDegree) +
            ∑ P ∈ U,if P∈W then 0 else P.natDegree := by
          have ef : (∑ P ∈ U, if P∈W then (0:ℕ) else P.natDegree) =
              ∑ P ∈ U.filter (fun P => P∉W),P.natDegree := by
            rw [sum_filter]
            exact sum_congr rfl fun P _ => by by_cases hp : P∈W <;> simp [hp]
          rw [ef]
          have hsets : W∪U = W∪(U.filter fun P => P∉W) := by
            ext P
            by_cases hp : P ∈ W <;> simp [hp]
          rw [hsets]
          exact sum_union (disjoint_left.mpr fun P hp hq => (mem_filter.mp hq).2 hp)
        have hprod : (∏ P ∈ U,v P) =
            (q^(∑ P ∈ U, if P∈W then 0 else P.natDegree))⁻¹ := by
          rw [←prod_pow_eq_pow_sum,←prod_inv_distrib]
          exact prod_congr rfl fun P _ => by by_cases hp : P∈W <;> simp [v,hp]
        rw [hsum,pow_add,div_eq_mul_inv,mul_inv_rev,prod_neg,hprod]
        ring
  rw [hr]
  by_cases hd : Disjoint H W
  · rw [ite_eq_left hd]
    apply congrArg (fun a => (q^(lcm D E).natDegree)⁻¹*a)
    exact prod_congr rfl fun P hp => by simp only [v,ite_eq_right (disjoint_left.mp hd hp),size,q,sub_eq_add_neg]
  · rw [ite_eq_right hd]
    obtain ⟨P,ph,pw⟩ := not_disjoint_iff.mp hd
    rw [prod_eq_zero ph (by simp [v,pw]),mul_zero]

theorem ch1_rawKernel_factor (h : K[X]) (hh : h ≠ 0) {D E : K[X]}
    (dm : D.Monic) (em : E.Monic) :
    ch1RawKernel h D E = ch1HitFactor h *
      ((qK K:ℝ)⁻¹^D.natDegree * ((qK K:ℝ)⁻¹^E.natDegree * ch1PairKernel h D E)) := by
  by_cases ds : Squarefree D <;> by_cases es : Squarefree E
  · rw [ch1RawKernel,ch1_mobius_gate_collapse h hh dm em ds es,ch1_gcd_condition dm em ds]
    let U := irredSuppK D
    let V := irredSuppK E
    let H := irredSuppK h
    have hcop {F : K[X]} (fm : F.Monic) (fs : Squarefree F) :
        IsCoprime F h ↔ Disjoint H (irredSuppK F) := by
      conv_lhs => rw [←ch1_support_product fm fs,ch1_coprime_prod_iff (fun _ hp => irreducible_of_mem_irredSuppK hp)]
      rw [disjoint_comm,disjoint_left]
      exact ⟨fun e P pF pH => e P pF ((mem_irredSuppK_iff hh).mp pH).2.2,
        fun e P pF ph => e pF ((mem_irredSuppK_iff hh).mpr
          ⟨monic_of_mem_irredSuppK pF,irreducible_of_mem_irredSuppK pF,ph⟩)⟩
    have he : IsCoprime D E ↔ Disjoint U V := by
      conv_lhs => rw [←ch1_support_product dm ds,←ch1_support_product em es]
      exact ch1_coprime_prod_pair (fun _ hp => monic_of_mem_irredSuppK hp)
        (fun _ hp => irreducible_of_mem_irredSuppK hp)
        (fun _ hp => monic_of_mem_irredSuppK hp) (fun _ hp => irreducible_of_mem_irredSuppK hp)
    let W := U∪V
    rw [ch1PairKernel,hcop dm ds,hcop em es,he]
    by_cases hw : Disjoint H W
    · have hU : Disjoint H U := Disjoint.mono_right subset_union_left hw
      have hV : Disjoint H V := Disjoint.mono_right subset_union_right hw
      have hg : (∀ P ∈ U∩V,P∣h) ↔ Disjoint U V := by
        constructor
        · intro hp
          apply disjoint_left.mpr
          intro P pU pV
          have hhP := hp P (mem_inter.mpr ⟨pU,pV⟩)
          exact disjoint_left.mp hU ((mem_irredSuppK_iff hh).mpr
            ⟨monic_of_mem_irredSuppK pU,irreducible_of_mem_irredSuppK pU,hhP⟩) pU
        · intro hp P hP
          exact False.elim (disjoint_left.mp hp (mem_inter.mp hP).1 (mem_inter.mp hP).2)
      rw [ite_eq_left hw]
      by_cases hd : Disjoint U V
      · rw [ite_eq_left (hg.mpr hd)]
        rw [ite_eq_left (show Disjoint H (irredSuppK D) ∧ Disjoint H (irredSuppK E) ∧ Disjoint U V from ⟨hU,hV,hd⟩)]
        have hL : (lcm D E).natDegree = D.natDegree+E.natDegree := by
          rw [ch1_lcm_support dm em ds es,natDegree_prod_of_monic W (fun P => P)
            (fun P hp => by rcases mem_union.mp hp with hl|hr <;> exact monic_of_mem_irredSuppK ‹_›),
            sum_union hd]
          conv_rhs => rw [←ch1_support_product dm ds,←ch1_support_product em es]
          rw [natDegree_prod_of_monic U (fun P => P) (fun _ hp => monic_of_mem_irredSuppK hp),
            natDegree_prod_of_monic V (fun P => P) (fun _ hp => monic_of_mem_irredSuppK hp)]
        rw [hL,pow_add,mul_inv_rev,inv_pow,inv_pow]
        ring
      · rw [ite_eq_right (fun h => hd (hg.mp h))]
        simp [hd]
    · rw [ite_eq_right hw]
      have hneg : ¬(Disjoint H U ∧ Disjoint H V ∧ Disjoint U V) := by
        rintro ⟨hU,hV,hUV⟩
        exact hw (disjoint_union_right.mpr ⟨hU,hV⟩)
      rw [ite_eq_right (show ¬(Disjoint H (irredSuppK D) ∧ Disjoint H (irredSuppK E) ∧ Disjoint U V) from hneg)]
      split <;> simp
  · simp [ch1RawKernel,ch1PairKernel,muK,es]
  · simp [ch1RawKernel,ch1PairKernel,muK,ds]
  · simp [ch1RawKernel,ch1PairKernel,muK,ds]

theorem ch1_coeff_actual (h : K[X]) (hh : h ≠ 0) (i j : ℕ) :
    (∑ D ∈ monics K i,∑ E ∈ monics K j,ch1RawKernel h D E) =
      ch1HitFactor h * ch1Coeff h i j := by
  simp only [ch1Coeff,mul_sum,←mul_assoc]
  apply sum_congr rfl
  intro D hd
  apply sum_congr rfl
  intro E he
  obtain ⟨dm,dd⟩ := mem_monic_layer.mp hd
  obtain ⟨em,ed⟩ := mem_monic_layer.mp he
  rw [ch1_rawKernel_factor h hh dm em,dd,ed]
  ring

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.ch1_rawKernel_factor
#print axioms SuperPolyChar2.Part63.ch1_coeff_actual


namespace SuperPolyChar2.Part63

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part36b1b Part46f Part46h1 EulerRelative
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 750000

omit [Fintype K] in
def ch1JointPoly (h F G : K[X]) (t : ℝ) : ℝ :=
  t^(F.natDegree+G.natDegree) *
    if ch1MissSupport h F = ch1MissSupport h G then (-1:ℝ)^(ch1MissSupport h F).card else 0

omit [Fintype K] in
def ch1JointLocal (h P : K[X]) (t : ℝ) (a b : ℕ) : ℝ :=
  (t^P.natDegree)^(a+b) *
    if P∣h then 1 else if a=0 then (if b=0 then 1 else 0) else (if b=0 then 0 else -1)

omit [Fintype K] in
private theorem ch1_powForm_miss_mem (h : K[X]) {S : Finset K[X]}
    (hm : ∀ P∈S,P.Monic) (hi : ∀ P∈S,Irreducible P) (e : S→ℕ) (P : S) :
    P.val ∈ ch1MissSupport h (ch2PowForm S e) ↔ e P ≠ 0 ∧ ¬ P.val∣h := by
  rw [ch1MissSupport,mem_filter,ch2_powForm_support hm hi]
  constructor
  · rintro ⟨he,hmiss⟩
    obtain ⟨Q,hQ,hEq⟩ := mem_image.mp he
    have hPQ : Q = P := Subtype.ext hEq
    subst Q
    exact ⟨(mem_filter.mp hQ).2,hmiss⟩
  · rintro ⟨he,hmiss⟩
    exact ⟨mem_image.mpr ⟨P,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩,hmiss⟩

omit [Fintype K] in
private theorem ch1_powForm_miss_eq (h : K[X]) {S : Finset K[X]}
    (hm : ∀ P∈S,P.Monic) (hi : ∀ P∈S,Irreducible P) (a b : S→ℕ) :
    ch1MissSupport h (ch2PowForm S a) = ch1MissSupport h (ch2PowForm S b) ↔
      ∀ P : S, ¬P.val∣h → (a P = 0 ↔ b P = 0) := by
  constructor
  · intro he P hp
    have hhe : a P ≠ 0 ↔ b P ≠ 0 := by
      have hP := Iff.of_eq (congrArg (fun W : Finset K[X] => P.val∈W) he)
      simpa only [ch1_powForm_miss_mem h hm hi,hp,not_false_eq_true,and_true] using hP
    exact not_iff_not.mp hhe
  · intro he
    ext P
    constructor
    · intro hp
      have hw := (mem_filter.mp hp).1
      rw [ch2_powForm_support hm hi] at hw
      obtain ⟨Q,hq,hEq⟩ := mem_image.mp hw
      subst P
      obtain ⟨hpa,hmiss⟩ := (ch1_powForm_miss_mem h hm hi _ Q).mp hp
      exact (ch1_powForm_miss_mem h hm hi _ Q).mpr ⟨(not_congr (he Q hmiss)).mp hpa,hmiss⟩
    · intro hp
      have hw := (mem_filter.mp hp).1
      rw [ch2_powForm_support hm hi] at hw
      obtain ⟨Q,hq,hEq⟩ := mem_image.mp hw
      subst P
      obtain ⟨hpb,hmiss⟩ := (ch1_powForm_miss_mem h hm hi _ Q).mp hp
      exact (ch1_powForm_miss_mem h hm hi _ Q).mpr ⟨(not_congr (he Q hmiss)).mpr hpb,hmiss⟩

omit [Fintype K] in
private theorem ch1_powForm_weight (h : K[X]) {S : Finset K[X]}
    (hm : ∀ P∈S,P.Monic) (hi : ∀ P∈S,Irreducible P) (a b : S→ℕ) (t : ℝ) :
    ch1JointPoly h (ch2PowForm S a) (ch2PowForm S b) t =
      ∏ P : S, ch1JointLocal h P.val t (a P) (b P) := by
  let c1 (P : S) : ℝ := (t^P.val.natDegree)^(a P+b P)
  let c2 (P : S) : ℝ :=
    if P.val∣h then 1 else if a P=0 then (if b P=0 then 1 else 0) else (if b P=0 then 0 else -1)
  have hdeg (e : S→ℕ) : (ch2PowForm S e).natDegree =
      ∑ P : S, P.val.natDegree * e P := by
    rw [ch2PowForm,natDegree_prod_of_monic (univ : Finset S) (fun P => P.val^e P)
      (fun P _ => (hm P.val P.property).pow _)]
    exact sum_congr rfl fun _ _ => by rw [natDegree_pow,Nat.mul_comm]
  have hc1 : t^((ch2PowForm S a).natDegree+(ch2PowForm S b).natDegree) =
      ∏ P : S,c1 P := by
    rw [hdeg,hdeg,←sum_add_distrib,←prod_pow_eq_pow_sum]
    exact prod_congr rfl fun P _ => by dsimp only [c1]; rw [←pow_mul,Nat.mul_add]
  rw [ch1JointPoly,hc1]
  change (∏ P : S,c1 P) * _ = ∏ P : S,c1 P*c2 P
  rw [prod_mul_distrib]
  apply congrArg ((∏ P : S,c1 P)*·)
  let A : Finset S := univ.filter fun P => a P≠0 ∧ ¬P.val∣h
  have hA : ch1MissSupport h (ch2PowForm S a) = A.image Subtype.val := by
    ext P
    constructor
    · intro hp
      have hv := (mem_filter.mp hp).1
      rw [ch2_powForm_support hm hi] at hv
      obtain ⟨Q,_,rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨Q,mem_filter.mpr ⟨mem_univ _,(ch1_powForm_miss_mem h hm hi _ Q).mp hp⟩,rfl⟩
    · rintro hp
      obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hp
      exact (ch1_powForm_miss_mem h hm hi _ Q).mpr (mem_filter.mp hQ).2
  by_cases H : ∀ P : S, ¬P.val∣h → (a P=0 ↔ b P=0)
  · rw [ite_eq_left ((ch1_powForm_miss_eq h hm hi a b).mpr H),hA,
      card_image_of_injective _ Subtype.val_injective,←prod_const]
    have hC (P : S) : c2 P = if P∈A then (-1:ℝ) else 1 := by
      by_cases ht : P.val ∣ h
      · simp [c2,A,ht]
      · have h := H P ht
        by_cases ha : a P=0
        · simp [c2,A,ht,ha,h.mp ha]
        · have hb : b P≠0 := fun hb => ha (h.mpr hb)
          simp [c2,A,ht,ha,hb]
    simp_rw [hC,←prod_filter]
    rw [show univ.filter (fun x : S => x∈A) = A by ext x; simp]
  · rw [ite_eq_right (fun he => H ((ch1_powForm_miss_eq h hm hi a b).mp he))]
    simp only [not_forall] at H
    obtain ⟨P,ht,hneq⟩ := H
    apply (prod_eq_zero (mem_univ P) ?_).symm
    by_cases ha : a P=0
    · have hb : b P≠0 := fun hb => hneq (iff_of_true ha hb)
      simp [c2,ht,ha,hb]
    · have hb : b P=0 := by
        by_contra hb
        exact hneq (iff_of_false ha hb)
      simp [c2,ht,ha,hb]

omit [Fintype K] in
/-- Positive and signed versions of exact joint finite-exponent reindexing. -/
theorem ch1_box_prod (h : K[X]) {S : Finset K[X]}
    (hm : ∀ P∈S,P.Monic) (hi : ∀ P∈S,Irreducible P)
    (a b : ℕ) (t : ℝ) (absMode : Bool) :
    (∑ F ∈ ch2ExponentBox S a, ∑ G ∈ ch2ExponentBox S b,
      if absMode then |ch1JointPoly h F G t| else ch1JointPoly h F G t) =
      ∏ P ∈ S, ∑ i ∈ range (a+1), ∑ j ∈ range (b+1),
        if absMode then |ch1JointLocal h P t i j| else ch1JointLocal h P t i j := by
  let M (P : K[X]) (i j : ℕ) :=
    if absMode then |ch1JointLocal h P t i j| else ch1JointLocal h P t i j
  let I := Fintype.piFinset (fun _P : S => range (a+1))
  let J := Fintype.piFinset (fun _P : S => range (b+1))
  simp only [ch2ExponentBox]
  rw [sum_image (ch2_powForm_injective hm hi).injOn]
  have he (e : S→ℕ) :
      (∑ G ∈ ch2ExponentBox S b,
         if absMode then |ch1JointPoly h (ch2PowForm S e) G t| else
           ch1JointPoly h (ch2PowForm S e) G t) =
        ∏ P : S, ∑ j ∈ range (b+1), M P.val (e P) j := by
    rw [ch2ExponentBox,sum_image (ch2_powForm_injective hm hi).injOn]
    calc
      _ = ∑ f ∈ J, ∏ P : S, M P.val (e P) (f P) := by
        apply sum_congr rfl
        intro f _
        rw [ch1_powForm_weight h hm hi,abs_prod]
        cases absMode <;> rfl
      _ = _ := sum_prod_piFinset _ _
  change (∑ e ∈ I, ∑ G ∈ ch2ExponentBox S b,
    if absMode then |ch1JointPoly h (ch2PowForm S e) G t| else
      ch1JointPoly h (ch2PowForm S e) G t) = _
  simp_rw [he]
  calc
    _ = ∏ P : S, ∑ i ∈ range (a+1), ∑ j ∈ range (b+1), M P.val i j :=
      sum_prod_piFinset _ _
    _ = _ := prod_coe_sort S (fun P => ∑ i ∈ range (a+1), ∑ j ∈ range (b+1), M P i j)

theorem ch1_cum_jointPoly (h : K[X]) (a b : ℕ) :
    ch1Cum h a b = ch1HitFactor h *
      ∑ F ∈ monics K a, ∑ G ∈ monics K b, ch1JointPoly h F G (qK K:ℝ)⁻¹ := by
  rw [ch1_cum_support]
  congr 1
  simp only [mul_sum]
  apply sum_congr rfl
  intro F hf
  apply sum_congr rfl
  intro G hg
  rw [ch1JointPoly,(mem_monic_layer.mp hf).2,(mem_monic_layer.mp hg).2,pow_add,mul_assoc]

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.ch1_box_prod
#print axioms SuperPolyChar2.Part63.ch1_cum_jointPoly


namespace SuperPolyChar2.Part63

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part36b1b Part46f Part46h1 EulerRelative
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 750000

def ch1Geom (u : ℝ) (J : ℕ) : ℝ := ∑ j ∈ range J,u^(j+1)

omit [Fintype K] in
theorem ch1_local_sum (h P : K[X]) (t : ℝ) (ht : 0 ≤ t)
    (J L : ℕ) (absMode : Bool) :
    let u := t^P.natDegree
    (∑ a ∈ range (J+1), ∑ b ∈ range (L+1),
      if absMode then |ch1JointLocal h P t a b| else ch1JointLocal h P t a b) =
      if P∣h then (1+ch1Geom u J)*(1+ch1Geom u L) else
        1+(if absMode then 1 else -1)*(ch1Geom u J)*(ch1Geom u L) := by
  let u := t^P.natDegree
  have hu : 0 ≤ u := pow_nonneg ht _
  let w (a b : ℕ) := if absMode then |ch1JointLocal h P t a b| else ch1JointLocal h P t a b
  let c : ℝ := if absMode then 1 else -1
  change (∑ a ∈ range (J+1), ∑ b ∈ range (L+1), w a b) =
    if P∣h then (1+ch1Geom u J)*(1+ch1Geom u L) else 1+c*ch1Geom u J*ch1Geom u L
  by_cases hp : P∣h
  · have hw (a b : ℕ) : w a b = u^a*u^b := by
      dsimp only [w,ch1JointLocal]
      rw [ite_eq_left hp,mul_one,abs_of_nonneg (pow_nonneg hu _),pow_add]
      cases absMode <;> rfl
    rw [ite_eq_left hp]
    simp_rw [hw,←mul_sum,←sum_mul,sum_range_succ',pow_zero,ch1Geom,add_comm _ (1:ℝ)]
  · have h00 : w 0 0 = 1 := by
      dsimp only [w,ch1JointLocal]
      simp [hp]
    have h10 (a : ℕ) : w (a+1) 0 = 0 := by simp [w,ch1JointLocal,hp]
    have h01 (b : ℕ) : w 0 (b+1) = 0 := by simp [w,ch1JointLocal,hp]
    have h11 (a b : ℕ) : w (a+1) (b+1) = c*u^(a+1)*u^(b+1) := by
      dsimp only [w,c,ch1JointLocal]
      rw [ite_eq_right hp,ite_eq_right (by omega : a+1≠0),ite_eq_right (by omega : b+1≠0),
        abs_mul,abs_of_nonneg (pow_nonneg hu _),abs_neg,abs_one,pow_add]
      cases absMode <;> simp
    rw [ite_eq_right hp,sum_range_succ']
    have he (a : ℕ) : (∑ b ∈ range (L+1), w (a+1) b) =
        ∑ b ∈ range L, c*u^(a+1)*u^(b+1) := by
      rw [sum_range_succ',h10,add_zero]
      exact sum_congr rfl fun b _ => h11 a b
    have h0 : (∑ b ∈ range (L+1), w 0 b) = 1 := by
      rw [sum_range_succ',h00]
      simp_rw [h01,sum_const_zero,zero_add]
    simp_rw [h0,he,←mul_sum]
    unfold ch1Geom
    rw [←sum_mul,←mul_sum,add_comm]

private theorem ch1Geom_nonneg {u : ℝ} (hu : 0 ≤ u) (J : ℕ) : 0 ≤ ch1Geom u J :=
  sum_nonneg fun _ _ => pow_nonneg hu _

private theorem ch1Geom_ub {u : ℝ} (hu : 0 ≤ u) (hu₁ : u < 1) (J : ℕ) :
    ch1Geom u J ≤ u/(1-u) := by
  simp only [ch1Geom,pow_succ,←sum_mul]
  rw [div_eq_mul_inv,mul_comm u]
  exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using ch2_geom_le hu hu₁ J) hu

omit [Fintype K] in
private theorem ch1_local_abs_exp (h P : K[X]) (hi : Irreducible P)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (J L : ℕ) :
    (∑ a ∈ range (J+1), ∑ b ∈ range (L+1), |ch1JointLocal h P t a b|) ≤
      Real.exp (if P∣h then 2*t^P.natDegree/(1-t) else
        ((t^P.natDegree)/(1-t))^2) := by
  let u := t^P.natDegree
  let c := u/(1-t)
  have hu : 0 ≤ u := pow_nonneg ht _
  have hcut := sub_pos.mpr ht'
  have hc : 0 ≤ c := div_nonneg hu hcut.le
  have hut : u ≤ t := by
    simpa only [pow_one] using pow_le_pow_of_le_one ht ht'.le hi.natDegree_pos
  have hg (J : ℕ) : ch1Geom u J ≤ c := (ch1Geom_ub hu (hut.trans_lt ht') J).trans
    (div_le_div_of_nonneg_left hu hcut (by linarith))
  have he := ch1_local_sum h P t ht J L true
  simp only [ite_true,one_mul] at he
  rw [he]
  change (if P∣h then (1+ch1Geom u J)*(1+ch1Geom u L) else
    1+ch1Geom u J*ch1Geom u L) ≤ Real.exp (if P∣h then 2*u/(1-t) else c^2)
  by_cases hp : P∣h
  · rw [ite_eq_left hp,ite_eq_left hp, mul_div_assoc]
    calc
      _ ≤ (1+c)*(1+c) := mul_le_mul (add_le_add le_rfl (hg J))
        (add_le_add le_rfl (hg L)) (by linarith [ch1Geom_nonneg hu L]) (by linarith)
      _ ≤ Real.exp c * Real.exp c := mul_le_mul (by linarith [Real.add_one_le_exp c])
        (by linarith [Real.add_one_le_exp c]) (by linarith) (Real.exp_nonneg _)
      _ = _ := by rw [←Real.exp_add]; congr 1; ring
  · rw [ite_eq_right hp,ite_eq_right hp,pow_two]
    exact (add_le_add le_rfl (mul_le_mul (hg J) (hg L) (ch1Geom_nonneg hu L) hc)).trans
      (by linarith [Real.add_one_le_exp (c*c)])

variable [CharP K 2]

def ch1EulerConst (K : Type*) [Field K] [Fintype K] : ℝ :=
  2 * ch2EulerR K/(ch2EulerR K-1)*((qK K:ℝ)+1)/(1-ch2EulerT K) +
    1/((1-(qK K:ℝ)*(ch2EulerT K)^2)*(1-ch2EulerT K)^2)

theorem ch1_jointEuler_box_bound {h : K[X]} (hh : h ≠ 0) {n : ℕ}
    (hn : n ≠ 0) (hn_h : h.natDegree ≤ n) (d J L : ℕ) :
    (∑ F ∈ ch2ExponentBox (movingPrimePrefix K d) J,
      ∑ G ∈ ch2ExponentBox (movingPrimePrefix K d) L, |ch1JointPoly h F G (ch2EulerT K)|) ≤
      Real.exp (ch1EulerConst K*(n:ℝ)^((1:ℝ)/4)) := by
  let S := movingPrimePrefix K d
  let H := S.filter fun P => P∣h
  let R := ch2EulerR K
  let t := ch2EulerT K
  let q : ℝ := qK K
  let z := q*t^2
  have ht := (ch2_eulerT_bounds (K:=K)).1
  have ht' := (ch2_eulerT_bounds (K:=K)).2
  have ht₀ : 0 < 1-t := sub_pos.mpr ht'
  have hq₁ : 1 < q := by dsimp [q]; linarith [qK_cast_ge_two (K:=K)]
  have hq : 0 < q := zero_lt_one.trans hq₁
  have hz : 0 ≤ z := mul_nonneg hq.le (sq_nonneg _)
  have hz' : z < 1 := by
    have hr : R^2 = q^((1:ℝ)/2) := by
      dsimp only [R,ch2EulerR]
      rw [←Real.rpow_mul_natCast hq.le]
      congr 1
      norm_num
    dsimp only [z,t,ch2EulerT]
    change q*(R/q)^2 < 1
    rw [div_pow,hr,pow_two q]
    have h : q^((1:ℝ)/2) < q := by
      conv_rhs => rw [←Real.rpow_one q]
      exact Real.rpow_lt_rpow_of_exponent_lt hq₁ (by norm_num)
    rw [←mul_div_assoc]
    exact (div_lt_one (by positivity)).mpr (mul_lt_mul_of_pos_left h hq)
  let v (P : K[X]) := if P∣h then 2*t^P.natDegree/(1-t) else (t^P.natDegree/(1-t))^2
  have hm : ∀ P∈S,P.Monic := fun P hp => (mem_movingPrimePrefix.mp hp).1
  have hi : ∀ P∈S,Irreducible P := fun P hp => (mem_movingPrimePrefix.mp hp).2.1
  have hprod := ch1_box_prod h hm hi J L t true
  simp only [ite_true] at hprod
  rw [hprod]
  calc
    _ ≤ ∏ P ∈ S, Real.exp (v P) :=
      prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
        (fun P hp => ch1_local_abs_exp h P (hi P hp) ht.le ht' J L)
    _ = Real.exp (∑ P ∈ S,v P) := (Real.exp_sum ..).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hsmall : (∑ P ∈ H,t^P.natDegree) ≤ (R/(R-1))*(q+1)*(n:ℝ)^((1:ℝ)/4) := by
        have hsub : H ⊆ irredSuppK h := by
          intro P hp
          obtain ⟨hP,hPh⟩ := mem_filter.mp hp
          exact (mem_irredSuppK_iff hh).mpr ⟨hm P hP,hi P hP,hPh⟩
        exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg ht.le _)).trans
          (ch2_euler_hit_cut hh hn hn_h)
      have hzsum : (∑ P ∈ S,(t^P.natDegree)^2) ≤ 1/(1-z) := by
        have eq : (t^2) = z/q := by dsimp [z]; rw [mul_comm q,mul_div_cancel_right₀ _ hq.ne']
        simp_rw [←pow_mul,Nat.mul_comm _ 2,pow_mul,eq]
        exact ch2_prefix_exp_sum (K:=K) d hz hz'
      have hv (P : K[X]) : v P ≤ (if P∣h then 2*t^P.natDegree/(1-t) else 0)+
          (t^P.natDegree)^2/(1-t)^2 := by
        dsimp only [v]
        by_cases hp : P∣h
        · simp only [ite_eq_left hp]
          exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _))
        · simp only [ite_eq_right hp,div_pow,zero_add,le_refl]
      have he : (∑ P ∈ S, ((if P∣h then 2*t^P.natDegree/(1-t) else 0)+
          (t^P.natDegree)^2/(1-t)^2)) =
          2*(∑ P ∈ H,t^P.natDegree)/(1-t)+(∑ P ∈ S,(t^P.natDegree)^2)/(1-t)^2 := by
        rw [sum_add_distrib,←sum_filter,mul_sum,sum_div,sum_div]
      have hnR : 1 ≤ (n:ℝ)^((1:ℝ)/4) := Real.one_le_rpow (by exact_mod_cast Nat.pos_of_ne_zero hn) (by norm_num)
      calc
        _ ≤ _ := sum_le_sum fun P _ => hv P
        _ = _ := he
        _ ≤ 2*((R/(R-1))*(q+1)*(n:ℝ)^((1:ℝ)/4))/(1-t)+(1/(1-z))/(1-t)^2 :=
          add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by norm_num)) ht₀.le)
          (div_le_div_of_nonneg_right hzsum (sq_nonneg _))
        _ ≤ _ := by
          change _ ≤ (2*R/(R-1)*(q+1)/(1-t)+1/((1-z)*(1-t)^2))*(n:ℝ)^((1:ℝ)/4)
          rw [add_mul]
          apply add_le_add
          · apply le_of_eq; ring
          · rw [div_div]
            exact le_mul_of_one_le_right (div_nonneg (by norm_num)
              (mul_nonneg (sub_pos.mpr hz').le (sq_nonneg _))) hnR

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.ch1_local_sum
#print axioms SuperPolyChar2.Part63.ch1_jointEuler_box_bound


namespace SuperPolyChar2.Part63

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part36b1b Part46f Part46h1 EulerRelative
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 750000

omit [CharP K 2] in
theorem ch1_coeff_sbp (h : K[X]) (i j : ℕ) :
    EulerSummation.coeff₂ (ch1Cum h) i j = ch1HitFactor h * ch1Coeff h i j := by
  have H (a b : ℕ) :
      EulerSummation.coeff (ch1Cum h a) b =
        ch1HitFactor h * ∑ i ∈ range (a+1), ch1Coeff h i b := by
    cases b with
    | zero => simp [EulerSummation.coeff,ch1Cum]
    | succ b =>
      simp only [EulerSummation.coeff,ch1Cum,←mul_sub,←sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun i _ => by rw [sum_range_succ,add_sub_cancel_left]
  unfold EulerSummation.coeff₂
  simp_rw [H]
  cases i with
  | zero => simp [EulerSummation.coeff]
  | succ i => rw [EulerSummation.coeff,←mul_sub,sum_range_succ,add_sub_cancel_left]

omit [CharP K 2] in
theorem ch1_raw_sbp {h : K[X]} (hh : h ≠ 0) (w v : ℕ→ℝ) {N M : ℕ}
    (hw : w N=0) (hv : v M=0) :
    (∑ i ∈ range N, ∑ j ∈ range M, w i * v j *
      (∑ D ∈ monics K i,∑ E ∈ monics K j,ch1RawKernel h D E)) =
      ∑ i ∈ range N, ∑ j ∈ range M, EulerSummation.diff w i * EulerSummation.diff v j * ch1Cum h i j := by
  simpa only [ch1_coeff_actual h hh,ch1_coeff_sbp] using
    EulerSummation.sum_identity₂ (ch1Cum h) w v hw hv

private theorem ch1_hitFactor_unit (h : K[X]) : 0 ≤ ch1HitFactor h ∧ ch1HitFactor h ≤ 1 := by
  have hP (P : K[X]) (hp : P∈irredSuppK h) : 0 ≤ 1-(size P)⁻¹ ∧ 1-(size P)⁻¹ ≤ 1 := by
    have hq := qK_cast_ge_two (K:=K)
    have hq1 : 1 ≤ (qK K:ℝ) := by linarith
    have hd := (irreducible_of_mem_irredSuppK hp).natDegree_pos
    have hQ : 1 ≤ size P := by exact one_le_pow₀ hq1
    have hv : 0 ≤ (size P)⁻¹ := inv_nonneg.mpr (zero_lt_one.trans_le hQ).le
    have hv' : (size P)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ
    exact ⟨by linarith,by linarith⟩
  exact ⟨prod_nonneg (fun P hp => (hP P hp).1),
    prod_le_one₀ (fun P hp => (hP P hp).1) (fun P hp => (hP P hp).2)⟩

private theorem ch1_joint_tilt (h F G : K[X]) :
    |ch1JointPoly h F G (qK K:ℝ)⁻¹| * (ch2EulerR K)^(F.natDegree+G.natDegree) =
      |ch1JointPoly h F G (ch2EulerT K)| := by
  have hR := zero_lt_one.trans (ch2_eulerR_pos (K:=K))
  rw [←abs_of_pos (pow_pos hR _),←abs_mul,ch1JointPoly,ch1JointPoly]
  congr 1
  rw [ch2EulerT,div_eq_mul_inv,mul_pow]
  ring

theorem ch1_euler_weighted_bound {h : K[X]} (hh : h ≠ 0) {n : ℕ}
    (hn : n ≠ 0) (hn_h : h.natDegree ≤ n) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
      |ch1Cum h i j| * (ch2EulerR K)^(i+j)) ≤
      Real.exp (ch1EulerConst K*(n:ℝ)^((1:ℝ)/4)) := by
  let R := ch2EulerR K
  let t := ch2EulerT K
  let q : ℝ := qK K
  let W (F G : K[X]) := |ch1JointPoly h F G t|
  let A := monicDegLeFinsetK K n
  let B := ch2ExponentBox (movingPrimePrefix K n) n
  have hR : 0 ≤ R := (zero_lt_one.trans (ch2_eulerR_pos (K:=K))).le
  have hb : A ⊆ B := ch2_degree_le_box le_rfl le_rfl
  calc
    _ ≤ ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
        ∑ F ∈ monics K i, ∑ G ∈ monics K j, W F G := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [ch1_cum_jointPoly,abs_mul,abs_of_nonneg (ch1_hitFactor_unit h).1]
      apply (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (abs_nonneg _) (ch1_hitFactor_unit h).2) (pow_nonneg hR _)).trans
      apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (pow_nonneg hR _)).trans
      simp only [sum_mul]
      refine sum_le_sum fun F hf => ?_
      apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (pow_nonneg hR _)).trans
      rw [sum_mul]
      refine sum_le_sum fun G hg => ?_
      rw [←(mem_monic_layer.mp hf).2,←(mem_monic_layer.mp hg).2]
      exact (ch1_joint_tilt h F G).le
    _ = ∑ F ∈ A, ∑ G ∈ A, W F G := by
      have H (i : ℕ) : (∑ j ∈ range (n+1), ∑ F ∈ monics K i, ∑ G ∈ monics K j, W F G) =
          ∑ F ∈ monics K i, ∑ G ∈ A, W F G := by
        rw [sum_comm]
        exact sum_congr rfl fun F _ => ch2_monic_layer_sums n (W F)
      simp_rw [H]
      exact ch2_monic_layer_sums n (fun F => ∑ G ∈ A,W F G)
    _ ≤ ∑ F ∈ B, ∑ G ∈ B, W F G := by
      apply (sum_le_sum (fun F _ => sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => abs_nonneg _))).trans
      exact sum_le_sum_of_subset_of_nonneg hb (fun F _ _ => sum_nonneg fun G _ => abs_nonneg _)
    _ ≤ _ := ch1_jointEuler_box_bound hh hn hn_h n n n

private theorem ch1_geom_limit {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    Tendsto (ch1Geom u) atTop (𝓝 (u/(1-u))) := by
  have h := (hasSum_geometric_of_lt_one hu hu').tendsto_sum_nat.mul_const u
  convert h using 1
  · ext J
    unfold ch1Geom
    simp only [pow_succ, sum_mul]
  · rw [div_eq_mul_inv,mul_comm]

private theorem ch1_local_sigma (h P : K[X]) (pi : Irreducible P) :
    Tendsto (fun J => (if P∣h then 1-(size P)⁻¹ else 1) *
      ∑ a ∈ range (J+1), ∑ b ∈ range (J+1), ch1JointLocal h P (qK K:ℝ)⁻¹ a b)
      atTop (𝓝 (sigma (size P) (P∣h))) := by
  let q : ℝ := qK K
  let Q := size P
  let u := Q⁻¹
  have q0 : 0 < q := qK_cast_pos (K:=K)
  have q1 : 1 ≤ q := by dsimp [q]; linarith [qK_cast_ge_two (K:=K)]
  have hQ2 : 2 ≤ Q := (qK_cast_ge_two (K:=K)).trans
    (by dsimp only [Q,size]; simpa using pow_le_pow_right₀ q1 pi.natDegree_pos)
  have hQ : 0 < Q := by linarith
  have hu : 0 ≤ u := inv_nonneg.mpr hQ.le
  have hu' : u < 1 := (inv_lt_one₀ hQ).mpr (by linarith)
  have H := ch1_geom_limit hu hu'
  have he (J : ℕ) : (∑ a ∈ range (J+1), ∑ b ∈ range (J+1), ch1JointLocal h P q⁻¹ a b) =
      if P∣h then (1+ch1Geom u J)^2 else 1-(ch1Geom u J)^2 := by
    have hJ := ch1_local_sum h P q⁻¹ (inv_nonneg.mpr q0.le) J J false
    change (∑ a ∈ range (J+1), ∑ b ∈ range (J+1),
      if false then |ch1JointLocal h P q⁻¹ a b| else ch1JointLocal h P q⁻¹ a b) = _ at hJ
    simp only [ite_eq_right Bool.false_ne_true,inv_pow] at hJ
    rw [hJ]
    by_cases hP : P∣h
    · simp [hP,pow_two,u,Q,size,q]
    · simp [hP,pow_two,u,Q,size,q,sub_eq_add_neg]
  by_cases hp : P∣h
  · have hL : (1-u)*(1+u/(1-u))^2 = sigma Q (P∣h) := by
      rw [sigma,ite_eq_left hp]
      dsimp only [u]
      have hne : Q-1≠0 := by linarith
      field_simp
      ring
    rw [←hL]
    have hT := (((tendsto_const_nhds (x:=(1:ℝ))).add H).pow 2).const_mul (1-u)
    apply hT.congr
    intro J
    rw [he,ite_eq_left hp,ite_eq_left hp]
  · have hL : 1-(u/(1-u))^2 = sigma Q (P∣h) := by
      rw [sigma,ite_eq_right hp]
      dsimp only [u]
      have hne : Q-1≠0 := by linarith
      field_simp
    rw [←hL]
    have hT := (tendsto_const_nhds (x:=(1:ℝ))).sub (H.pow 2)
    apply hT.congr
    intro J
    rw [he,ite_eq_right hp,ite_eq_right hp,one_mul]

theorem ch1_jointEuler_prefix_limit {h : K[X]} (hh : h≠0) {d : ℕ} (hd : h.natDegree≤d) :
    Tendsto (fun J => ch1HitFactor h *
      ∑ F ∈ ch2ExponentBox (movingPrimePrefix K d) J,
        ∑ G ∈ ch2ExponentBox (movingPrimePrefix K d) J,
          ch1JointPoly h F G (qK K:ℝ)⁻¹)
      atTop (𝓝 (movingPrefixProduct d h)) := by
  let S := movingPrimePrefix K d
  have hs : irredSuppK h ⊆ S := by
    intro P hp
    obtain ⟨pm,pi,pd⟩ := (mem_irredSuppK_iff hh).mp hp
    exact mem_movingPrimePrefix.mpr ⟨pm,pi,(natDegree_le_of_dvd pd hh).trans hd⟩
  have he : ch1HitFactor h = ∏ P ∈ S,if P∣h then 1-(size P)⁻¹ else 1 := by
    have hS : S.filter (fun P => P∣h) = irredSuppK h := by
      ext P
      exact ⟨fun hp => by
        obtain ⟨hp,hPh⟩ := mem_filter.mp hp
        obtain ⟨pm,pi,_⟩ := mem_movingPrimePrefix.mp hp
        exact (mem_irredSuppK_iff hh).mpr ⟨pm,pi,hPh⟩,
        fun hp => mem_filter.mpr ⟨hs hp,((mem_irredSuppK_iff hh).mp hp).2.2⟩⟩
    rw [←prod_filter,hS,ch1HitFactor]
  have T (U : Finset K[X]) (hi : ∀ P∈U,Irreducible P) :
      Tendsto (fun J => ∏ P ∈ U, (if P∣h then 1-(size P)⁻¹ else 1) *
        ∑ a ∈ range (J+1), ∑ b ∈ range (J+1), ch1JointLocal h P (qK K:ℝ)⁻¹ a b)
        atTop (𝓝 (∏ P ∈ U,sigma (size P) (P∣h))) := by
    induction U using Finset.induction_on with
    | empty => simp only [prod_empty]; exact tendsto_const_nhds
    | @insert P U hp ih =>
      simp_rw [prod_insert hp]
      exact (ch1_local_sigma h P (hi P (mem_insert_self ..))).mul
        (ih (fun Q hQ => hi Q (mem_insert_of_mem hQ)))
  have hm : ∀ P∈S,P.Monic := fun P hp => (mem_movingPrimePrefix.mp hp).1
  have hi : ∀ P∈S,Irreducible P := fun P hp => (mem_movingPrimePrefix.mp hp).2.1
  apply (T S hi).congr
  intro J
  rw [prod_mul_distrib,←he]
  have H := ch1_box_prod h hm hi J J (qK K:ℝ)⁻¹ false
  simp only [ite_eq_right Bool.false_ne_true] at H
  rw [H]

theorem ch1_jointEuler_tail {h : K[X]} (hh : h≠0)
    (hadm : qK K=2 → X*(X+1)∣h) {n : ℕ} (hn : n≠0) (hn_h : h.natDegree≤n) :
    |movingSingular h - ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ch1Cum h i j| ≤
      Real.exp (ch1EulerConst K*(n:ℝ)^((1:ℝ)/4)) / (ch2EulerR K)^(n+1) := by
  let R := ch2EulerR K
  let t := ch2EulerT K
  let q : ℝ := qK K
  let A := monicDegLeFinsetK K n
  let T := Real.exp (ch1EulerConst K*(n:ℝ)^((1:ℝ)/4))
  let L := ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ch1Cum h i j
  let W (e : (K[X])×(K[X])) := ch1JointPoly h e.1 e.2 q⁻¹
  let WT (e : (K[X])×(K[X])) := |ch1JointPoly h e.1 e.2 t|
  have hR1 : 1 < R := ch2_eulerR_pos (K:=K)
  have hR : 0 < R := zero_lt_one.trans hR1
  have HL : L = ch1HitFactor h * ∑ e ∈ (A ×ˢ A),W e := by
    simp only [L,ch1_cum_jointPoly,←mul_sum]
    rw [sum_product (f:=W)]
    congr 1
    have HE (i : ℕ) :
        (∑ j ∈ range (n+1), ∑ F ∈ monics K i, ∑ G ∈ monics K j,ch1JointPoly h F G q⁻¹) =
          ∑ F ∈ monics K i, ∑ G ∈ A,ch1JointPoly h F G q⁻¹ := by
      rw [sum_comm]
      exact sum_congr rfl fun F _ => ch2_monic_layer_sums n (fun G => ch1JointPoly h F G q⁻¹)
    calc
      _ = ∑ i ∈ range (n+1), ∑ F ∈ monics K i, ∑ G ∈ A,ch1JointPoly h F G q⁻¹ :=
        sum_congr rfl fun i _ => HE i
      _ = _ := ch2_monic_layer_sums n (fun F => ∑ G ∈ A,ch1JointPoly h F G q⁻¹)
  have HP (d J : ℕ) (hd : n≤d) (hJ : n≤J) :
      |ch1HitFactor h * (∑ F ∈ ch2ExponentBox (movingPrimePrefix K d) J,
        ∑ G ∈ ch2ExponentBox (movingPrimePrefix K d) J,ch1JointPoly h F G q⁻¹) - L| ≤
          T/R^(n+1) := by
    let B := ch2ExponentBox (movingPrimePrefix K d) J
    have hab : A ⊆ B := ch2_degree_le_box hd hJ
    have hab' : (A ×ˢ A) ⊆ (B ×ˢ B) := by
      intro e he
      obtain ⟨h₁,h₂⟩ := mem_product.mp he
      exact mem_product.mpr ⟨hab h₁,hab h₂⟩
    change |ch1HitFactor h*(∑ F ∈ B,∑ G∈ B,W (F,G))-L| ≤ _
    rw [HL,←sum_product (f:=W),←mul_sub,←sum_sdiff hab' (f:=W),add_sub_cancel_right,abs_mul,
      abs_of_nonneg (ch1_hitFactor_unit h).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (ch1_hitFactor_unit h).2).trans ?_
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ e ∈ (B ×ˢ B)\(A ×ˢ A), WT e / R^(n+1) := by
        apply sum_le_sum
        intro e he
        obtain ⟨heb,hna⟩ := mem_sdiff.mp he
        obtain ⟨hf,hg⟩ := mem_product.mp heb
        have hm (P : K[X]) (hp : P∈movingPrimePrefix K d) : P.Monic :=
          (mem_movingPrimePrefix.mp hp).1
        have fm := ch2_box_monic hm hf
        have gm := ch2_box_monic hm hg
        have hdeg : n+1 ≤ e.1.natDegree+e.2.natDegree := by
          by_contra! hd'
          exact hna (mem_product.mpr ⟨mem_monicDegLeFinsetK.mpr ⟨fm,by omega⟩,
            mem_monicDegLeFinsetK.mpr ⟨gm,by omega⟩⟩)
        apply (le_div_iff₀ (pow_pos hR _)).mpr
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1.le hdeg)
          (abs_nonneg (W e))).trans_eq (ch1_joint_tilt h e.1 e.2)
      _ = (∑ e ∈ (B ×ˢ B)\(A ×ˢ A), WT e)/R^(n+1) := by rw [sum_div]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hR.le _)
        refine (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => abs_nonneg _)).trans ?_
        rw [sum_product (f:=WT)]
        exact ch1_jointEuler_box_bound hh hn hn_h d J J
  have HE (d : ℕ) (hd : n≤d) : |movingPrefixProduct d h-L| ≤ T/R^(n+1) := by
    apply le_of_tendsto (((ch1_jointEuler_prefix_limit hh (hn_h.trans hd)).sub tendsto_const_nhds).abs)
    filter_upwards [eventually_ge_atTop n] with J hJ
    exact HP d J hd hJ
  apply le_of_tendsto (((movingPrefixProduct_tendsto hh hadm).sub tendsto_const_nhds).abs)
  filter_upwards [eventually_ge_atTop n] with d hd
  exact HE d hd

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.ch1_raw_sbp
#print axioms SuperPolyChar2.Part63.ch1_euler_weighted_bound
#print axioms SuperPolyChar2.Part63.ch1_jointEuler_prefix_limit
#print axioms SuperPolyChar2.Part63.ch1_jointEuler_tail




namespace SuperPolyChar2.Part63

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part36b1b Part46f Part46h1 EulerRelative
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 650000

/-- The complete formal Ch1 Euler main term. This does not identify
the finite n-point correlation with its CRT-plus-corner main term. -/
theorem ch1_smooth_euler_main {x : ℝ} (hx : 12 ≤ x) {n : ℕ} (hn : 0<n)
    {h : K[X]} (hh : h ≠ 0) (hadm : qK K = 2 → X*(X+1) ∣ h) (hn_h : h.natDegree ≤ n) :
    let w := s86SmoothDegreeWeight x n
    let R := ch2EulerR K
    let T := Real.exp (ch1EulerConst K*(n:ℝ)^((1:ℝ)/4))
    |(∑ i∈ range (n+1),∑ j ∈ range (n+1),w i*w j*
        ∑ D ∈ monics K i,∑ E ∈ monics K j,ch1RawKernel h D E)-movingSingular h| ≤
          (((n:ℝ)/2)^2+1)*T/R^(n/3)+T/R^(n+1) := by
  dsimp only
  let w := s86SmoothDegreeWeight x n
  let R := ch2EulerR K
  let T := Real.exp (ch1EulerConst K*(n:ℝ)^((1:ℝ)/4))
  have hR1 : 1 < R := ch2_eulerR_pos (K:=K)
  have hR : 0 < R := zero_lt_one.trans hR1
  obtain ⟨hk,hkz⟩ := ch2_smooth_cut_spec hx hn
  have hw0 : w (n+1) = 0 := hkz _ (by omega)
  rw [ch1_raw_sbp hh w w hw0 hw0]
  let Δ := EulerSummation.diff w
  let H (i j : ℕ) := ch1Cum h i j
  have hD (i : ℕ) : |Δ i| ≤ (n:ℝ)/2 := by
    rw [abs_le]
    unfold Δ EulerSummation.diff
    exact ⟨by linarith [s94_smooth_weight_nonneg x n i,s94_smooth_weight_le_half x n (i+1)],
      by linarith [s94_smooth_weight_le_half x n i,s94_smooth_weight_nonneg x n (i+1)]⟩
  have hi (i j : ℕ) : |Δ i*Δ j-1| ≤ ((n:ℝ)/2)^2+1 := by
    calc
      _ ≤ |Δ i*Δ j|+1 := by simpa only [sub_eq_add_neg,abs_neg,abs_one] using abs_add_le (Δ i*Δ j) (-1)
      _ ≤ _ := by rw [abs_mul,pow_two]; exact add_le_add (mul_le_mul (hD i) (hD j)
        (abs_nonneg _) (by positivity)) le_rfl
  have leak (i j : ℕ) :
      |(Δ i*Δ j-1)*H i j| * R^(n/3) ≤ (((n:ℝ)/2)^2+1)*(|H i j| * R^(i+j)) := by
    by_cases hcut : n/3 ≤ i + j
    · rw [abs_mul,mul_assoc]
      exact mul_le_mul (hi i j) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1.le hcut)
        (abs_nonneg _)) (by positivity) (by positivity)
    · have hi' : i < n/3 := by omega
      have hj' : j < n/3 := by omega
      have hel (l : ℕ) (hl : l < n/3) : Δ l=1 := ch2_smooth_early_diff hx hn hl
      rw [hel i hi',hel j hj']
      simp only [one_mul,sub_self,zero_mul,abs_zero]
      positivity
  have e : (∑ i ∈ range (n+1),∑ j ∈ range (n+1), Δ i*Δ j*H i j) -
      (∑ i ∈ range (n+1),∑ j ∈ range (n+1), H i j) =
      ∑ i ∈ range (n+1),∑ j ∈ range (n+1),(Δ i*Δ j-1)*H i j := by
    simp only [←sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hLeak : |(∑ i ∈ range (n+1),∑ j ∈ range (n+1), Δ i*Δ j*H i j) -
      (∑ i ∈ range (n+1),∑ j ∈ range (n+1), H i j)| ≤ (((n:ℝ)/2)^2+1)*T/R^(n/3) := by
    rw [e]
    apply (le_div_iff₀ (pow_pos hR _)).mpr
    apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (pow_nonneg hR.le _)).trans
    rw [sum_mul]
    have hs :
        (∑ i ∈ range (n+1), |∑ j ∈ range (n+1), (Δ i*Δ j-1)*H i j| * R^(n/3)) ≤
        (((n:ℝ)/2)^2+1)*(∑ i ∈ range (n+1),∑ j ∈ range (n+1), |H i j| * R^(i+j)) := by
      simp only [mul_sum]
      apply sum_le_sum
      intro i _
      apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (pow_nonneg hR.le _)).trans
      rw [sum_mul]
      exact sum_le_sum fun j _ => leak i j
    exact hs.trans (mul_le_mul_of_nonneg_left (ch1_euler_weighted_bound hh hn.ne' hn_h)
      (by positivity))
  have hTail := ch1_jointEuler_tail hh hadm hn.ne' hn_h
  rw [abs_sub_comm] at hTail
  exact (abs_sub_le _ (∑ i ∈ range (n+1),∑ j ∈ range (n+1), H i j) _).trans
    (add_le_add hLeak hTail)

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.ch1_smooth_euler_main


namespace SuperPolyChar2.Part63
open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part36b1b Part46f Part46h1 EulerRelative
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 650000

private theorem ch1_euler_error_tendsto (C : ℝ) :
    Tendsto (fun n : ℕ => (((n:ℝ)/2)^2+1)*
      Real.exp (C*(n:ℝ)^((1:ℝ)/4))/(ch2EulerR K)^(n/3) +
      Real.exp (C*(n:ℝ)^((1:ℝ)/4))/(ch2EulerR K)^(n+1)) atTop (𝓝 0) := by
  let R := ch2EulerR K
  let D := max C 0
  let L := Real.log R/8
  let v := R^((-(1:ℝ))/8)
  let T (n : ℕ) := Real.exp (C*(n:ℝ)^((1:ℝ)/4))
  have hR := ch2_eulerR_pos (K:=K)
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hL : 0 < L := div_pos (Real.log_pos hR) (by norm_num)
  have hD : 0 ≤ D := le_max_right .. 
  have hv0 : 0 ≤ v := Real.rpow_nonneg hR0.le _
  have hv1 : v < 1 := Real.rpow_lt_one_of_one_lt_of_neg hR (by norm_num)
  have ht : Tendsto (fun n : ℕ => (3:ℝ)*(n:ℝ)^2*v^n) atTop (𝓝 0) := by
    simpa only [mul_assoc,mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
        (show |v| < 1 by rwa [abs_of_nonneg hv0])).const_mul 3
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop (max 12 ⌈(D/L)^2⌉₊)] with n hn
    have hn12 : 12 ≤ n := (le_max_left ..).trans hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hnR : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have hdN : (D/L)^2 ≤ n := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right 12 ⌈(D/L)^2⌉₊).trans hn)
    have hs : D/L ≤ Real.sqrt n := (Real.le_sqrt (div_nonneg hD hL.le) hnR).mpr hdN
    have hd' : D ≤ L*Real.sqrt n := by
      rw [mul_comm L]
      exact (div_le_iff₀ hL).mp hs
    have hex : C*(n:ℝ)^((1:ℝ)/4) ≤ (n:ℝ)*(Real.log R/8) := by
      calc
        _ ≤ D*(n:ℝ)^((1:ℝ)/4) := mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hnR _)
        _ ≤ D*Real.sqrt n := by
          rw [Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) hD
        _ ≤ (L*Real.sqrt n)*Real.sqrt n :=
          mul_le_mul_of_nonneg_right hd' (Real.sqrt_nonneg _)
        _ = _ := by rw [mul_assoc,←sq,Real.sq_sqrt hnR,mul_comm]
    let B := (R^((1:ℝ)/8))^n
    have hU : T n ≤ B := by
      dsimp only [T,B]
      rw [←Real.rpow_mul_natCast hR0.le,Real.rpow_def_of_pos hR0]
      apply Real.exp_le_exp.mpr
      convert hex using 1
      ring
    have hDen : (R^((1:ℝ)/4))^n ≤ R^(n/3) := by
      rw [←Real.rpow_mul_natCast hR0.le,←Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hR.le
      have h : (n:ℝ) ≤ 4*((n/3:ℕ):ℝ) := by exact_mod_cast (show n ≤ 4*(n/3) by omega)
      linarith
    have hV : B/(R^((1:ℝ)/4))^n = v^n := by
      dsimp only [B,v]
      rw [←div_pow,←Real.rpow_sub hR0]
      congr 2
      ring
    have hr : T n/R^(n/3) ≤ v^n := by
      apply (div_le_div_of_nonneg_right hU (pow_nonneg hR0.le _)).trans
      rw [←hV]
      exact div_le_div_of_nonneg_left (pow_nonneg (Real.rpow_nonneg hR0.le _) _)
        (pow_pos (Real.rpow_pos_of_pos hR0 _) _) hDen
    have hr' : T n/R^(n+1) ≤ v^n := hr.trans' (div_le_div_of_nonneg_left
      (Real.exp_nonneg _) (pow_pos hR0 _) (pow_le_pow_right₀ hR.le (by omega)))
    change (((n:ℝ)/2)^2+1)*T n/R^(n/3)+T n/R^(n+1) ≤ (3:ℝ)*(n:ℝ)^2*v^n
    rw [mul_div_assoc]
    refine (add_le_add (mul_le_mul_of_nonneg_left hr (by positivity)) hr').trans ?_
    calc
      _ = (((n:ℝ)/2)^2+2)*v^n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by nlinarith only [mul_nonneg (sub_nonneg.mpr hn1) (show 0 ≤ (n:ℝ)+1 by positivity)])
        (pow_nonneg hv0 _)

theorem ch1_smooth_euler_relative_uniform {x : ℝ} (hx : 12 ≤ x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
      let w := s86SmoothDegreeWeight x n
      dist ((∑ i ∈ range (n+1), ∑ j ∈ range (n+1), w i*w j*
        ∑ D ∈ monics K i,∑ E ∈ monics K j,ch1RawKernel h D E)/movingSingular h) 1 < ε := by
  intro ε hε
  have e := (ch1_euler_error_tendsto (K:=K) (ch1EulerConst K)).eventually
    (gt_mem_nhds (show 0 < ε/9 by positivity))
  filter_upwards [eventually_ge_atTop 1,e] with n hn he h hadm
  obtain ⟨hh,hd,ha⟩ := hadm
  let S := movingSingular h
  let w := s86SmoothDegreeWeight x n
  let A := ∑ i ∈ range (n+1),∑ j ∈ range (n+1),w i*w j*
    ∑ D ∈ monics K i,∑ E ∈ monics K j,ch1RawKernel h D E
  have hn_h : h.natDegree ≤ n := by
    rw [degree_eq_natDegree hh,Nat.cast_withBot] at hd
    exact (WithBot.coe_lt_coe.mp hd).le
  have hS := movingSingular_ge_ninth ha
  have hS0 : 0 < S := lt_of_lt_of_le (by norm_num) hS
  have H := (ch1_smooth_euler_main hx hn hh ha hn_h).trans_lt he
  change dist (A/S) 1 < ε
  rw [Real.dist_eq, show A/S-1=(A-S)/S by rw [sub_div,div_self hS0.ne'],
    abs_div,abs_of_pos hS0]
  exact (div_lt_iff₀ hS0).mpr (H.trans_le (by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hS) hε.le))

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.ch1_smooth_euler_relative_uniform
