
import SuperPolyChar2.Part63S94Ch2Smooth
import SuperPolyChar2.Part63S85EulerCut
import SuperPolyChar2.Part63MovingSingular
import SuperPolyChar2.Part48eTotientCofactors


namespace SuperPolyChar2.Part63
open Finset Polynomial EulerRelative Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option maxHeartbeats 300000

omit [Fintype K] [CharP K 2] in
/-- The actual primes of h, not all divisors of h, give the right
size in the short/long S85 Euler cut. -/
theorem ch2_hit_degree_mass {h : K[X]} (hh : h ≠ 0) :
    (irredSuppK h).card ≤ h.natDegree := by
  let S := irredSuppK h
  have hs (P : K[X]) (hp : P ∈ S) := (mem_irredSuppK_iff hh).mp hp
  have hd : (∏ P ∈ S, P) ∣ h := (prod_monic_primes_dvd_iff_K
    (fun P hp => (hs P hp).1) (fun P hp => (hs P hp).2.1.prime) h).mpr
      (fun P hp => (hs P hp).2.2)
  calc
    S.card = ∑ P ∈ S, (1:ℕ) := by simp
    _ ≤ ∑ P ∈ S, P.natDegree := sum_le_sum fun P hp => (hs P hp).2.1.natDegree_pos
    _ = (∏ P ∈ S, P).natDegree := (natDegree_prod_of_monic S id
      (fun P hp => (hs P hp).1)).symm
    _ ≤ h.natDegree := natDegree_le_of_dvd hd hh

private theorem ch2_euler_bases (q : ℝ) (hq : 1 < q) :
    let R := q ^ ((1:ℝ)/4)
    1 < R ∧ 0 < R/q ∧ R/q < 1 := by
  dsimp only
  have qpos : 0 < q := zero_lt_one.trans hq
  have hR := Real.one_lt_rpow hq (by norm_num : (0:ℝ) < 1/4)
  refine ⟨hR, div_pos (zero_lt_one.trans hR) qpos, (div_lt_one qpos).mpr ?_⟩
  conv_rhs => rw [← Real.rpow_one q]
  exact Real.rpow_lt_rpow_of_exponent_lt hq (by norm_num)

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

private theorem ch2_geom_short {R : ℝ} (hR : 1 < R) (D : ℕ) :
    (∑ d ∈ range (D+1), R^d) ≤ (R/(R-1))*R^D := by
  have hpos : 0 < R-1 := sub_pos.mpr hR
  have h (N : ℕ) : (∑ d ∈ range N, R^d)*(R-1)=R^N-1 := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ,add_mul,ih,pow_succ]; ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, h, pow_succ, mul_comm R]
  linarith

/-- The q^{1/4} Euler cut on the true prime divisors of the moving shift.
The only numerical input is the existing exact Nat.log budget. -/
theorem ch2_euler_hit_cut {h : K[X]} (hh : h ≠ 0) {n : ℕ} (hn : n ≠ 0)
    (hd : h.natDegree ≤ n) :
    let R := (qK K:ℝ)^((1:ℝ)/4)
    let t := R/(qK K:ℝ)
    (∑ P ∈ irredSuppK h, t^P.natDegree) ≤
      (R/(R-1))*((qK K:ℝ)+1)*(n:ℝ)^((1:ℝ)/4) := by
  dsimp only
  let q : ℝ := qK K
  let R := q^((1:ℝ)/4)
  let t := R/q
  let D := Nat.log (qK K) n
  let S := irredSuppK h
  change (∑ P ∈ S, t^P.natDegree) ≤ (R/(R-1))*(q+1)*(n:ℝ)^((1:ℝ)/4)
  have hq' : 1 < qK K := lt_of_lt_of_le (by decide) (two_le_qK (K := K))
  have hq : 1 < q := by dsimp [q]; exact_mod_cast hq'
  have hqpos : 0 < q := zero_lt_one.trans hq
  obtain ⟨hR,ht,ht1⟩ := ch2_euler_bases q hq
  let U := S.filter fun P => P.natDegree ≤ D
  let V := S.filter fun P => ¬P.natDegree ≤ D
  have hmap : ∀ P ∈ U, P.natDegree ∈ range (D+1) := by
    intro P hP
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hP).2)
  have hU : (∑ P ∈ U, t^P.natDegree) ≤ (R/(R-1))*R^D := by
    apply le_trans _ (ch2_geom_short hR D)
    rw [←sum_fiberwise_of_maps_to hmap]
    apply sum_le_sum
    intro d _
    let W := U.filter fun P => P.natDegree = d
    have hW : (W.card:ℝ) ≤ q^d := by
      dsimp only [W,q]
      exact_mod_cast ch2_prefix_layer_card
        (fun P hP => monic_of_mem_irredSuppK (mem_filter.mp hP).1)
        (fun P hP => irreducible_of_mem_irredSuppK (mem_filter.mp hP).1) d
    calc
      (∑ P ∈ W, t^P.natDegree) = ∑ _P ∈ W, t^d := by
        exact sum_congr rfl (fun P hp => congrArg (fun k : ℕ => t^k) (mem_filter.mp hp).2)
      _ = (W.card:ℝ)*t^d := by rw [sum_const,nsmul_eq_mul]
      _ ≤ q^d*t^d := mul_le_mul_of_nonneg_right hW (pow_nonneg ht.le _)
      _ = R^d := by dsimp only [t]; rw [←mul_pow,mul_div_cancel₀ _ hqpos.ne']
  have hV : (∑ P ∈ V, t^P.natDegree) ≤ (n:ℝ)*t^D := by
    have hc : V.card ≤ n :=
      (card_le_card (filter_subset ..)).trans ((ch2_hit_degree_mass hh).trans hd)
    calc
      _ ≤ ∑ _P ∈ V, t^D := by
        refine sum_le_sum fun P hp => pow_le_pow_of_le_one ht.le ht1.le ?_
        exact Nat.le_of_lt (lt_of_not_ge (mem_filter.mp hp).2)
      _ = (V.card:ℝ)*t^D := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg ht.le _)
  have hs : (∑ P ∈ U, t^P.natDegree)+(∑ P ∈ V, t^P.natDegree) =
      ∑ P ∈ S, t^P.natDegree := sum_filter_add_sum_filter_not ..
  have hL : 1 ≤ R/(R-1) := (le_div_iff₀ (sub_pos.mpr hR)).mpr (by linarith)
  rw [←hs]
  calc
    _ ≤ (R/(R-1))*R^D+(n:ℝ)*t^D := add_le_add hU hV
    _ ≤ (R/(R-1))*(R^D+(n:ℝ)*t^D) := by
      rw [mul_add]
      exact add_le_add le_rfl (le_mul_of_one_le_left (show 0 ≤ (n:ℝ)*t^D by positivity) hL)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (moving_euler_log_cut_budget hq' hn)
        (div_nonneg (zero_lt_one.trans hR).le (sub_pos.mpr hR).le)

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.ch2_hit_degree_mass
#print axioms SuperPolyChar2.Part63.ch2_euler_hit_cut


namespace SuperPolyChar2.Part63
open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part36b1b Part46f Part46h1 Part47e EulerRelative Char2Chowla.Part27b2CS Char2Chowla.Part27b2C
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option maxHeartbeats 400000

def ch2DivisorKernel (h D : K[X]) : ℝ :=
  if IsCoprime D h then (qK K:ℝ)^D.natDegree * (muK D:ℝ) / (residueUnitCount D:ℝ) else 0

theorem ch2_cum_divisor_average (h : K[X]) (i : ℕ) :
    ch2Cum h i = ((qK K:ℝ)^i)⁻¹ *
      ∑ F ∈ monics K i, ∑ D ∈ monicDivisorsK F, ch2DivisorKernel h D := by
  rw [←Part53AdditiveVaughanArithmetic.pair_layer (fun D _ => ch2DivisorKernel h D)]
  simp only [ch2Cum,ch2Coeff,mul_sum]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro D hD
  have hd := (mem_monic_layer.mp hD).2
  have hji : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hq : (qK K:ℝ) ≠ 0 := by exact_mod_cast (qK_pos (K:=K)).ne'
  have hc {d : ℕ} : (monics K d).card = qK K ^ d := by
    rw [monics,card_image_of_injective _ Subtype.val_injective, card_univ,card_monicDegK]
  rw [sum_const,nsmul_eq_mul,hc,Nat.cast_pow,ch2DivisorKernel,hd]
  split_ifs
  · rw [show (qK K:ℝ)^i = (qK K:ℝ)^(i-j)*(qK K:ℝ)^j by rw [←pow_add,Nat.sub_add_cancel hji]]
    rw [mul_inv_rev]
    have hx : ((qK K:ℝ)^(i-j))⁻¹ * (qK K:ℝ)^(i-j) = 1 := inv_mul_cancel₀ (pow_ne_zero _ hq)
    have hy : ((qK K:ℝ)^j)⁻¹ * (qK K:ℝ)^j = 1 := inv_mul_cancel₀ (pow_ne_zero _ hq)
    rw [show (qK K:ℝ)^(i-j) * (((qK K:ℝ)^j)⁻¹ * ((qK K:ℝ)^(i-j))⁻¹ *
        ((qK K:ℝ)^j * (muK D:ℝ)/(residueUnitCount D:ℝ))) =
      (((qK K:ℝ)^(i-j))⁻¹ * (qK K:ℝ)^(i-j)) *
        (((qK K:ℝ)^j)⁻¹ * (qK K:ℝ)^j) * ((muK D:ℝ)/(residueUnitCount D:ℝ)) by ring,
      hx,hy,one_mul,one_mul]
  · simp

-- Isolated specialization of Part58Euler.divisor_sqfree_powerset; its
-- source is read-only and the independent .olean is not loaded yet.
omit [CharP K 2] in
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

omit [CharP K 2] in
private theorem ch2_divisorKernel_one (h : K[X]) : ch2DivisorKernel h 1 = 1 := by
  have hφ : residueUnitCount (1:K[X]) = 1 := by
    rw [residueUnitCount,filter_true_of_mem (fun _ _ => isCoprime_one_right),card_univ,
      card_degreeLTK,natDegree_one,pow_zero]
  simp [ch2DivisorKernel,hφ,muK_one,isCoprime_one_left]

omit [CharP K 2] in
private theorem ch2_divisorKernel_mul (h : K[X]) {A B : K[X]}
    (ha : A.Monic) (hb : B.Monic) (hab : IsCoprime A B) :
    ch2DivisorKernel h (A*B) = ch2DivisorKernel h A * ch2DivisorKernel h B := by
  rw [ch2DivisorKernel,IsCoprime.mul_left_iff]
  by_cases hA : IsCoprime A h <;> by_cases hB : IsCoprime B h <;>
    simp only [hA,hB,ch2DivisorKernel,and_self,and_false,false_and,ite_true,ite_false,mul_zero,zero_mul]
  rw [ha.natDegree_mul hb,pow_add,muK_mul_coprime hab,Part46l5.residue_unit_mul ha hb hab,
    Nat.cast_mul,Int.cast_mul]
  ring

def ch2PrimeLocal (h P : K[X]) : ℝ := if P ∣ h then 1 else -1/(size P-1)

private theorem ch2_primeLocal_kernel (h : K[X]) {P : K[X]} (hm : P.Monic)
    (hi : Irreducible P) : 1 + ch2DivisorKernel h P = ch2PrimeLocal h P := by
  rw [ch2PrimeLocal,ch2DivisorKernel,hi.coprime_iff_not_dvd]
  by_cases hd : P ∣ h
  · simp [hd]
  · simp only [hd,not_false_eq_true,ite_true,ite_false]
    have hφ : residueUnitCount P = qK K ^ P.natDegree - 1 := by
      simpa only [pow_one,one_mul,Nat.sub_self,pow_zero] using
        Part48e.totient_prime_power hm hi (by decide : 0 < 1)
    have hq : 1 < qK K ^ P.natDegree :=
      (show 1 < qK K from lt_of_lt_of_le (by decide) two_le_qK).trans_le
        (by simpa using Nat.pow_le_pow_right (qK_pos (K:=K)) hi.natDegree_pos)
    have hq' : 1 < (qK K:ℝ)^P.natDegree := by exact_mod_cast hq
    rw [hφ,Nat.cast_sub hq.le,Nat.cast_pow,Nat.cast_one,
      muK_irreducible hi,size]
    push_cast
    field_simp
    ring

omit [CharP K 2] in
private theorem ch2_divisorKernel_prod (h : K[X]) (U : Finset K[X])
    (hm : ∀ p ∈ U, p.Monic) (hi : ∀ p ∈ U, Irreducible p) :
    ch2DivisorKernel h (∏ p ∈ U,p) = ∏ p ∈ U,ch2DivisorKernel h p := by
  induction U using Finset.induction_on with
  | empty => simp [ch2_divisorKernel_one]
  | @insert p U hp ih =>
    have pm := hm p (mem_insert_self ..)
    have pi := hi p (mem_insert_self ..)
    have Um (u) (hu : u ∈ U) := hm u (mem_insert_of_mem hu)
    have Ui (u) (hu : u ∈ U) := hi u (mem_insert_of_mem hu)
    have he : IsCoprime p (∏ u ∈ U,u) := by
      apply IsCoprime.prod_right
      intro u hu
      rw [pi.coprime_iff_not_dvd]
      intro hpu
      have hEq := Polynomial.eq_of_monic_of_associated pm (Um u hu)
        (pi.associated_of_dvd (Ui u hu) hpu)
      exact hp (hEq.symm ▸ hu)
    have hUm : (∏ Q ∈ U,Q).Monic := monic_prod_of_monic U id Um
    rw [prod_insert hp,prod_insert hp,ch2_divisorKernel_mul h pm hUm he,ih Um Ui]

/-- The actual Ch2 divisor convolution, slice by slice. All low
modulus and h gates are in the same kernel as the AP calculation. -/
theorem ch2_divisorEuler (h : K[X]) {F : K[X]} (hm : F.Monic) :
    (∑ D ∈ monicDivisorsK F, ch2DivisorKernel h D) =
      ∏ P ∈ irredSuppK F, ch2PrimeLocal h P := by
  classical
  calc
    _ = ∑ D ∈ (monicDivisorsK F).filter Squarefree, ch2DivisorKernel h D := by
      rw [sum_filter]
      apply sum_congr rfl
      intro D _
      by_cases hs : Squarefree D
      · rw [ite_eq_left hs]
      · simp [hs,ch2DivisorKernel,muK]
    _ = ∑ U ∈ (irredSuppK F).powerset, ∏ P ∈ U, ch2DivisorKernel h P := by
      rw [ch2_sqfree_divisor_powerset hm]
      refine sum_congr rfl fun U hU => ch2_divisorKernel_prod h U ?_ ?_
      · exact fun P hP => monic_of_mem_irredSuppK (mem_powerset.mp hU hP)
      · exact fun P hP => irreducible_of_mem_irredSuppK (mem_powerset.mp hU hP)
    _ = _ := by
      rw [←prod_one_add]
      exact prod_congr rfl fun P hP => ch2_primeLocal_kernel h
        (monic_of_mem_irredSuppK hP) (irreducible_of_mem_irredSuppK hP)

def ch2PolyEuler (h F : K[X]) (t : ℝ) : ℝ :=
  t^F.natDegree * ∏ P ∈ irredSuppK F, ch2PrimeLocal h P

/-- Concrete multiplicative coefficient formula, not an assumed Euler input. -/
theorem ch2_cum_euler (h : K[X]) (i : ℕ) :
    ch2Cum h i = ∑ F ∈ monics K i, ch2PolyEuler h F (qK K:ℝ)⁻¹ := by
  rw [ch2_cum_divisor_average,mul_sum]
  apply sum_congr rfl
  intro F hF
  obtain ⟨hm, hd⟩ := mem_monic_layer.mp hF
  rw [ch2PolyEuler,hd,inv_pow,ch2_divisorEuler h hm]

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.ch2_cum_divisor_average
#print axioms SuperPolyChar2.Part63.ch2_divisorEuler
#print axioms SuperPolyChar2.Part63.ch2_cum_euler


namespace SuperPolyChar2.Part63
open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part36b1b Part46f Part46h1 EulerRelative
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
variable {K : Type*} [Field K]
set_option maxHeartbeats 650000

def ch2PowForm (s : Finset K[X]) (e : s → ℕ) : K[X] :=
  ∏ P : s, P.val ^ e P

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

def ch2ExponentBox (s : Finset K[X]) (J : ℕ) : Finset K[X] :=
  (Fintype.piFinset (fun _P : s => range (J+1))).image (ch2PowForm s)

theorem ch2_box_monic {s : Finset K[X]} (hm : ∀ P ∈ s,P.Monic)
    {J : ℕ} {F : K[X]} (hF : F ∈ ch2ExponentBox s J) : F.Monic := by
  obtain ⟨e,_,rfl⟩ := mem_image.mp hF
  exact ch2_powForm_monic (s:=s) hm e

theorem ch2_degree_le_box [Fintype K] {d J n : ℕ} (hd : n ≤ d) (hJ : n ≤ J) :
    monicDegLeFinsetK K n ⊆ ch2ExponentBox (movingPrimePrefix K d) J := by
  intro F hF
  obtain ⟨fm,fd⟩ := mem_monicDegLeFinsetK.mp hF
  let s := movingPrimePrefix K d
  let e : s → ℕ := fun P => multK F P
  have hs : irredSuppK F ⊆ s := by
    intro P hp
    obtain ⟨pm,pi,pf⟩ := (mem_irredSuppK_iff fm.ne_zero).mp hp
    exact mem_movingPrimePrefix.mpr ⟨pm,pi, (natDegree_le_of_dvd pf fm.ne_zero).trans (fd.trans hd)⟩
  refine mem_image.mpr ⟨e,?_,?_⟩
  · simp only [Fintype.mem_piFinset,mem_range,Nat.lt_succ_iff]
    intro P
    obtain ⟨pm,pi,_⟩ := mem_movingPrimePrefix.mp P.property
    have hm := (pow_dvd_iff_multK_le pm pi.prime fm.ne_zero (e P)).mpr le_rfl
    have he := natDegree_le_of_dvd hm fm.ne_zero
    rw [natDegree_pow] at he
    calc
      e P ≤ e P * P.val.natDegree := by
        have h : 1 ≤ P.val.natDegree := pi.natDegree_pos
        exact (mul_one (e P)).symm.le.trans (Nat.mul_le_mul_left _ h)
      _ ≤ F.natDegree := he
      _ ≤ J := fd.trans hJ
  · unfold ch2PowForm
    rw [prod_coe_sort s (fun P => P ^ multK F P), ←prod_subset hs]
    · exact (monic_eq_prod_irredSuppK fm).symm
    · intro P hp hnot
      rw [show multK F P = 0 by
        by_contra h
        obtain ⟨pm,pi,_⟩ := mem_movingPrimePrefix.mp hp
        have hdvd := (dvd_iff_multK_pos pm pi.prime fm.ne_zero).mpr (Nat.pos_of_ne_zero h)
        exact hnot ((mem_irredSuppK_iff fm.ne_zero).mpr ⟨pm,pi,hdvd⟩), pow_zero]

variable [Fintype K]
def ch2LocalTerm (h P : K[X]) (t : ℝ) (e : ℕ) : ℝ :=
  (t^P.natDegree)^e * if e=0 then 1 else ch2PrimeLocal h P

private theorem ch2_powForm_euler (h : K[X]) {s : Finset K[X]}
    (hm : ∀ P ∈ s,P.Monic) (hi : ∀ P ∈ s,Irreducible P)
    (e : s → ℕ) (t : ℝ) :
    ch2PolyEuler h (ch2PowForm s e) t = ∏ P : s, ch2LocalTerm h P t (e P) := by
  have hdeg : (ch2PowForm s e).natDegree = ∑ P : s, P.val.natDegree * e P := by
    unfold ch2PowForm
    rw [natDegree_prod_of_monic (univ : Finset s) (fun P => P.val ^ e P)
      (fun P _ => (hm P.val P.property).pow _)]
    exact sum_congr rfl fun P _ => by rw [natDegree_pow,Nat.mul_comm]
  rw [ch2PolyEuler,hdeg,ch2_powForm_support hm hi,prod_image Subtype.val_injective.injOn,
    ←prod_pow_eq_pow_sum]
  simp_rw [pow_mul]
  have he : (∏ P ∈ univ.filter (fun P : s => e P ≠ 0), ch2PrimeLocal h P.val) =
      ∏ P : s, if e P = 0 then 1 else ch2PrimeLocal h P.val := by
    rw [prod_filter]
    exact prod_congr rfl fun P _ => by by_cases hP : e P = 0 <;> simp [hP]
  rw [he,←prod_mul_distrib]
  rfl


theorem ch2_box_eval (h : K[X]) {s : Finset K[X]}
    (hm : ∀ P ∈ s,P.Monic) (hi : ∀ P ∈ s,Irreducible P) (J : ℕ) (t : ℝ) :
    (∑ F ∈ ch2ExponentBox s J, ch2PolyEuler h F t) =
      ∏ P ∈ s, ∑ e ∈ range (J+1), ch2LocalTerm h P t e := by
  rw [ch2ExponentBox,sum_image (ch2_powForm_injective hm hi).injOn]
  simp_rw [ch2_powForm_euler h hm hi]
  rw [sum_prod_piFinset (ι:=s) (range (J+1)) (fun P e => ch2LocalTerm h P.val t e)]
  exact prod_coe_sort s (fun P => ∑ e ∈ range (J+1), ch2LocalTerm h P t e)

theorem ch2_box_abs_eval (h : K[X]) {s : Finset K[X]}
    (hm : ∀ P ∈ s,P.Monic) (hi : ∀ P ∈ s,Irreducible P) (J : ℕ) (t : ℝ) :
    (∑ F ∈ ch2ExponentBox s J, |ch2PolyEuler h F t|) =
      ∏ P ∈ s, ∑ e ∈ range (J+1), |ch2LocalTerm h P t e| := by
  rw [ch2ExponentBox,sum_image (ch2_powForm_injective hm hi).injOn]
  simp_rw [ch2_powForm_euler h hm hi,Finset.abs_prod]
  rw [sum_prod_piFinset (ι:=s) (range (J+1)) (fun P e => |ch2LocalTerm h P.val t e|)]
  exact prod_coe_sort s (fun P => ∑ e ∈ range (J+1), |ch2LocalTerm h P t e|)

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.ch2_degree_le_box
#print axioms SuperPolyChar2.Part63.ch2_box_eval
#print axioms SuperPolyChar2.Part63.ch2_box_abs_eval


namespace SuperPolyChar2.Part63
open Polynomial Finset 
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part36b1b Part46f Part46h1 EulerRelative
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option maxHeartbeats 650000

def ch2EulerR (K : Type*) [Field K] [Fintype K] : ℝ :=
  (qK K:ℝ)^((1:ℝ)/4)

def ch2EulerT (K : Type*) [Field K] [Fintype K] : ℝ :=
  ch2EulerR K/(qK K:ℝ)

def ch2EulerConst (K : Type*) [Field K] [Fintype K] : ℝ :=
  (ch2EulerR K/(ch2EulerR K-1)*((qK K:ℝ)+1) + 2/(1-ch2EulerT K))/(1-ch2EulerT K)

theorem ch2_eulerR_pos : 1 < ch2EulerR K :=
  (ch2_euler_bases (qK K:ℝ) (by linarith [qK_cast_ge_two (K:=K)])).1

theorem ch2_eulerT_bounds : 0 < ch2EulerT K ∧ ch2EulerT K < 1 :=
  (ch2_euler_bases (qK K:ℝ) (by linarith [qK_cast_ge_two (K:=K)])).2

private theorem ch2_geom_le {u : ℝ} (hu : 0 ≤ u) (hu₁ : u < 1) (J : ℕ) :
    (∑ e ∈ range J, u^e) ≤ 1/(1-u) := by
  apply (le_div_iff₀ (sub_pos.mpr hu₁)).mpr
  rw [show (∑ e ∈ range J, u^e)*(1-u) = -((∑ e ∈ range J, u^e)*(u-1)) by ring,
    geom_sum_mul]
  linarith only [pow_nonneg hu J]

omit [CharP K 2] in
private theorem ch2_local_abs_le (h P : K[X]) (hi : Irreducible P)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (J : ℕ) :
    (∑ e ∈ range (J+1), |ch2LocalTerm h P t e|) ≤
      1+ |ch2PrimeLocal h P| *t^P.natDegree/(1-t) := by
  let u := t^P.natDegree
  let c := |ch2PrimeLocal h P|
  have hu : 0 ≤ u := pow_nonneg ht _
  have hut : u ≤ t := by
    dsimp only [u]
    simpa only [pow_one] using pow_le_pow_of_le_one ht ht'.le hi.natDegree_pos
  have he : ∀ j : ℕ, (∑ e ∈ range (j+1), |ch2LocalTerm h P t e|) =
      1+c*u*∑ e ∈ range j, u^e := by
    intro j
    induction j with
    | zero => simp [ch2LocalTerm]
    | succ j ih =>
      rw [sum_range_succ,ih,sum_range_succ]
      rw [ch2LocalTerm,ite_eq_right (by omega : j+1≠0),abs_mul,abs_of_nonneg (pow_nonneg hu _)]
      change 1+c*u*(∑ e ∈ range j,u^e)+u^(j+1)*c=1+c*u*((∑ e ∈ range j,u^e)+u^j)
      rw [pow_succ]
      ring
  rw [he]
  dsimp only [u,c]
  apply add_le_add le_rfl
  have hac : 0 ≤ c*u := mul_nonneg (abs_nonneg _) hu
  change c*u * (∑ e ∈ range J, u^e) ≤ c*u/(1-t)
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hac
  calc
    _ ≤ 1/(1-u) := ch2_geom_le hu (hut.trans_lt ht') J
    _ ≤ (1-t)⁻¹ := by
      rw [one_div]
      exact (inv_le_inv₀ (sub_pos.mpr (hut.trans_lt ht')) (sub_pos.mpr ht')).mpr (by linarith)

private theorem ch2_norm_prime_le (h P : K[X]) (hi : Irreducible P) :
    |ch2PrimeLocal h P| ≤ (if P ∣ h then 1 else 0) + 2/(qK K:ℝ)^P.natDegree := by
  have hq : 1 ≤ (qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  have hQ : 2 ≤ (qK K:ℝ)^P.natDegree := (qK_cast_ge_two (K:=K)).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ hq hi.natDegree_pos)
  rw [ch2PrimeLocal,size]
  by_cases hp : P ∣ h
  · simp only [ite_eq_left hp,abs_one]
    exact le_add_of_nonneg_right (div_nonneg (by norm_num) (by linarith))
  · have hnn : 0 ≤ (1:ℝ)/((qK K:ℝ)^P.natDegree-1) :=
      div_nonneg (by norm_num) (by linarith)
    rw [ite_eq_right hp,ite_eq_right hp,zero_add,neg_div,abs_neg,abs_of_nonneg hnn]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith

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

theorem ch2_weighted_prefix_euler_mass {h : K[X]} (hh : h ≠ 0) {n : ℕ}
    (hn : n ≠ 0) (hn_h : h.natDegree ≤ n) (d : ℕ) :
    (∑ P ∈ movingPrimePrefix K d, |ch2PrimeLocal h P| * (ch2EulerT K)^P.natDegree) ≤
      (ch2EulerR K/(ch2EulerR K-1)*((qK K:ℝ)+1) + 2/(1-ch2EulerT K))*(n:ℝ)^((1:ℝ)/4) := by
  let q : ℝ := qK K
  let R := ch2EulerR K
  let t := ch2EulerT K
  let S := movingPrimePrefix K d
  let H := S.filter fun P => P ∣ h
  have ht := (ch2_eulerT_bounds (K:=K)).1
  have ht' := (ch2_eulerT_bounds (K:=K)).2
  have hq : 0 < q := by dsimp [q]; exact_mod_cast (qK_pos (K:=K))
  have hr := ch2_eulerR_pos (K:=K)
  have htd : 0 < 1-t := sub_pos.mpr ht'
  have hsmall : (∑ P ∈ H, t^P.natDegree) ≤ (R/(R-1))*(q+1)*(n:ℝ)^((1:ℝ)/4) := by
    have hSH : H ⊆ irredSuppK h := by
      intro P hp
      obtain ⟨hP,hPh⟩ := mem_filter.mp hp
      obtain ⟨pm,pi,_⟩ := mem_movingPrimePrefix.mp hP
      exact (mem_irredSuppK_iff hh).mpr ⟨pm,pi,hPh⟩
    exact (sum_le_sum_of_subset_of_nonneg hSH (fun _ _ _ => pow_nonneg ht.le _)).trans
      (ch2_euler_hit_cut hh hn hn_h)
  have hs : 1 ≤ (n:ℝ)^((1:ℝ)/4) := Real.one_le_rpow (by exact_mod_cast Nat.pos_of_ne_zero hn) (by norm_num)
  change (∑ P ∈ S, |ch2PrimeLocal h P| *t^P.natDegree) ≤
    (R/(R-1)*(q+1)+2/(1-t))*(n:ℝ)^((1:ℝ)/4)
  calc
    _ ≤ ∑ P ∈ S, ((if P ∣ h then 1 else 0) + 2/q^P.natDegree) * t^P.natDegree := by
      exact sum_le_sum fun P hp => mul_le_mul_of_nonneg_right
        (ch2_norm_prime_le h P (mem_movingPrimePrefix.mp hp).2.1) (pow_nonneg ht.le _)
    _ = (∑ P ∈ H, t^P.natDegree)+2*∑ P ∈ S,(t/q)^P.natDegree := by
      simp_rw [add_mul]
      rw [sum_add_distrib,mul_sum,sum_filter]
      congr 1
      · exact sum_congr rfl fun P _ => by split <;> simp_all
      · exact sum_congr rfl fun P _ => by rw [div_pow]; ring
    _ ≤ (R/(R-1))*(q+1)*(n:ℝ)^((1:ℝ)/4)+2/(1-t) := by
      apply add_le_add hsmall
      calc
        _ ≤ 2*(1/(1-t)) := mul_le_mul_of_nonneg_left
          (ch2_prefix_exp_sum (K:=K) d ht.le ht') (by norm_num)
        _ = _ := by ring
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hs)

/-- Uniform Rankin absolute mass on the actual finite exponent boxes
with arbitrary prime-degree and exponent cuts. -/
theorem ch2_box_euler_mass {h : K[X]} (hh : h ≠ 0) {n : ℕ}
    (hn : n ≠ 0) (hn_h : h.natDegree ≤ n) (d J : ℕ) :
    (∑ F ∈ ch2ExponentBox (movingPrimePrefix K d) J, |ch2PolyEuler h F (ch2EulerT K)|) ≤
      Real.exp (ch2EulerConst K*(n:ℝ)^((1:ℝ)/4)) := by
  let S := movingPrimePrefix K d
  let t := ch2EulerT K
  let v (P : K[X]) := |ch2PrimeLocal h P| *t^P.natDegree/(1-t)
  have ht := (ch2_eulerT_bounds (K:=K)).1
  have ht' := (ch2_eulerT_bounds (K:=K)).2
  have hv (P : K[X]) : 0 ≤ v P := div_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg ht.le _))
    (sub_pos.mpr ht').le
  have sm : ∀ P ∈ S,P.Monic := fun P hp => (mem_movingPrimePrefix.mp hp).1
  have si : ∀ P ∈ S,Irreducible P := fun P hp => (mem_movingPrimePrefix.mp hp).2.1
  rw [ch2_box_abs_eval h sm si J t]
  calc
    _ ≤ ∏ P ∈ S, (1+v P) := by
      exact prod_le_prod₀ (fun P _ => sum_nonneg fun _ _ => abs_nonneg _)
        (fun P hp => ch2_local_abs_le h P (si P hp) ht.le ht' J)
    _ ≤ ∏ P ∈ S, Real.exp (v P) := prod_le_prod₀ (fun P _ => by linarith [hv P])
      (fun P _ => by linarith [Real.add_one_le_exp (v P)])
    _ = Real.exp (∑ P ∈ S,v P) := (Real.exp_sum ..).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      dsimp only [v,ch2EulerConst]
      rw [←sum_div,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (ch2_weighted_prefix_euler_mass hh hn hn_h d)
        (sub_pos.mpr ht').le

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.ch2_weighted_prefix_euler_mass
#print axioms SuperPolyChar2.Part63.ch2_box_euler_mass


namespace SuperPolyChar2.Part63
open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part36b1b Part46f Part46h1 EulerRelative
open scoped Classical Topology
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option maxHeartbeats 650000

omit [CharP K 2] in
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

theorem ch2_euler_weighted_bound {h : K[X]} (hh : h ≠ 0) {n : ℕ}
    (hn : n ≠ 0) (hn_h : h.natDegree ≤ n) :
    (∑ d ∈ range (n+1), |ch2Cum h d| * (ch2EulerR K)^d) ≤
      Real.exp (ch2EulerConst K*(n:ℝ)^((1:ℝ)/4)) := by
  let R := ch2EulerR K
  let t := ch2EulerT K
  let q : ℝ := qK K
  have hR : 0 ≤ R := (zero_lt_one.trans (ch2_eulerR_pos (K:=K))).le
  calc
    _ ≤ ∑ d ∈ range (n+1), ∑ F ∈ monics K d, |ch2PolyEuler h F t| := by
      refine sum_le_sum fun d _ => ?_
      rw [ch2_cum_euler]
      refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (pow_nonneg hR d)).trans ?_
      rw [sum_mul]
      apply sum_le_sum
      intro F hF
      have hfd := (mem_monic_layer.mp hF).2
      rw [←abs_of_nonneg (pow_nonneg hR d),←abs_mul,ch2PolyEuler,ch2PolyEuler,
        ←hfd]
      dsimp only [t,ch2EulerT]
      rw [div_eq_mul_inv,mul_pow]
      ring_nf
      exact le_rfl
    _ = ∑ F ∈ monicDegLeFinsetK K n, |ch2PolyEuler h F t| :=
      ch2_monic_layer_sums n (fun F => |ch2PolyEuler h F t|)
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (ch2_degree_le_box le_rfl le_rfl)
       (fun _ _ _ => abs_nonneg _)).trans (ch2_box_euler_mass hh hn hn_h n n)

private theorem ch2_local_tendsto (h P : K[X]) (hi : Irreducible P) :
    Tendsto (fun J => ∑ e ∈ range (J+1), ch2LocalTerm h P (qK K:ℝ)⁻¹ e)
      atTop (𝓝 (sigma (size P) (P ∣ h))) := by
  let q : ℝ := qK K
  let Q := size P
  let u := Q⁻¹
  let c := ch2PrimeLocal h P
  have hq : 1 ≤ q := by dsimp only [q]; linarith [qK_cast_ge_two (K:=K)]
  have hQ : 2 ≤ Q := (qK_cast_ge_two (K:=K)).trans
    (by dsimp only [Q,size]; simpa only [pow_one] using pow_le_pow_right₀ hq hi.natDegree_pos)
  have hQ0 : 0 < Q := by linarith
  have hu0 : 0 ≤ u := inv_nonneg.mpr hQ0.le
  have hu1 : u < 1 := (inv_lt_one₀ hQ0).mpr (by linarith)
  have he (J : ℕ) : (∑ e ∈ range (J+1), ch2LocalTerm h P q⁻¹ e) =
      1+c*u*∑ e ∈ range J, u^e := by
    induction J with
    | zero => simp [ch2LocalTerm]
    | succ J ih =>
      rw [sum_range_succ,ih,sum_range_succ,ch2LocalTerm,ite_eq_right (by omega : J+1≠0),
        inv_pow]
      change 1+c*u*(∑ e ∈ range J,u^e)+u^(J+1)*c=
        1+c*u*((∑ e ∈ range J,u^e)+u^J)
      rw [pow_succ]
      ring
  have hL : 1 + c*u*(1-u)⁻¹ = sigma Q (P ∣ h) := by
    have hQ1 : Q-1 ≠ 0 := by linarith
    have hu : 1-u ≠ 0 := by linarith
    dsimp only [c,u]
    change 1+(if P∣h then 1 else -1/(Q-1))*Q⁻¹*(1-Q⁻¹)⁻¹=_
    rw [sigma]
    by_cases hp : P ∣ h
    · rw [ite_eq_left hp, ite_eq_left hp]
      field_simp
      ring
    · rw [ite_eq_right hp, ite_eq_right hp]
      field_simp
      ring
  rw [←hL]
  exact (tendsto_const_nhds.add
    (tendsto_const_nhds.mul (hasSum_geometric_of_lt_one hu0 hu1).tendsto_sum_nat)).congr
      (fun J => (he J).symm)

theorem ch2_box_prefix_limit (h : K[X]) (d : ℕ) :
    Tendsto (fun J => ∑ F ∈ ch2ExponentBox (movingPrimePrefix K d) J,
      ch2PolyEuler h F (qK K:ℝ)⁻¹) atTop (𝓝 (movingPrefixProduct d h)) := by
  let S := movingPrimePrefix K d
  have hm : ∀ P ∈ S,P.Monic := fun P hp => (mem_movingPrimePrefix.mp hp).1
  have hi : ∀ P ∈ S,Irreducible P := fun P hp => (mem_movingPrimePrefix.mp hp).2.1
  have eq : (fun J => ∑ F ∈ ch2ExponentBox S J, ch2PolyEuler h F (qK K:ℝ)⁻¹) =
      (fun J => ∏ P ∈ S, ∑ e ∈ range (J+1), ch2LocalTerm h P (qK K:ℝ)⁻¹ e) :=
    funext fun J => ch2_box_eval h hm hi J _
  change Tendsto (fun J => ∑ F ∈ ch2ExponentBox S J, ch2PolyEuler h F (qK K:ℝ)⁻¹)
    atTop (𝓝 (∏ P ∈ S, sigma (size P) (P∣h)))
  rw [eq]
  have H (U : Finset K[X]) (hU : ∀ P ∈ U, Irreducible P) :
      Tendsto (fun J => ∏ P ∈ U, ∑ e ∈ range (J+1), ch2LocalTerm h P (qK K:ℝ)⁻¹ e)
        atTop (𝓝 (∏ P ∈ U, sigma (size P) (P∣h))) := by
    induction U using Finset.induction_on with
    | empty => simp only [prod_empty]; exact tendsto_const_nhds
    | @insert P U hp ih =>
      have hP := hU P (mem_insert_self ..)
      have hU' : ∀ Q ∈ U, Irreducible Q := fun Q hQ => hU Q (mem_insert_of_mem hQ)
      simp_rw [prod_insert hp]
      exact (ch2_local_tendsto h P hP).mul (ih hU')
  exact H S hi

private theorem ch2_box_tail_bound {h : K[X]} (hh : h ≠ 0) {n : ℕ}
    (hn : n ≠ 0) (hn_h : h.natDegree ≤ n) {d J : ℕ} (hd : n ≤ d) (hJ : n ≤ J) :
    |(∑ F ∈ ch2ExponentBox (movingPrimePrefix K d) J, ch2PolyEuler h F (qK K:ℝ)⁻¹) -
      (∑ i ∈ range (n+1), ch2Cum h i)| ≤
      Real.exp (ch2EulerConst K*(n:ℝ)^((1:ℝ)/4))/(ch2EulerR K)^(n+1) := by
  let q : ℝ := qK K
  let R := ch2EulerR K
  let t := ch2EulerT K
  let B := ch2ExponentBox (movingPrimePrefix K d) J
  let A := monicDegLeFinsetK K n
  have hR1 := ch2_eulerR_pos (K:=K)
  have hR : 0 < R := zero_lt_one.trans hR1
  have ha : A ⊆ B := ch2_degree_le_box hd hJ
  have he : (∑ F ∈ B, ch2PolyEuler h F q⁻¹) -
      (∑ i ∈ range (n+1), ch2Cum h i) = ∑ F ∈ B\A,ch2PolyEuler h F q⁻¹ := by
    simp_rw [ch2_cum_euler]
    rw [ch2_monic_layer_sums]
    change (∑ F ∈ B,ch2PolyEuler h F q⁻¹)-(∑ F ∈ A,ch2PolyEuler h F q⁻¹) = _
    rw [←sum_sdiff ha,add_sub_cancel_right]
  rw [he]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ F ∈ B\A, |ch2PolyEuler h F t|/R^(n+1) := by
      refine sum_le_sum fun F hf => ?_
      obtain ⟨hb,hna⟩ := mem_sdiff.mp hf
      have fm : F.Monic := ch2_box_monic (fun P hP => (mem_movingPrimePrefix.mp hP).1) hb
      have hd' : n+1 ≤ F.natDegree := by
        apply Nat.lt_iff_add_one_le.mp
        by_contra! he'
        exact hna (mem_monicDegLeFinsetK.mpr ⟨fm,he'⟩)
      apply (le_div_iff₀ (pow_pos hR _)).mpr
      calc
        _ ≤ |ch2PolyEuler h F q⁻¹| *R^F.natDegree :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1.le hd') (abs_nonneg _)
        _ = _ := by
          rw [←abs_of_pos (pow_pos hR F.natDegree),←abs_mul,ch2PolyEuler,ch2PolyEuler]
          congr 1
          dsimp only [t,ch2EulerT]
          rw [div_eq_mul_inv,mul_pow]
          ring
    _ = (∑ F ∈ B\A, |ch2PolyEuler h F t|)/R^(n+1) := by rw [sum_div]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hR.le _)
      exact (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => abs_nonneg _)).trans
        (ch2_box_euler_mass hh hn hn_h d J)

theorem ch2_euler_value_tail {h : K[X]} (hh : h ≠ 0)
    (hadm : qK K = 2 → X*(X+1) ∣ h) {n : ℕ} (hn : n ≠ 0) (hn_h : h.natDegree ≤ n) :
    |movingSingular h - ∑ i ∈ range (n+1), ch2Cum h i| ≤
      Real.exp (ch2EulerConst K*(n:ℝ)^((1:ℝ)/4))/(ch2EulerR K)^(n+1) := by
  let f d := movingPrefixProduct d h
  let s := ∑ i ∈ range (n+1), ch2Cum h i
  let B := Real.exp (ch2EulerConst K*(n:ℝ)^((1:ℝ)/4))/(ch2EulerR K)^(n+1)
  have hi (d : ℕ) (hd : n ≤ d) : |f d - s| ≤ B := by
    have hL := ((ch2_box_prefix_limit h d).sub (tendsto_const_nhds (x:=s))).abs
    apply le_of_tendsto hL
    filter_upwards [eventually_ge_atTop n] with J hJ
    exact ch2_box_tail_bound hh hn hn_h hd hJ
  apply le_of_tendsto (((movingPrefixProduct_tendsto hh hadm).sub (tendsto_const_nhds (x:=s))).abs)
  filter_upwards [eventually_ge_atTop n] with d hd
  exact hi d hd

theorem ch2_actual_singular_explicit {x : ℝ} (hx : 12 ≤ x) {n : ℕ} (hn : 0 < n)
    {h : K[X]} (hh : h ≠ 0) (hd : h.degree < n)
    (hadm : qK K = 2 → X*(X+1) ∣ h) :
    let k := ch2SmoothCut x n
    let R := ch2EulerR K
    let U := Real.exp (ch2EulerConst K*(n:ℝ)^((1:ℝ)/4))
    |movingGatedBracket n h (movingSmoothDivisor n (s86SmoothDegreeWeight x n)) movingLambda /
      (qK K:ℝ)^n - movingSingular h| ≤
      ((k:ℝ)+1) * ((n:ℝ)/2) * (qK K:ℝ)^k *
        ((3*(k:ℝ)+2) * (Real.sqrt (qK K))^n + h.natDegree) / (qK K:ℝ)^n +
      (((n:ℝ)/2+1)*U) / R^(n/3) + U/R^(n+1) := by
  dsimp only
  have hn_h : h.natDegree ≤ n := by
    have hd' := hd
    rw [degree_eq_natDegree hh,Nat.cast_withBot] at hd'
    exact (WithBot.coe_lt_coe.mp hd').le
  have hR := ch2_eulerR_pos (K:=K)
  have H1 := ch2_actual_to_euler hx hn hh hd hR.le
  have H2 := ch2_euler_weighted_bound hh hn.ne' hn_h
  have H3 := ch2_euler_value_tail hh hadm hn.ne' hn_h
  rw [abs_sub_comm] at H3
  exact (abs_sub_le _ (∑ i ∈ range (n+1), ch2Cum h i) _).trans
    (add_le_add (H1.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left H2 (by positivity))
        (pow_nonneg (zero_lt_one.trans hR).le _)))) H3)

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.ch2_euler_weighted_bound
#print axioms SuperPolyChar2.Part63.ch2_box_prefix_limit
#print axioms SuperPolyChar2.Part63.ch2_euler_value_tail
#print axioms SuperPolyChar2.Part63.ch2_actual_singular_explicit

namespace SuperPolyChar2.Part63

open Polynomial Char2Chowla.Part27a1
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Explicit exponential remainder from the true AP rows. This leaves
only the Euler norm/evaluation, not an assumed AP error, in Ch2. -/
theorem ch2_ap_explicit_rate {x : ℝ} (hx : 12 ≤ x) {n : ℕ} (hn : 0 < n)
    {h : K[X]} (hh : h ≠ 0) (hd : h.degree < n) :
    let k := ch2SmoothCut x n
    ((k:ℝ)+1) * ((n:ℝ)/2) * (qK K:ℝ)^k *
      ((3*(k:ℝ)+2) * (Real.sqrt (qK K))^n + h.natDegree) / (qK K:ℝ)^n ≤
      4*((n:ℝ)+1)^3 * ((qK K:ℝ)^(-1/x))^n := by
  let k := ch2SmoothCut x n
  let q : ℝ := qK K
  let B := Real.sqrt q
  have hq : 0 < q := qK_cast_pos (K:=K)
  have hq₁ : 1 ≤ q := by linarith [qK_cast_ge_two (K:=K)]
  have hB : 1 ≤ B := Real.one_le_sqrt.mpr hq₁
  have hBx : (1:ℝ) ≤ B^n := one_le_pow₀ hB
  have hhn : h.natDegree ≤ n := by
    rw [degree_eq_natDegree hh, Nat.cast_withBot] at hd
    exact le_of_lt (WithBot.coe_lt_coe.mp hd)
  have hhn' : (h.natDegree:ℝ) ≤ n := by exact_mod_cast hhn
  have hk : k ≤ n := by have H := (ch2_smooth_cut_spec hx hn).1; dsimp only [k]; omega
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
  have hkfloor : (k:ℝ) ≤ (1/2-1/x)*(n:ℝ) :=
    Nat.floor_le (mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < x)).mpr
      (by linarith))) (Nat.cast_nonneg _))
  have hdecay : q^k * B^n / q^n ≤ (q^(-1/x))^n := by
    calc
      _ ≤ q^((1/2-1/x)*(n:ℝ)) * B^n / q^n := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← Real.rpow_natCast q k]
        exact Real.rpow_le_rpow_of_exponent_le hq₁ hkfloor
      _ = q^(((1/2-1/x)*(n:ℝ)) + (1/2)*(n:ℝ) - n) := by
        rw [Real.rpow_sub hq, Real.rpow_natCast, Real.rpow_add hq]
        simp only [Real.rpow_mul_natCast hq.le]
        rw [← Real.sqrt_eq_rpow]
      _ = _ := by
        rw [← Real.rpow_mul_natCast hq.le]
        congr 1
        ring
  have hterm : (3*(k:ℝ)+2)*B^n + h.natDegree ≤ 4*((n:ℝ)+1)*B^n := by
    have hhq : (h.natDegree:ℝ) ≤ (n:ℝ)*B^n :=
      hhn'.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hBx)
    calc
      _ ≤ (3*(n:ℝ)+2)*B^n + (n:ℝ)*B^n := add_le_add
        (mul_le_mul_of_nonneg_right (by linarith only [hk']) (by positivity)) hhq
      _ ≤ _ := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by positivity)
  change ((k:ℝ)+1) * ((n:ℝ)/2) * q^k * ((3*(k:ℝ)+2) * B^n + h.natDegree) / q^n ≤ _
  calc
    _ ≤ ((n:ℝ)+1) * ((n:ℝ)+1) * q^k * (4*((n:ℝ)+1)*B^n) / q^n := by
      gcongr
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    _ = 4*((n:ℝ)+1)^3 * (q^k * B^n / q^n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdecay (by positivity)

omit [CharP K 2] in
theorem ch2_ap_rate_lt_one {x : ℝ} (hx : 12 ≤ x) : (qK K:ℝ)^(-1/x) < 1 := by
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · exact_mod_cast (Fintype.one_lt_card (α:=K))
  · exact div_neg_of_neg_of_pos (by norm_num) (by linarith only [hx])

end
end SuperPolyChar2.Part63

#print axioms SuperPolyChar2.Part63.ch2_ap_explicit_rate
#print axioms SuperPolyChar2.Part63.ch2_ap_rate_lt_one


namespace SuperPolyChar2.Part63
open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part36b1b Part46f Part46h1 EulerRelative
open scoped Classical Topology
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option maxHeartbeats 650000

private theorem ch2_euler_exp_absorption :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (ch2EulerConst K*(n:ℝ)^((1:ℝ)/4)) ≤
        (ch2EulerR K^((1:ℝ)/8))^n := by
  let R := ch2EulerR K
  let C := ch2EulerConst K
  let L := Real.log R/8
  have hR := ch2_eulerR_pos (K:=K)
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hR1 : 0 < R-1 := sub_pos.mpr hR
  have hT : 0 < 1-ch2EulerT K := sub_pos.mpr (ch2_eulerT_bounds (K:=K)).2
  have hL : 0 < L := div_pos (Real.log_pos hR) (by norm_num)
  have hC : 0 ≤ C := by dsimp only [C,ch2EulerConst]; positivity
  filter_upwards [eventually_ge_atTop (max 1 ⌈(C/L)^2⌉₊)] with n hn
  have hN : 1 ≤ n := (le_max_left ..).trans hn
  have hN' : (1:ℝ) ≤ n := by exact_mod_cast hN
  have hn' : (C/L)^2 ≤ n := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right 1 ⌈(C/L)^2⌉₊).trans hn)
  have hs : C/L ≤ Real.sqrt n := (Real.le_sqrt (div_nonneg hC hL.le) (Nat.cast_nonneg _)).mpr hn'
  have hC' : C ≤ L*Real.sqrt n := by
    rw [mul_comm L]
    exact (div_le_iff₀ hL).mp hs
  have hex : C*(n:ℝ)^((1:ℝ)/4) ≤ (n:ℝ)*(Real.log R/8) := by
    calc
      _ ≤ C*Real.sqrt n := by
        rw [Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN' (by norm_num)) hC
      _ ≤ (L*Real.sqrt n)*Real.sqrt n :=
        mul_le_mul_of_nonneg_right hC' (Real.sqrt_nonneg _)
      _ = _ := by
        rw [mul_assoc,←sq,Real.sq_sqrt (Nat.cast_nonneg _),mul_comm]
  change Real.exp (C*(n:ℝ)^((1:ℝ)/4)) ≤ (R^((1:ℝ)/8))^n
  rw [←Real.rpow_mul_natCast hR0.le,Real.rpow_def_of_pos hR0]
  apply Real.exp_le_exp.mpr
  convert hex using 1
  ring

private theorem ch2_euler_both_tails :
    ∀ᶠ n : ℕ in atTop,
      (((n:ℝ)/2+1)*Real.exp (ch2EulerConst K*(n:ℝ)^((1:ℝ)/4))) /
          ch2EulerR K^(n/3) +
      Real.exp (ch2EulerConst K*(n:ℝ)^((1:ℝ)/4)) / ch2EulerR K^(n+1) ≤
      ((n:ℝ)+2) * (ch2EulerR K^((-(1:ℝ))/8))^n := by
  let R := ch2EulerR K
  have hR := ch2_eulerR_pos (K:=K)
  have hR0 : 0 < R := zero_lt_one.trans hR
  filter_upwards [eventually_ge_atTop 12,ch2_euler_exp_absorption (K:=K)] with n hn hU
  let B := (R^((1:ℝ)/8))^n
  let v := (R^((-(1:ℝ))/8))^n
  let T := Real.exp (ch2EulerConst K*(n:ℝ)^((1:ℝ)/4))
  have hn3 : 4*(n/3) ≥ n := by omega
  have hRexp : (R^((1:ℝ)/4))^n ≤ R^(n/3) := by
    rw [←Real.rpow_mul_natCast hR0.le,←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hR.le
    have h : (n:ℝ) ≤ 4*((n/3:ℕ):ℝ) := by exact_mod_cast hn3
    linarith
  have hf : B / (R^((1:ℝ)/4))^n = v := by
    dsimp only [B,v]
    rw [←div_pow,←Real.rpow_sub hR0]
    congr 2
    ring
  have hratio : T/R^(n/3) ≤ v := by
    apply (div_le_div_of_nonneg_right hU (pow_nonneg hR0.le _)).trans
    rw [←hf]
    exact div_le_div_of_nonneg_left (pow_nonneg (Real.rpow_nonneg hR0.le _) _)
      (pow_pos (Real.rpow_pos_of_pos hR0 _) _) hRexp
  have hratio' : T/R^(n+1) ≤ v := hratio.trans' (div_le_div_of_nonneg_left
      (Real.exp_nonneg _) (pow_pos hR0 _) (pow_le_pow_right₀ hR.le (by omega)))
  change (((n:ℝ)/2+1)*T)/R^(n/3) + T/R^(n+1) ≤ ((n:ℝ)+2)*v
  rw [mul_div_assoc]
  refine (add_le_add (mul_le_mul_of_nonneg_left hratio (by positivity)) hratio').trans ?_
  have hv : 0 ≤ v := pow_nonneg (Real.rpow_nonneg hR0.le _) _
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hv]

/-- The Ch2 smoothed-divisor replacement is completely uniform
in the admissible moving shift; no further Euler/progression hypotheses. -/
theorem ch2_actual_singular_uniform {x δ : ℝ} (hx : 12 ≤ x) (hδ : 0 < δ) :
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ h : K[X], h ≠ 0 → h.degree < n →
      (qK K = 2 → X*(X+1)∣h) →
      |movingGatedBracket n h (movingSmoothDivisor n (s86SmoothDegreeWeight x n)) movingLambda /
        (qK K:ℝ)^n - movingSingular h| ≤ δ := by
  let a := (qK K:ℝ)^(-1/x)
  let b := ch2EulerR K^((-(1:ℝ))/8)
  have hb0 : 0 ≤ b := Real.rpow_nonneg (zero_lt_one.trans (ch2_eulerR_pos (K:=K))).le _
  have hb1 : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (ch2_eulerR_pos (K:=K)) (by norm_num)
  have ha0 : 0 ≤ a := Real.rpow_nonneg (qK_cast_pos (K:=K)).le _
  have ha1 : a < 1 := ch2_ap_rate_lt_one hx
  have A0 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (k:=3)
    (r:=a) (by rwa [abs_of_nonneg ha0])).const_mul 32
  have A : Tendsto (fun n : ℕ => (32:ℝ)*(n:ℝ)^3*a^n) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_assoc] using A0
  have B0 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (k:=1)
    (r:=b) (by rwa [abs_of_nonneg hb0])).const_mul 3
  have B : Tendsto (fun n : ℕ => (3:ℝ)*(n:ℝ)*b^n) atTop (𝓝 0) := by
    simpa only [pow_one,mul_zero,mul_assoc] using B0
  have AB : Tendsto (fun n : ℕ => (32:ℝ)*(n:ℝ)^3*a^n + (3:ℝ)*(n:ℝ)*b^n) atTop (𝓝 0) := by
    simpa only [zero_add] using A.add B
  have H : ∀ᶠ n : ℕ in atTop,
      (32:ℝ)*(n:ℝ)^3*a^n + (3:ℝ)*(n:ℝ)*b^n < δ := AB.eventually (gt_mem_nhds hδ)
  have H' : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧
      ((n:ℝ)/2+1)*Real.exp (ch2EulerConst K*(n:ℝ)^((1:ℝ)/4))/ch2EulerR K^(n/3) +
      Real.exp (ch2EulerConst K*(n:ℝ)^((1:ℝ)/4))/ch2EulerR K^(n+1) ≤ ((n:ℝ)+2)*b^n ∧
      (32:ℝ)*(n:ℝ)^3*a^n + (3:ℝ)*(n:ℝ)*b^n < δ :=
    (eventually_ge_atTop 1).and ((ch2_euler_both_tails (K:=K)).and H)
  obtain ⟨N,hN⟩ := eventually_atTop.mp H'
  refine ⟨N,fun n hn h hh hd hadm => ?_⟩
  obtain ⟨hn1,hbnd,hsmall⟩ := hN n hn
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn1
  refine (ch2_actual_singular_explicit hx hn1 hh hd hadm).trans ?_
  rw [add_assoc]
  refine (add_le_add (ch2_ap_explicit_rate hx hn1 hh hd) le_rfl).trans ?_
  refine ((add_le_add le_rfl hbnd).trans ?_).trans hsmall.le
  have hn1' : (n:ℝ)+1 ≤ 2*(n:ℝ) := by linarith
  have hna : (4:ℝ)*((n:ℝ)+1)^3*a^n ≤ (32:ℝ)*(n:ℝ)^3*a^n := by
    have ht := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1) hn1' 3
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num))
      (pow_nonneg ha0 _)).trans_eq (by ring)
  have hnb : ((n:ℝ)+2)*b^n ≤ (3:ℝ)*(n:ℝ)*b^n :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hb0 _)
  exact add_le_add hna hnb


/-- The Ch2 end-point in the moving-twin assembly's relative
normalization. Both the singular factor and the prime AP are actual. -/
theorem ch2_actual_singular_relative_uniform {x : ℝ} (hx : 12 ≤ x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
      dist (movingGatedBracket n h (movingSmoothDivisor n (s86SmoothDegreeWeight x n)) movingLambda /
        ((qK K:ℝ)^n * movingSingular h)) 1 < ε := by
  intro ε hε
  obtain ⟨N,hN⟩ := ch2_actual_singular_uniform (K:=K) (x:=x)
    (δ:=ε/18) hx (by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn h hadm
  obtain ⟨hh,hd,ha⟩ := hadm
  let S := movingSingular h
  let qn := (qK K:ℝ)^n
  let A := movingGatedBracket n h (movingSmoothDivisor n (s86SmoothDegreeWeight x n)) movingLambda
  have hS := movingSingular_ge_ninth ha
  have hS0 : 0 < S := lt_of_lt_of_le (by norm_num) hS
  have hq : 0 < qn := pow_pos (qK_cast_pos (K:=K)) n
  have H := hN n hn h hh hd ha
  change dist (A/(qn*S)) 1 < ε
  rw [Real.dist_eq, show A/(qn*S)-1 = (A/qn-S)/S by
    field_simp[hS0.ne',hq.ne'], abs_div,abs_of_pos hS0]
  apply (div_lt_iff₀ hS0).mpr
  exact H.trans_lt (lt_of_lt_of_le (by linarith)
    (mul_le_mul_of_nonneg_left hS hε.le))

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.ch2_actual_singular_uniform

#print axioms SuperPolyChar2.Part63.ch2_actual_singular_relative_uniform
