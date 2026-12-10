import SuperPolyChar2.Part46lFixedPrimeProgressions
import SuperPolyChar2.Part47i2NewtonRoots
import SuperPolyChar2.Part46h1MarkedSwap
import SuperPolyChar2.Part36b2bLiouvilleOffDiag
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Expand

/-! # Generating series for character-weighted Möbius and Liouville layers -/

namespace SuperPolyChar2.Part47j

open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open Part36b1b Part36b2b Part46f Part46h1 Part47c
open scoped Classical
attribute [local instance] fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] {m : K[X]}

omit [Fintype K] in
private theorem supp_product {F : K[X]} (hm : F.Monic) (hs : Squarefree F) :
    (∏ P ∈ irredSuppK F,P)=F := by
  classical
  have nd := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
  rw [irredSuppK,←Multiset.toFinset_eq nd]
  simpa [Finset.prod] using prod_normalizedFactors_monic hm

/-- Möbius inversion on the true monic divisors, including F=1. -/
theorem monic_divisor_mobius {F : K[X]} (hm : F.Monic) :
    ∑ D ∈ monicDivisorsK F, muK D = if F=1 then 1 else 0 := by
  classical
  let S := irredSuppK F
  let prodP := fun U : Finset K[X] => ∏ p ∈ U,p
  have stats {U : Finset K[X]} (hu : U ⊆ S) :
      (prodP U).Monic ∧ Squarefree (prodP U) ∧ irredSuppK (prodP U)=U ∧ prodP U ∣ F := by
    have hmon (p) (hp:p∈U) := monic_of_mem_irredSuppK (hu hp)
    have hprime (p) (hp:p∈U) := prime_of_mem_irredSuppK (hu hp)
    exact ⟨monic_prod_of_monic U id hmon, squarefree_of_monic_prod_primes_K U hmon hprime,
      irredSuppK_prod_monic_primes U (fun p h => ⟨hmon p h,hprime p h⟩),
      (prod_monic_primes_dvd_iff_K hmon hprime F).mpr (fun p h =>
        ((mem_irredSuppK_iff hm.ne_zero).mp (hu h)).2.2)⟩
  have setEq : (monicDivisorsK F).filter Squarefree = S.powerset.image prodP := by
    ext D
    constructor
    · intro hd
      obtain ⟨hd,hs⟩ := mem_filter.mp hd
      obtain ⟨hD,hDF⟩ := (mem_monicDivisorsK hm.ne_zero).mp hd
      refine mem_image.mpr ⟨irredSuppK D,mem_powerset.mpr ?_, supp_product hD hs⟩
      intro p hp
      obtain ⟨pm,pi,pd⟩ := (mem_irredSuppK_iff hD.ne_zero).mp hp
      exact (mem_irredSuppK_iff hm.ne_zero).mpr ⟨pm,pi,pd.trans hDF⟩
    · intro hi
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hi
      obtain ⟨hmU,hs,_,hD⟩ := stats (mem_powerset.mp hU)
      exact mem_filter.mpr ⟨(mem_monicDivisorsK hm.ne_zero).mpr ⟨hmU,hD⟩,hs⟩
  have inj : Set.InjOn prodP S.powerset := by
    intro U hU V hV eq
    exact (stats (mem_powerset.mp hU)).2.2.1.symm.trans
      ((congrArg irredSuppK eq).trans (stats (mem_powerset.mp hV)).2.2.1)
  have supp0 : S=∅ ↔ F=1 := by
    constructor
    · intro e
      have empty : normalizedFactors F = 0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro p hp
        have h : p∈S := Multiset.mem_toFinset.mpr hp
        simp [e] at h
      simpa [empty] using (prod_normalizedFactors_monic hm).symm
    · rintro rfl
      simp [S,irredSuppK]
  simp only [muK,←sum_filter]
  rw [setEq,sum_image inj]
  calc
    (∑ U ∈ S.powerset, (-1:ℤ)^(normalizedFactors (prodP U)).card) =
        ∑ U ∈ S.powerset, (-1:ℤ)^U.card := by
      apply sum_congr rfl
      intro U hU
      obtain ⟨mU,sU,e,_⟩ := stats (mem_powerset.mp hU)
      have nd := (squarefree_iff_nodup_normalizedFactors mU.ne_zero).mp sU
      have count := congrArg Finset.card e
      change (normalizedFactors (prodP U)).toFinset.card=U.card at count
      rw [Multiset.toFinset_card_of_nodup nd] at count
      rw [count]
    _ = _ := by simp only [Finset.sum_powerset_neg_one_pow_card,supp0]

noncomputable def weightedSeries (χ : PolynomialCharacter m) (f : K[X] → ℤ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => ∑ F ∈ monics K n, χ.value F * (f F:ℂ)

noncomputable def LSeries (χ : PolynomialCharacter m) : PowerSeries ℂ :=
  PowerSeries.mk χ.monicSum

noncomputable def weightedCoeff (χ : PolynomialCharacter m) (f : K[X]→ℤ) (n : ℕ) : ℂ :=
  ∑ F ∈ monics K n, χ.value F * (f F:ℂ)

@[simp] theorem coeff_weightedSeries (χ : PolynomialCharacter m) (f : K[X]→ℤ) (n : ℕ) :
    PowerSeries.coeff n (weightedSeries χ f) = weightedCoeff χ f n :=
  PowerSeries.coeff_mk ..

private theorem monicSum_eq (χ : PolynomialCharacter m) (n : ℕ) :
    χ.monicSum n = ∑ F ∈ monics K n, χ.value F := by
  rw [monics,sum_image (fun a _ b _ he => Subtype.ext he)]
  rfl

/-- Reindex one divisor layer, with no coprimality condition on the marked
factor and its cofactor. -/
private theorem factor_layer {D : K[X]} (hD : D.Monic) {n : ℕ} (dn : D.natDegree≤n)
    (v : K[X]→ℂ) :
    (∑ G ∈ monics K (n-D.natDegree), v G) =
      ∑ F ∈ monics K n, if D∣F then v (F /ₘ D) else 0 := by
  classical
  rw [←sum_filter]
  refine sum_bij (fun G _ => D*G) ?_ ?_ ?_ ?_
  · intro G hg
    obtain ⟨hm,hd⟩ := mem_monic_layer.mp hg
    exact mem_filter.mpr ⟨mem_monic_layer.mpr ⟨hD.mul hm,by rw [hD.natDegree_mul hm,hd];omega⟩,
      dvd_mul_right ..⟩
  · intro G _ H _ he; exact mul_left_cancel₀ hD.ne_zero he
  · intro F hf
    obtain ⟨hF,G,rfl⟩ := mem_filter.mp hf
    obtain ⟨hm,hd⟩ := mem_monic_layer.mp hF
    have hG := Monic.of_mul_monic_left hD hm
    exact ⟨G,mem_monic_layer.mpr ⟨hG,by rw [hD.natDegree_mul hG] at hd;omega⟩,rfl⟩
  · intro G _; rw [mul_divByMonic_cancel_left _ hD]

private noncomputable def seriesOf (u : K[X] → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => ∑ F ∈ monics K n, u F

private theorem convolution_layer (u v : K[X] → ℂ) (n : ℕ) :
    PowerSeries.coeff n (seriesOf u * seriesOf v) =
      ∑ F ∈ monics K n, ∑ D ∈ monicDivisorsK F, u D * v (F /ₘ D) := by
  classical
  rw [PowerSeries.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [seriesOf,PowerSeries.coeff_mk]
  let W (D : K[X]) := ∑ F ∈ monics K n, if D ∣ F then u D * v (F /ₘ D) else 0
  have hdeg (D) (hd : D ∈ monicDegLeFinsetK K n) :
      D.natDegree ∈ range (n+1) := mem_range.mpr (by have := (mem_monicDegLeFinsetK.mp hd).2; omega)
  calc
    _ = ∑ j ∈ range (n+1), ∑ D ∈ (monicDegLeFinsetK K n).filter (fun D => D.natDegree=j), W D := by
      apply sum_congr rfl
      intro j hj
      have he : (monicDegLeFinsetK K n).filter (fun D => D.natDegree=j) = monics K j := by
        ext D; simp only [mem_filter,mem_monicDegLeFinsetK,mem_monic_layer]
        have := mem_range.mp hj
        constructor <;> rintro ⟨h,e⟩
        · exact ⟨h.1,e⟩
        · exact ⟨⟨h,by omega⟩,e⟩
      rw [he,sum_mul]
      apply sum_congr rfl
      intro D hD
      obtain ⟨hm,hd⟩ := mem_monic_layer.mp hD
      have H := factor_layer hm (show D.natDegree≤n by have := mem_range.mp hj; omega)
        (fun G => u D * v G)
      rw [hd,←mul_sum] at H
      exact H
    _ = ∑ D ∈ monicDegLeFinsetK K n, W D := sum_fiberwise_of_maps_to hdeg W
    _ = _ := by
      dsimp only [W]
      rw [sum_comm]
      apply sum_congr rfl
      intro F hF
      rw [←sum_filter]
      congr 1
      unfold monicDivisorsK
      rw [(mem_monic_layer.mp hF).2]

/-- Formal Euler inversion of the character series. This includes the
principal character and polynomial moduli with repeated factors. -/
theorem mobius_series_mul_L (χ : PolynomialCharacter m) :
    weightedSeries χ muK * LSeries χ = 1 := by
  classical
  have L : LSeries χ = seriesOf (fun p => χ.value p) := by
    apply PowerSeries.ext
    simp only [LSeries,seriesOf,PowerSeries.coeff_mk,monicSum_eq]
    intro _; trivial
  rw [L]
  apply PowerSeries.ext
  intro n
  change PowerSeries.coeff n (seriesOf (fun p => χ.value p*(muK p:ℂ)) * seriesOf (fun p => χ.value p)) = _
  rw [convolution_layer,PowerSeries.coeff_one]
  calc
    _ = ∑ F ∈ monics K n, if F=1 then (1:ℂ) else 0 := by
      apply sum_congr rfl
      intro F hf
      obtain ⟨hm,hd⟩ := mem_monic_layer.mp hf
      have eq (D) (hD : D∈monicDivisorsK F) :
          χ.value D*(muK D:ℂ)*χ.value (F /ₘ D)=χ.value F*(muK D:ℂ) := by
        obtain ⟨hDM,G,hG⟩ := (mem_monicDivisorsK hm.ne_zero).mp hD
        rw [hG,mul_divByMonic_cancel_left _ hDM,map_mul]; ring
      rw [sum_congr rfl eq, ←mul_sum, ←Int.cast_sum, monic_divisor_mobius hm]
      split_ifs with h <;> simp [h]
    _ = _ := by simp [mem_monic_layer,eq_comm]

/-- Only the nonprincipal L series is identified here with the finite
Dirichlet polynomial. Its monic coefficient at every degree is unchanged. -/
theorem LSeries_eq_lPolynomial (χ : PolynomialCharacter m) (hm : m.Monic) (hnp : ¬χ.IsPrincipal) :
    LSeries χ = (χ.lPolynomial : PowerSeries ℂ) := by
  apply PowerSeries.ext
  intro n
  simpa only [LSeries,PowerSeries.coeff_mk,Polynomial.coeff_coe] using
    (Part47i.coeff_lPolynomial hm χ hnp n).symm

theorem mobius_series_eq_inv_lPolynomial (χ : PolynomialCharacter m) (hm : m.Monic)
    (hnp : ¬χ.IsPrincipal) :
    weightedSeries χ muK = (χ.lPolynomial : PowerSeries ℂ)⁻¹ := by
  have hL := mobius_series_mul_L χ
  rw [LSeries_eq_lPolynomial χ hm hnp] at hL
  let P : PowerSeries ℂ := χ.lPolynomial
  have hc : PowerSeries.constantCoeff P ≠ 0 := by
    change χ.lPolynomial.coeff 0 ≠ 0
    rw [Part47i.coeff_lPolynomial hm χ hnp,Part47i.monicSum_zero_degree]; norm_num
  have hinv := PowerSeries.inv_mul_cancel P hc
  change weightedSeries χ muK * P=1 at hL
  calc _ = (weightedSeries χ muK*P)*P⁻¹ := by rw [mul_assoc,mul_comm P,hinv,mul_one]
       _ = _ := by rw [hL,one_mul]

/-- The exact even-degree convolution for Liouville twists, before any
norm estimates. No restriction is placed on either χ or its square. -/
theorem liouville_convolution [CharP K 2] (χ : PolynomialCharacter m) (n : ℕ) :
    weightedCoeff χ lambdaK n =
      ∑ j ∈ range (n/2+1), (Part46l.sqChar χ).monicSum j * weightedCoeff χ muK (n-2*j) := by
  classical
  let S := monicDegLeFinsetK K (n/2)
  let row (D F : K[X]) :=
    if D^2∣F then (Part46l.sqChar χ).value D *
      (χ.value (F /ₘ D^2)*(muK (F /ₘ D^2):ℂ)) else 0
  have point (F) (hf : F ∈ monics K n) :
      χ.value F*(lambdaK F:ℂ) = ∑ D ∈ S,row D F := by
    obtain ⟨hm,hd⟩ := mem_monic_layer.mp hf
    rw [lambdaK_eq_sum_sqDiv_K (N:=n/2) (by omega),lambdaHeadK,Int.cast_sum,mul_sum]
    apply sum_congr rfl
    intro D hD
    have dm := (mem_monicDegLeFinsetK.mp hD).1
    by_cases hdiv : D^2∣F
    · obtain ⟨G,rfl⟩ := hdiv
      simp only [row,dvd_mul_right,ite_true,mul_divByMonic_cancel_left _ (dm.pow 2),map_mul,map_pow]
      change (χ.value D)^2 * χ.value G * _ = (χ.value D)^2 * (χ.value G * _)
      ring
    · simp only [row,hdiv,ite_false,Int.cast_zero,mul_zero]
  have inner (D) (hD : D ∈ S) :
      ∑ F ∈ monics K n, row D F =
        (Part46l.sqChar χ).value D * weightedCoeff χ muK (n-2*D.natDegree) := by
    obtain ⟨hm,hd⟩ := mem_monicDegLeFinsetK.mp hD
    have deg := hm.natDegree_pow (n:=2)
    have H := factor_layer (hm.pow 2) (show (D^2).natDegree≤n by rw [deg]; omega)
      (fun G => (Part46l.sqChar χ).value D*(χ.value G * (muK G:ℂ)))
    rw [deg,←mul_sum] at H
    exact H.symm
  unfold weightedCoeff
  rw [sum_congr rfl point,sum_comm,sum_congr rfl inner]
  let W (D : K[X]) := (Part46l.sqChar χ).value D * weightedCoeff χ muK (n-2*D.natDegree)
  have maps (D) (hd : D∈S) : D.natDegree∈range (n/2+1) :=
    mem_range.mpr (by have := (mem_monicDegLeFinsetK.mp hd).2; omega)
  rw [←sum_fiberwise_of_maps_to maps W]
  apply sum_congr rfl
  intro j hj
  have he : S.filter (fun D => D.natDegree=j)=monics K j := by
    ext D; simp only [S,mem_filter,mem_monicDegLeFinsetK,mem_monic_layer]
    have := mem_range.mp hj
    constructor <;> rintro ⟨h,e⟩
    · exact ⟨h.1,e⟩
    · exact ⟨⟨h,by omega⟩,e⟩
  rw [he,monicSum_eq, sum_mul]
  apply sum_congr rfl
  intro D hD
  dsimp only [W]
  rw [(mem_monic_layer.mp hD).2]
  rfl

theorem monicSum_norm_le (χ : PolynomialCharacter m) (n : ℕ) :
    ‖χ.monicSum n‖≤(qK K:ℝ)^n := by
  classical
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _F : MonicDegK K n,(1:ℝ) := sum_le_sum fun F _ => by
      rw [χ.norm_eq]; split <;> norm_num
    _ = _ := by simp [card_monicDegK]

/-- The generating-series numerator has exactly the even-degree
coefficients of the squared character, including when that character
is principal. -/
theorem liouville_series [CharP K 2] (χ : PolynomialCharacter m) :
    weightedSeries χ lambdaK =
      PowerSeries.expand 2 (by decide) (LSeries (Part46l.sqChar χ)) * weightedSeries χ muK := by
  apply PowerSeries.ext
  intro n
  rw [coeff_weightedSeries,liouville_convolution,PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_expand,LSeries,PowerSeries.coeff_mk,coeff_weightedSeries,
    ite_mul,zero_mul,←sum_filter]
  apply sum_bij (fun j _ => 2*j)
  · intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hj;omega), dvd_mul_right ..⟩
  · intro a _ b _ eq; omega
  · intro j hj
    obtain ⟨hle,k,rfl⟩ := mem_filter.mp hj
    exact ⟨k,mem_range.mpr (by have := mem_range.mp hle;omega),rfl⟩
  · intro j _; simp

/-- A uniform Möbius bound at each smaller degree costs at most one
polynomial factor in the Liouville bound. In particular this applies when
χ² is principal and its series has a pole on the critical circle. -/
theorem liouville_of_mobius_bounds [CharP K 2] (χ : PolynomialCharacter m) (n : ℕ) (E : ℝ)
    (H : ∀ k≤n, ‖weightedCoeff χ muK k‖≤ (qK K:ℝ)^((k:ℝ)/2+E)) :
    ‖weightedCoeff χ lambdaK n‖ ≤ (n/2+1:ℕ)*(qK K:ℝ)^((n:ℝ)/2+E) := by
  classical
  rw [liouville_convolution]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _j ∈ range (n/2+1), (qK K:ℝ)^((n:ℝ)/2+E) := by
      apply sum_le_sum
      intro j hj
      have hjn : 2*j ≤ n := by have := mem_range.mp hj;omega
      rw [norm_mul]
      apply (mul_le_mul (monicSum_norm_le (Part46l.sqChar χ) j)
        (H _ (Nat.sub_le ..)) (norm_nonneg _) (by positivity)).trans_eq
      rw [←Real.rpow_natCast,←Real.rpow_add (qK_cast_pos (K:=K)), Nat.cast_sub hjn]
      push_cast
      congr 1; ring
    _ = _ := by simp [nsmul_eq_mul]

end SuperPolyChar2.Part47j
