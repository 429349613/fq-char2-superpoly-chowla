import SuperPolyChar2.Part48aVaughan

/-! # Character-independent arithmetic weights in the Vaughan remainder

Reindexing the factorization by its short divisor puts a single character
value on the product. The same integer weight can therefore be tested against
every character in the subsequent mean square.
-/

namespace SuperPolyChar2.Part48a

open Finset Polynomial Char2Chowla.Part27a1 Part36b1b Part36b2b Part46f Part46h1
open Part47c Part47j
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {m : K[X]}
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

noncomputable def divisorCut (f : K[X]→ℤ) (v : ℕ) (b : K[X]) : ℤ :=
  ∑ a ∈ (monicDegLeFinsetK K v).filter (· ∣ b), f a

/-- The L-factor times the truncated series has a coefficient weighted by
the short divisors of the product, independent of the test character. -/
theorem divisor_cut_coefficient (χ : PolynomialCharacter m) (f : K[X]→ℤ) (v B : ℕ) :
    PowerSeries.coeff B (LSeries χ * cut v (weightedSeries χ f)) =
      weightedCoeff χ (divisorCut f v) B := by
  classical
  rw [mul_comm,PowerSeries.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let val (a b : K[X]) := if a ∣ b then χ.value b*(f a:ℂ) else 0
  let W (a : K[X]) := ∑ b ∈ monics K B, val a b
  let S := monicDegLeFinsetK K (min B v)
  have hdeg {a} (ha : a∈S) : a.natDegree ∈ range (B+1) :=
    mem_range.mpr (by have := (mem_monicDegLeFinsetK.mp ha).2; omega)
  have layer {a : K[X]} (ha : a.Monic) (da : a.natDegree ≤ B) :
      χ.value a*(f a:ℂ)*χ.monicSum (B-a.natDegree) = W a := by
    change _ = ∑ b ∈ monics K B, if a ∣ b then χ.value b*(f a:ℂ) else 0
    rw [←Finset.sum_filter]
    have H : χ.monicSum (B-a.natDegree) = ∑ c ∈ monics K (B-a.natDegree), χ.value c := by
      rw [monics,Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      rfl
    rw [H,Finset.mul_sum]
    refine sum_bij (fun c _ => a*c) ?_ ?_ ?_ ?_
    · intro c hc
      obtain ⟨hm,hd⟩ := mem_monic_layer.mp hc
      exact mem_filter.mpr ⟨mem_monic_layer.mpr ⟨ha.mul hm,by rw [ha.natDegree_mul hm,hd];omega⟩,
        dvd_mul_right ..⟩
    · intro c _ c' _ e; exact mul_left_cancel₀ ha.ne_zero e
    · rintro b hb
      obtain ⟨hh,c,rfl⟩ := mem_filter.mp hb
      obtain ⟨hm,hd⟩ := mem_monic_layer.mp hh
      have hc := ha.of_mul_monic_left hm
      rw [ha.natDegree_mul hc] at hd
      exact ⟨c,mem_monic_layer.mpr ⟨hc,by omega⟩,rfl⟩
    · intro c _
      rw [map_mul]; ring
  calc
    _ = ∑ j ∈ range (B+1), ∑ a ∈ S.filter (fun p => p.natDegree=j), W a := by
      apply sum_congr rfl
      intro j hj
      have hjB := mem_range.mp hj
      rw [coeff_cut]
      by_cases hcut : j≤v
      · have H : S.filter (fun p => p.natDegree=j) = monics K j := by
          ext x; simp [S,mem_monicDegLeFinsetK,mem_monic_layer]; omega
        rw [ite_eq_left hcut,coeff_weightedSeries,H,weightedCoeff,Finset.sum_mul]
        apply sum_congr rfl
        intro a ha
        obtain ⟨hm,hd⟩ := mem_monic_layer.mp ha
        simpa only [LSeries,PowerSeries.coeff_mk,hd] using layer hm (by omega)
      · have H : S.filter (fun p => p.natDegree=j) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro a ha
          have := (mem_monicDegLeFinsetK.mp ha).2
          omega
        simp [hcut,H]
    _ = ∑ a ∈ S, W a := sum_fiberwise_of_maps_to (fun _ ha => hdeg ha) W
    _ = _ := by
      dsimp only [W,val]
      rw [Finset.sum_comm,weightedCoeff]
      apply sum_congr rfl
      intro b hb
      obtain ⟨hm,hd⟩ := mem_monic_layer.mp hb
      unfold divisorCut
      rw [Int.cast_sum,Finset.mul_sum,←sum_filter]
      congr 1
      ext a
      simp only [S,mem_filter,mem_monicDegLeFinsetK]
      constructor
      · rintro ⟨⟨ham,ha⟩,hab⟩; exact ⟨⟨ham,ha.trans (min_le_right ..)⟩,hab⟩
      · rintro ⟨⟨ham,ha⟩,hab⟩
        exact ⟨⟨ham,le_min ((natDegree_le_of_dvd hab hm.ne_zero).trans_eq hd) ha⟩,hab⟩

noncomputable def squareIndicator (F : K[X]) : ℤ :=
  if ∃ G : K[X], G.Monic ∧ G^2=F then 1 else 0

theorem square_layer [CharP K 2] (χ : PolynomialCharacter m) (B : ℕ) :
    PowerSeries.coeff B (squareSeries χ) = weightedCoeff χ squareIndicator B := by
  classical
  rw [squareSeries,PowerSeries.coeff_expand,weightedCoeff]
  by_cases hb : 2∣B
  · obtain ⟨j,rfl⟩ := hb
    let S := (monics K (2*j)).filter (fun F => ∃ G:K[X], G.Monic ∧ G^2=F)
    have him : S = (monics K j).image (fun G => G^2) := by
      ext F
      constructor
      · intro h
        obtain ⟨hF,G,gm,rfl⟩ := mem_filter.mp h
        have deg := (mem_monic_layer.mp hF).2
        rw [gm.natDegree_pow] at deg
        exact mem_image.mpr ⟨G,mem_monic_layer.mpr ⟨gm,by omega⟩,rfl⟩
      · rintro he; obtain ⟨G,hG,rfl⟩ := mem_image.mp he
        obtain ⟨gm,gd⟩ := mem_monic_layer.mp hG
        exact mem_filter.mpr ⟨mem_monic_layer.mpr ⟨gm.pow _,by rw [gm.natDegree_pow,gd]⟩,G,gm,rfl⟩
    have hinj : Function.Injective (fun G:K[X] => G^2) := frobenius_inj K[X] 2
    simp only [dvd_mul_right,ite_true,Nat.mul_div_cancel_left _ (by decide : 0<2),
      LSeries,PowerSeries.coeff_mk]
    have he : (Part46l.sqChar χ).monicSum j =
        ∑ G ∈ monics K j, χ.value (G^2) := by
      rw [monics,sum_image (fun _ _ _ _ h => Subtype.ext h)]
      simp only [map_pow]
      rfl
    have imval : (∑ F ∈ S,χ.value F) = ∑ G ∈ monics K j, χ.value (G^2) := by
      rw [him,Finset.sum_image hinj.injOn]
    rw [he,←imval]
    simp only [S,sum_filter,squareIndicator,apply_ite,Int.cast_one,Int.cast_zero,mul_one,mul_zero]
  · rw [ite_eq_right hb]
    symm
    apply sum_eq_zero
    intro F hF
    have no : ¬∃ G:K[X], G.Monic ∧ G^2=F := by
      rintro ⟨G,gm,rfl⟩
      apply hb
      exact ⟨G.natDegree,((gm.natDegree_pow (n:=2)).symm.trans (mem_monic_layer.mp hF).2).symm⟩
    simp [squareIndicator,no]

theorem long_weights (χ : PolynomialCharacter m) (B v : ℕ) (hB : 0<B) :
    PowerSeries.coeff B (1-LSeries χ*cut v (weightedSeries χ muK)) =
      weightedCoeff χ (fun b => -(divisorCut muK v b)) B := by
  rw [map_sub,PowerSeries.coeff_one,ite_eq_right (by omega),zero_sub,divisor_cut_coefficient]
  simp [weightedCoeff,Finset.sum_neg_distrib]

theorem lambda_long_weights [CharP K 2] (χ : PolynomialCharacter m) (B v : ℕ) :
    PowerSeries.coeff B (squareSeries χ-LSeries χ*cut v (weightedSeries χ lambdaK)) =
      weightedCoeff χ (fun b => squareIndicator b - divisorCut lambdaK v b) B := by
  rw [map_sub,square_layer,divisor_cut_coefficient]
  simp only [weightedCoeff, Int.cast_sub,mul_sub,Finset.sum_sub_distrib]

theorem divisorCut_bound {b : K[X]} (hb : b ≠ 0) (f : K[X]→ℤ)
    (hf : ∀ a, |f a| ≤ 1) (v : ℕ) :
    |divisorCut f v b| ≤ ((monicDivisorsK b).card : ℤ) := by
  unfold divisorCut
  apply (abs_sum_le_sum_abs ..).trans
  refine (sum_le_sum (fun a _ => hf a)).trans ?_
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast Finset.card_le_card (show (monicDegLeFinsetK K v).filter (·∣b) ⊆ monicDivisorsK b from
    fun a ha => (mem_monicDivisorsK hb).mpr ⟨(mem_monicDegLeFinsetK.mp (mem_filter.mp ha).1).1,
      (mem_filter.mp ha).2⟩)

end SuperPolyChar2.Part48a
