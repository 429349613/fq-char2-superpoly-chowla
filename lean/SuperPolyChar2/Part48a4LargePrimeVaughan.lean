import SuperPolyChar2.Part48a3VaughanBlocks
import SuperPolyChar2.Part48c2SquareCharacters

/-! # Large prime character branch with one fixed auxiliary character -/

namespace SuperPolyChar2.Part48a

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part36b1b Part47e Part47j Part47k Part47c Part48b
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

omit [CharP K 2] in
private theorem mixed_nonprincipal {D : ℕ} (i : PrimeRows K D) {m : K[X]}
    (hm : m.Monic) (hd : m.natDegree<D) (ψ : PolynomialCharacter m) :
    ¬(productCharacter (primeRow i).2 ψ).IsPrincipal := by
  let P := (primeRow i).1
  have hi : Irreducible P := (mem_monicIrredFinsetK_iff.mp i.1.2).2.1
  have hp : IsCoprime P m := hi.coprime_iff_not_dvd.mpr (fun H =>
    (not_le_of_gt hd) ((primeRow_degree i) ▸ natDegree_le_of_dvd H hm.ne_zero))
  have hn := primeRow_nonprincipal i
  unfold PolynomialCharacter.IsPrincipal at hn
  push Not at hn
  obtain ⟨x,hx,hχ⟩ := hn
  obtain ⟨a,b,hbez⟩ := hp
  let w := 1 + m*b*(x-1)
  have hxper : P ∣ w-x := ⟨-a*(x-1),by dsimp only [w]; linear_combination (x-1)*hbez⟩
  have hmper : m ∣ w-1 := ⟨b*(x-1),by dsimp only [w];ring⟩
  have χeq := (primeRow i).2.periodic w x hxper
  have ψeq := ψ.periodic w 1 hmper
  rw [map_one] at ψeq
  have unit {l : K[X]} (θ : PolynomialCharacter l) (hw : θ.value w≠0) : IsCoprime w l := by
    by_contra hn
    have H := θ.norm_eq w
    rw [ite_eq_right hn,norm_eq_zero] at H
    exact hw H
  have χunit : (primeRow i).2.value x ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [(primeRow i).2.norm_eq,ite_eq_left hx]
    norm_num
  intro claim
  have H := claim w ((unit ψ (by rw [ψeq];norm_num)).mul_right
    (unit (primeRow i).2 (by rw [χeq];exact χunit)))
  change (primeRow i).2.value w*ψ.value w=1 at H
  rw [χeq,ψeq,mul_one] at H
  exact hχ H

omit [CharP K 2] in
private theorem grouped_long_bound {m : K[X]} (ψ : PolynomialCharacter m) (N D : ℕ)
    (f : K[X]→ℤ) (hf : ∀ b : K[X], b.Monic → |(f b:ℝ)| ≤ 2*((monicDivisorsK b).card:ℝ)) :
    let T := (range (N+1)).filter (fun A => N/4<A ∧ N/4<N-A)
    let χ := fun i : PrimeRows K D => productCharacter (primeRow i).2 ψ
    (∑ i, ‖∑ A ∈ T, weightedCoeff (χ i) muK A * weightedCoeff (χ i) f (N-A)‖ /
      residueUnitCount (primeRow i).1) ≤ 2*((N:ℝ)+1)^3*(qK K:ℝ)^(largeExponent N D) := by
  classical
  intro T χ
  let bound := (2*((N:ℝ)+1)^2)*(qK K:ℝ)^(largeExponent N D)
  have H (A : ℕ) (hA : A∈T) :
      (∑ i, (residueUnitCount (primeRow i).1:ℝ)⁻¹ *
        ‖weightedCoeff (χ i) muK A‖*‖weightedCoeff (χ i) f (N-A)‖) ≤ bound := by
    obtain ⟨hAN,u,v⟩ := mem_filter.mp hA
    have ha := mem_range.mp hAN
    exact prime_bilinear_layer ψ f (by omega) u v (fun b => hf _ b.2.1)
  have hcount : (T.card:ℝ) ≤ (N:ℝ)+1 := by
    have h := card_filter_le (s:=range (N+1)) (fun A => N/4<A ∧ N/4<N-A)
    rw [card_range] at h
    exact_mod_cast h
  calc
    _ ≤ ∑ i, ∑ A ∈ T, (residueUnitCount (primeRow i).1:ℝ)⁻¹ *
        ‖weightedCoeff (χ i) muK A‖*‖weightedCoeff (χ i) f (N-A)‖ := by
      apply sum_le_sum
      intro i _
      calc _ ≤ (∑ A ∈ T, ‖weightedCoeff (χ i) muK A * weightedCoeff (χ i) f (N-A)‖) /
                   residueUnitCount (primeRow i).1 :=
                  div_le_div_of_nonneg_right (norm_sum_le ..) (Nat.cast_nonneg _)
           _ = _ := by simp only [norm_mul,div_eq_mul_inv, Finset.sum_mul]; apply sum_congr rfl; intro A _;ring
    _ = _ := Finset.sum_comm
    _ ≤ ∑ _A ∈ T, bound := sum_le_sum H
    _ ≤ ((N:ℝ)+1)*bound := by
      simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hcount (by dsimp [bound]; positivity)
    _ = _ := by dsimp only [bound];ring

/-- Fixed auxiliary character; same prime family and actual cutoff for
both arithmetic functions. The principal prime character is excluded by
the indexing type, and the squared-character term is included for Liouville. -/
theorem large_prime_vaughan_bound {m : K[X]} (ψ : PolynomialCharacter m)
    (hm : m.Monic) {N D : ℕ} (hN : 0<N) (haux : m.natDegree<D)
    (hlevel : 2*(D+m.natDegree)≤N) (f : K[X]→ℤ) (hf : f=muK ∨ f=lambdaK) :
    (∑ i : PrimeRows K D, ‖weightedCoeff (productCharacter (primeRow i).2 ψ) f N‖ /
        residueUnitCount (primeRow i).1) ≤
      3*((N:ℝ)+1)^3*(qK K:ℝ)^(largeExponent N D) := by
  classical
  let U := N/4
  let T := (range (N+1)).filter (fun A => U<A ∧ U<N-A)
  let χ := fun i : PrimeRows K D => productCharacter (primeRow i).2 ψ
  let powBound := (qK K:ℝ)^(largeExponent N D)
  have hq : 1≤(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos : 1≤Fintype.card K)
  have nonneg : 0≤powBound := by dsimp [powBound];positivity
  have hU : U<N := by dsimp [U];omega
  have budget (i : PrimeRows K D) : (m*(primeRow i).1).natDegree+U+U ≤ N := by
    rw [hm.natDegree_mul (primeRow_monic i),primeRow_degree]
    dsimp [U];omega
  rcases hf with rfl | rfl
  · let g b := -(divisorCut (K:=K) muK U b)
    have he (i : PrimeRows K D) : weightedCoeff (χ i) muK N =
        ∑ A ∈ T, weightedCoeff (χ i) muK A * weightedCoeff (χ i) g (N-A) := by
      rw [mobius_bilinear_layers _ (hm.mul (primeRow_monic i)) (mixed_nonprincipal i hm haux ψ)
        hU hU (budget i)]
      apply sum_congr rfl
      intro A hA
      have := (mem_filter.mp hA).2.2
      rw [long_weights _ _ _ (by omega)]
    have hg (b : K[X]) (hb : b.Monic) : |(g b:ℝ)| ≤ 2*((monicDivisorsK b).card:ℝ) := by
      have H := divisorCut_bound hb.ne_zero (muK (K:=K)) abs_muK_le_one U
      dsimp only [g]
      rw [Int.cast_neg,abs_neg]
      have H' : |(divisorCut (K:=K) muK U b:ℝ)| ≤ ((monicDivisorsK b).card:ℝ) := by exact_mod_cast H
      linarith only [H',Nat.cast_nonneg (α:=ℝ) (monicDivisorsK b).card]
    change (∑ i, ‖weightedCoeff (χ i) muK N‖/_) ≤ _
    simp_rw [he]
    exact (grouped_long_bound ψ N D g hg).trans (by dsimp only [powBound] at nonneg; gcongr; norm_num)
  · let g b := squareIndicator b-divisorCut (K:=K) lambdaK U b
    let S (i : PrimeRows K D) := PowerSeries.coeff N (cut U (weightedSeries (χ i) muK)*squareSeries (χ i))
    have he (i : PrimeRows K D) : weightedCoeff (χ i) lambdaK N = S i +
        ∑ A ∈ T, weightedCoeff (χ i) muK A * weightedCoeff (χ i) g (N-A) := by
      rw [liouville_bilinear_layers _ (hm.mul (primeRow_monic i)) (mixed_nonprincipal i hm haux ψ)
        hU (budget i)]
      simp only [lambda_long_weights];rfl
    have hg (b : K[X]) (hb : b.Monic) : |(g b:ℝ)| ≤ 2*((monicDivisorsK b).card:ℝ) := by
      have h₁ : |squareIndicator b|≤1 := by unfold squareIndicator;split <;> norm_num
      have h₂ := divisorCut_bound hb.ne_zero (lambdaK (K:=K)) Part34.abs_lamK_le_one U
      have hτ : 0<(monicDivisorsK b).card :=
        Finset.card_pos.mpr ⟨1,(mem_monicDivisorsK hb.ne_zero).mpr ⟨monic_one,one_dvd _⟩⟩
      have h₃ := abs_sub_le (squareIndicator b) 0 (divisorCut (K:=K) lambdaK U b)
      simp only [sub_zero,zero_sub,abs_neg] at h₃
      have h₄ : |g b|≤2*((monicDivisorsK b).card:ℤ) := by dsimp only [g]; omega
      exact_mod_cast h₄
    have hsquare := Part48c2.vaughan_square_term (n:=N) (u:=U) primeRow primeRow_injective
      primeRow_degree primeRow_monic (fun i => (mem_monicIrredFinsetK_iff.mp i.1.2).2.1.squarefree)
      primeRow_primitive (by dsimp [U];omega) (by omega) ψ χ (fun _ _ => rfl)
    have hl := grouped_long_bound ψ N D g hg
    change (∑ i, ‖weightedCoeff (χ i) lambdaK N‖/_)≤_
    simp_rw [he]
    calc
      _ ≤ (∑ i, ‖S i‖/(residueUnitCount (primeRow i).1:ℝ)) +
          ∑ i, ‖∑ A ∈ T, weightedCoeff (χ i) muK A * weightedCoeff (χ i) g (N-A)‖ /
            residueUnitCount (primeRow i).1 := by
        rw [←sum_add_distrib]
        apply sum_le_sum;intro i _
        rw [←add_div]
        exact div_le_div_of_nonneg_right (norm_add_le ..) (by positivity)
      _ ≤ ((N:ℝ)+1)*(qK K:ℝ)^((13:ℝ)*N/16)+2*((N:ℝ)+1)^3*powBound := by
        exact add_le_add hsquare hl
      _ ≤ _ := by
        have exp : (13:ℝ)*N/16 ≤ largeExponent N D := by
          apply le_trans _ ((le_max_left _ _).trans (le_max_right _ _))
          linarith [Nat.cast_nonneg (α:=ℝ) N]
        have pow_le := Real.rpow_le_rpow_of_exponent_le hq exp
        have hpoly : (N:ℝ)+1 ≤ ((N:ℝ)+1)^3 :=
          by simpa only [pow_one] using pow_le_pow_right₀
              (by linarith [Nat.cast_nonneg (α:=ℝ) N] : 1 ≤ (N:ℝ)+1) (by decide : 1≤3)
        have hlast := mul_le_mul hpoly pow_le (by positivity) (by positivity)
        change _+_*powBound ≤ _*powBound
        linarith only [hlast]

end SuperPolyChar2.Part48a
