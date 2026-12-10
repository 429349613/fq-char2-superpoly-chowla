import SuperPolyChar2.Part36b2bLiouvilleOffDiag
import SuperPolyChar2.Part34a1SquareDivisorReduction

/-! # Simultaneous truncation of shifted Liouville values on arithmetic progressions -/

namespace SuperPolyChar2.Part37

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b1 Char2Chowla.Part27b2A Char2Chowla.Part27b2C
open SuperPolyChar2.Part36b2b
open SuperPolyChar2.Part32a SuperPolyChar2.Part32c SuperPolyChar2.Part34 SuperPolyChar2.Part36b1b
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance fintypePart37eLiouvilleTransfer1 (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

/-- For an arbitrary finite tuple of primitive affine forms the densities of
the individual square tails add. Their events need no independence. -/
theorem density_lambda_product_truncation_le {A B k J : ℕ}
    (hA : 4 ≤ A) (hBA : 2*B+2 ≤ A) (b h : Fin k → K[X])
    (hbm : ∀ i, (b i).Monic) (hbB : ∀ i, (b i).natDegree ≤ B)
    (hcop : ∀ i, IsCoprime (b i) (h i)) (hdeg : ∀ i, (h i).natDegree ≤ A+B+1) :
    (((univ : Finset (MonicDegK K A)).filter (fun a =>
      (∏ i, lambdaK (b i*a.1+h i)) ≠ ∏ i, lambdaHeadK K J (b i*a.1+h i))).card : ℝ)
      / (qK K : ℝ)^A ≤ k *
      (2*((qK K : ℝ)^J)⁻¹ + 2*(qK K : ℝ)^(((A+B+1)/2 : ℕ) : ℝ)/(qK K : ℝ)^A) := by
  classical
  let bad (i : Fin k) := (univ : Finset (MonicDegK K A)).filter
    (fun a => lambdaTailK K J (b i*a.1 + h i) ≠ 0)
  have hsub : (univ.filter (fun a : MonicDegK K A =>
      (∏ i, lambdaK (b i*a.1+h i)) ≠ ∏ i, lambdaHeadK K J (b i*a.1+h i))) ⊆
      univ.biUnion bad := by
    intro a ha
    by_contra hn
    apply (Finset.mem_filter.mp ha).2
    apply Finset.prod_congr rfl
    intro i _
    have ht : lambdaTailK K J (b i*a.1+h i) = 0 := by
      by_contra hi
      exact hn (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
    exact sub_eq_zero.mp ht
  have hcount := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
  have hq := qK_cast_pos (K := K)
  calc _ ≤ ((∑ i : Fin k, (bad i).card : ℕ) : ℝ) / (qK K : ℝ)^A :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcount) (by positivity)
       _ = ∑ i : Fin k, ((bad i).card : ℝ)/(qK K : ℝ)^A := by rw [Nat.cast_sum, Finset.sum_div]
       _ ≤ ∑ _i : Fin k, (2*((qK K : ℝ)^J)⁻¹ + 2*(qK K : ℝ)^(((A+B+1)/2 : ℕ) : ℝ)/(qK K : ℝ)^A) :=
          Finset.sum_le_sum (fun i _ => density_lambdaTailK_ap_le (k₀ := J) hA hBA
            (hbm i) (hbB i) (hcop i) (hdeg i))
       _ = _ := by simp [mul_add]

/-- A normalized mean of bounded functions differs by at most twice the
relative number of inputs where they differ. -/
private theorem mean_sub_le_of_mismatch {ι : Type*} [Fintype ι]
    (f g : ι → ℤ) (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |(∑ i, (f i : ℝ)) - ∑ i, (g i : ℝ)| ≤
      2 * (((univ : Finset ι).filter (fun i => f i ≠ g i)).card : ℝ) := by
  classical
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i, |(f i : ℝ) - g i| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ i, (if f i ≠ g i then (2:ℝ) else 0) := by
         apply Finset.sum_le_sum
         intro i _
         split_ifs with h
         · have hf' : |(f i : ℝ)| ≤ 1 := by exact_mod_cast hf i
           have hg' : |(g i : ℝ)| ≤ 1 := by exact_mod_cast hg i
           exact (abs_sub _ _).trans (by linarith)
         · simp [not_ne_iff.mp h]
       _ = _ := by rw [← Finset.sum_filter]; simp [mul_comm]

/-- The actual signed k-point Liouville sum may be replaced by its square
divisor truncation with a uniform, explicit additive error. -/
theorem lambda_product_mean_truncation_le {A B k J : ℕ}
    (hA : 4 ≤ A) (hBA : 2*B+2 ≤ A) (b h : Fin k → K[X])
    (hbm : ∀ i, (b i).Monic) (hbB : ∀ i, (b i).natDegree ≤ B)
    (hcop : ∀ i, IsCoprime (b i) (h i)) (hdeg : ∀ i, (h i).natDegree ≤ A+B+1) :
    |(∑ a : MonicDegK K A, ((∏ i, lambdaK (b i*a.1+h i) : ℤ) : ℝ)) -
       ∑ a : MonicDegK K A, ((∏ i, lambdaHeadK K J (b i*a.1+h i) : ℤ) : ℝ)| /
      (qK K : ℝ)^A ≤ 2 * k *
      (2*((qK K : ℝ)^J)⁻¹ + 2*(qK K : ℝ)^(((A+B+1)/2 : ℕ) : ℝ)/(qK K : ℝ)^A) := by
  have hhead (t : K[X]) := (abs_lambdaHeadK_and_tail_le_one (K := K) J t).1
  have hlam (t : K[X]) : |lambdaK t| ≤ 1 := by
    rw [lambdaK_eq_sum_sqDiv_K (N := t.natDegree / 2) le_rfl]
    exact (abs_lambdaHeadK_and_tail_le_one (K := K) _ _).1
  have hM := mean_sub_le_of_mismatch
    (fun a : MonicDegK K A => ∏ i, lambdaK (b i*a.1+h i))
    (fun a : MonicDegK K A => ∏ i, lambdaHeadK K J (b i*a.1+h i))
    (fun a => by rw [Finset.abs_prod]; exact
      (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hlam _)).trans_eq Finset.prod_const_one)
    (fun a => by rw [Finset.abs_prod]; exact
      (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hhead _)).trans_eq Finset.prod_const_one)
  have hq := qK_cast_pos (K := K)
  apply (div_le_div_of_nonneg_right hM (by positivity : 0 ≤ (qK K : ℝ)^A)).trans
  rw [mul_div_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (density_lambda_product_truncation_le (J := J) hA hBA b h hbm hbB hcop hdeg) (by norm_num)

/-- Uniform arithmetic bound for the sum of any fixed positive divisor
moment at exponent two. It applies to an arbitrary finite set of monics. -/
theorem divisor_moment_mass_le (L : ℕ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset K[X], (∀ F ∈ S, F.Monic) →
      ∑ F ∈ S, ((monicDivisorsK F).card : ℝ)^L / (qK K : ℝ)^(2*F.natDegree) ≤ C := by
  classical
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  let q : ℝ := qK K
  have hq : 1 < q := lt_of_lt_of_le (by norm_num) (qK_cast_ge_two (K := K))
  have hq0 : 0 < q := by linarith
  let u := q ^ (-(1/2):ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos hq0 _
  have hu1 : u < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num)
  obtain ⟨C,hC,hdiv⟩ := tauK_le_const_mul_rpow (K := K)
    (ε := 1/(2*(L:ℝ))) (by positivity)
  refine ⟨C^L * (1-u)⁻¹, by positivity, ?_⟩
  intro S hm
  let w (F : K[X]) := ((monicDivisorsK F).card : ℝ)^L / q^(2*F.natDegree)
  have hw {F : K[X]} (hF : F.Monic) : w F ≤
      C^L * q ^ (-(3/2 : ℝ) * F.natDegree) := by
    have h := pow_le_pow_left₀ (by positivity) (hdiv F hF) L
    rw [mul_pow] at h
    change _ ≤ C^L * (q^(1/(2*(L:ℝ)) * (F.natDegree:ℝ)))^L at h
    rw [← Real.rpow_natCast (q^(1/(2*(L:ℝ)) * (F.natDegree:ℝ))) L,
      ← Real.rpow_mul hq0.le] at h
    have he : 1/(2*(L:ℝ)) * (F.natDegree:ℝ) * (L:ℝ) = (1/2:ℝ)*F.natDegree := by
      field_simp
    rw [he] at h
    apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ q^(2*F.natDegree))).trans_eq
    rw [mul_div_assoc, ← Real.rpow_natCast q, ← Real.rpow_sub hq0]
    push_cast
    congr 2
    ring
  let degs := S.image Polynomial.natDegree
  change ∑ F ∈ S, w F ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (t := degs) (g := Polynomial.natDegree)
      (fun F hF => Finset.mem_image_of_mem _ hF) w]
  have hj (j : ℕ) : ∑ F ∈ S.filter (fun F => F.natDegree = j), w F ≤ C^L*u^j := by
    let S' := S.filter (fun F => F.natDegree = j)
    have hsub : S' ⊆ (univ : Finset (MonicDegK K j)).image Subtype.val := by
      intro F hF
      obtain ⟨hS,he⟩ := Finset.mem_filter.mp hF
      exact Finset.mem_image.mpr ⟨⟨F,hm F hS,he⟩,Finset.mem_univ _,rfl⟩
    have hcard : (S'.card:ℝ) ≤ q^j := by
      have h' := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, card_monicDegK] at h'
      dsimp only [q]
      exact_mod_cast h'
    calc
      _ ≤ ∑ _F ∈ S', C^L * q ^ (-(3/2:ℝ) * j) := by
        apply Finset.sum_le_sum
        intro F hF
        simpa only [(Finset.mem_filter.mp hF).2] using hw (hm F (Finset.mem_filter.mp hF).1)
      _ = (S'.card:ℝ) * (C^L * q ^ (-(3/2:ℝ)*j)) := by simp
      _ ≤ q^j * (C^L * q ^ (-(3/2:ℝ)*j)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C^L * u^j := by
        dsimp only [u]
        rw [mul_left_comm, ← Real.rpow_natCast q j, ← Real.rpow_add hq0,
            ← Real.rpow_natCast (q^(-(1/2):ℝ)), ← Real.rpow_mul hq0.le]
        congr 2
        ring
  have hs := hasSum_geometric_of_norm_lt_one (show ‖u‖<1 by rwa [Real.norm_eq_abs,abs_of_pos hu])
  calc _ ≤ ∑ j ∈ degs, C^L*u^j := Finset.sum_le_sum (fun j _ => hj j)
       _ = C^L * ∑ j ∈ degs, u^j := (Finset.mul_sum _ _ _).symm
       _ ≤ C^L * (1-u)⁻¹ := by
         apply mul_le_mul_of_nonneg_left _ (by positivity)
         exact (hs.summable.sum_le_tsum degs (fun _ _ => by positivity)).trans_eq hs.tsum_eq

/-- Uniform mass of square-divisor tuples. Additional cofactor weights may
cost any fixed power of the divisor count of the common modulus. -/
theorem weighted_lcm_tuple_mass_le (k m : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset (Fin k → K[X]), (∀ d ∈ S, ∀ i, (d i).Monic) →
      ∀ w : (Fin k → K[X]) → ℝ,
      (∀ d ∈ S, w d ≤ ((monicDivisorsK (tupleLcmK d)).card : ℝ)^m) →
      ∑ d ∈ S, w d / (qK K : ℝ)^(2*(tupleLcmK d).natDegree) ≤ C := by
  classical
  obtain ⟨C,hC,hM⟩ := divisor_moment_mass_le (K := K) (k+m) (by omega)
  refine ⟨C,hC,?_⟩
  intro S hm w hw
  let mods := S.image tupleLcmK
  have hmod (D : K[X]) (hD : D ∈ mods) : D.Monic := by
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hD
    exact lcmModK_monic d
  rw [← Finset.sum_fiberwise_of_maps_to (t := mods) (g := tupleLcmK)
    (fun d hd => Finset.mem_image_of_mem _ hd) (fun d => w d / (qK K : ℝ)^(2*(tupleLcmK d).natDegree))]
  apply (Finset.sum_le_sum _).trans (hM mods hmod)
  intro D hD
  let T := S.filter (fun d => tupleLcmK d = D)
  have hsub : T ⊆ Fintype.piFinset (fun _ : Fin k => monicDivisorsK D) := by
    intro d hd
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp hd
    apply Fintype.mem_piFinset.mpr
    intro i
    apply (mem_monicDivisorsK (hmod D hD).ne_zero).mpr
    refine ⟨hm d hs i, ?_⟩
    rw [← he]
    exact dvd_lcmModK (hm d hs i)
  have hc : (T.card : ℝ) ≤ ((monicDivisorsK D).card : ℝ)^k := by
    have hn := Finset.card_le_card hsub
    rw [Fintype.card_piFinset] at hn
    simpa using (show (T.card : ℝ) ≤ ((∏ _ : Fin k, (monicDivisorsK D).card : ℕ):ℝ) by exact_mod_cast hn)
  have hq := qK_cast_pos (K := K)
  calc _ ≤ ∑ _d ∈ T, ((monicDivisorsK D).card : ℝ)^m / (qK K : ℝ)^(2*D.natDegree) := by
          apply Finset.sum_le_sum
          intro d hd
          obtain ⟨hs,he⟩ := Finset.mem_filter.mp hd
          rw [he]
          apply div_le_div_of_nonneg_right _ (by positivity)
          simpa only [he] using hw d hs
       _ = (T.card : ℝ) * (((monicDivisorsK D).card : ℝ)^m / (qK K : ℝ)^(2*D.natDegree)) := by simp
       _ ≤ ((monicDivisorsK D).card : ℝ)^k *
           (((monicDivisorsK D).card : ℝ)^m / (qK K : ℝ)^(2*D.natDegree)) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
       _ = _ := by rw [← mul_div_assoc, ← pow_add]

/-- The cofactor weight is bounded by the divisor count as soon as every
selected Euler factor is at most two. -/
theorem cofactorWeight_le_divisor_count {d J : ℕ} (hJ : 2*d ≤ qK K ^ J)
    {D : K[X]} (hD : D.Monic) :
    cofactorWeight K d J D ≤ ((monicDivisorsK D).card : ℝ) := by
  rw [card_monicDivisorsK_eq_prod hD, Nat.cast_prod]
  unfold cofactorWeight
  rw [Finset.prod_filter]
  apply Finset.prod_le_prod₀
  · intro P _
    split_ifs <;> positivity
  · intro P hP
    have hm := multK_pos_of_mem_irredSuppK hP
    split_ifs with hj
    · have hq := qK_cast_pos (K := K)
      have hle : 2*(d:ℝ) ≤ (qK K:ℝ)^P.natDegree := by
        exact_mod_cast hJ.trans (Nat.pow_le_pow_right (by have := two_le_qK (K := K); omega) hj)
      have hdiv := (div_le_one (pow_pos hq P.natDegree)).mpr hle
      push_cast
      linarith [show (1:ℝ) ≤ multK D P by exact_mod_cast hm]
    · push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (multK D P)]

/-- The weighted head sum is bounded uniformly in the truncation set,
the number of axes and the cutoff on cofactor primes. -/
theorem liouville_cofactor_lcm_mass_le (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d J : ℕ), 2*d ≤ qK K ^ J →
      ∀ S : Finset (Fin k → K[X]), (∀ t ∈ S, ∀ i, (t i).Monic) →
      ∑ t ∈ S, cofactorWeight K d J (tupleLcmK t) /
        (qK K : ℝ)^(2*(tupleLcmK t).natDegree) ≤ C := by
  obtain ⟨C,hC,hw⟩ := weighted_lcm_tuple_mass_le (K := K) k 1 hk
  refine ⟨C,hC,fun d J hj S hm => hw S hm _ (fun t _ => ?_)⟩
  rw [pow_one]
  exact cofactorWeight_le_divisor_count hj (lcmModK_monic t)

end SuperPolyChar2.Part37
