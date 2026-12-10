import SuperPolyChar2.Part42sSquareClassWitness

/-! # Weighted truncation of the actual Liouville pair, including shared slope factors -/
namespace SuperPolyChar2.Part42s
open Finset Polynomial Char2Chowla.Part27a1 Part39a Part36b2b
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance lambdaMonics (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

private theorem lambda_bounded (f : K[X]) : |lambdaK f|≤1 := by
  rw [lambdaK_eq_sum_sqDiv_K (N := f.natDegree/2) le_rfl]
  exact (abs_lambdaHeadK_and_tail_le_one (K:=K) _ f).1

/-- Arbitrary bounded weights may include both prime-witness counts.
The tail is estimated on the original monic box, before the square-class
partition or the Frobenius fibre restriction. -/
theorem weighted_lambda_truncation {A B k J : ℕ} (hA : 4≤A) (hBA : 2*B+2≤A)
    (b h g e z : Fin k→K[X]) (hb : ∀i,b i=g i*e i) (hh : ∀i,h i=g i*z i)
    (he : ∀i,(e i).Monic) (dB : ∀i,(e i).natDegree≤B)
    (hc : ∀i, IsCoprime (e i) (z i)) (dh : ∀i,(z i).natDegree≤A+B+1)
    (W : MonicDegK K A→ℝ) {C : ℝ} (hC : 0≤C) (hW : ∀a,|W a|≤C) :
    wAvg (fun a : MonicDegK K A =>
      |W a*((∏ i, (lambdaK (b i*a.1+h i):ℝ))-
        (∏ i,(lambdaK (g i):ℝ))*∏ i,(lambdaHeadK K J (e i*a.1+z i):ℝ))|) ≤
      2*C*k*(2*((qK K:ℝ)^J)⁻¹+2*(qK K:ℝ)^(((A+B+1)/2:ℕ):ℝ)/(qK K:ℝ)^A) := by
  classical
  let P (a : MonicDegK K A) := ∏ i,lambdaK (e i*a.1+z i)
  let H (a : MonicDegK K A) := ∏ i,lambdaHeadK K J (e i*a.1+z i)
  let G := ∏ i,lambdaK (g i)
  have bP (a : MonicDegK K A) : |P a|≤1 := by
    rw [show |P a|=∏i,|lambdaK (e i*a.1+z i)| by exact Finset.abs_prod ..]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => lambda_bounded _)
  have bH (a : MonicDegK K A) : |H a|≤1 := by
    rw [show |H a|=∏i,|lambdaHeadK K J (e i*a.1+z i)| by exact Finset.abs_prod ..]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => (abs_lambdaHeadK_and_tail_le_one _ _).1)
  have bG : |G|≤1 := by
    rw [show |G|=∏i,|lambdaK (g i)| by exact Finset.abs_prod ..]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => lambda_bounded _)
  have eq (a : MonicDegK K A) : (∏i, (lambdaK (b i*a.1+h i):ℝ))=(G:ℝ)*(P a:ℝ) := by
    have hpt (i:Fin k) : lambdaK (b i*a.1+h i)=lambdaK (g i)*lambdaK (e i*a.1+z i) := by
      rw [hb,hh,show g i*e i*a.1+g i*z i=g i*(e i*a.1+z i) by ring,lambdaK_mul]
    simp only [hpt,Int.cast_mul,Finset.prod_mul_distrib,G,P,Int.cast_prod]
  have pt (a : MonicDegK K A) :
      |W a*((G:ℝ)*(P a:ℝ)-(G:ℝ)*(H a:ℝ))| ≤
        if P a ≠ H a then 2*C else 0 := by
    by_cases hne : P a=H a
    · simp [hne]
    rw [ite_eq_left hne,←mul_sub,abs_mul,abs_mul]
    have hv := abs_sub_le (P a:ℝ) 0 (H a:ℝ)
    simp only [sub_zero,zero_sub,abs_neg] at hv
    have hp : |(P a:ℝ)|≤1 := by exact_mod_cast bP a
    have hh' : |(H a:ℝ)|≤1 := by exact_mod_cast bH a
    have hg : |(G:ℝ)|≤1 := by exact_mod_cast bG
    have h2 : |(P a:ℝ)-(H a:ℝ)|≤2 := by linarith
    calc _ ≤ C*(1*2) := mul_le_mul (hW a) (mul_le_mul hg h2 (abs_nonneg _) (by norm_num)) (by positivity) hC
         _ = _ := by ring
  have hsum := Finset.sum_le_sum (s:=univ) (fun (a:MonicDegK K A) _ => pt a)
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at hsum
  have htail := Part37.density_lambda_product_truncation_le (k:=k) (J:=J) hA hBA e z he dB hc dh
  have hq : 0<(qK K:ℝ)^A := pow_pos (qK_cast_pos (K:=K)) _
  have hr := div_le_div_of_nonneg_right hsum hq.le
  simp only [eq,←Int.cast_prod]
  change wAvg (fun a => |W a*((G:ℝ)*(P a:ℝ)-(G:ℝ)*(H a:ℝ))|)≤_
  rw [wAvg,card_monicDegK,Nat.cast_pow]
  refine hr.trans ?_
  rw [mul_comm _ (2*C),mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left htail (by positivity : 0≤2*C)).trans_eq ?_
  ring

end SuperPolyChar2.Part42s
