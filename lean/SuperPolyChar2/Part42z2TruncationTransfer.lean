import SuperPolyChar2.Part42sLiouvilleHead
import SuperPolyChar2.Part42k0AxisCertificate

/-! # Unweighted transfer from the two primitive truncated rows -/
namespace SuperPolyChar2.Part42z
open Polynomial Finset Char2Chowla.Part27a1 Part32d Part39a Part42k Part36b2b
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

noncomputable def headProduct (Z : RetainedInput K) (j : ℕ) (a : K[X]) : ℝ :=
  ∏ i, (lambdaHeadK K j ((Z.core i*(Z.root i)^2)*a+Z.reduced i):ℝ)

theorem headProduct_abs_le (Z : RetainedInput K) (j : ℕ) (a : K[X]) :
    |headProduct Z j a|≤1 := by
  unfold headProduct
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => by
    exact_mod_cast (abs_lambdaHeadK_and_tail_le_one (K:=K) j _).1)

/-- This truncation error is incurred once on the original monic space. It
does not have to be divided by the density of either prime marker. -/
theorem liouville_pair_of_head {A B j : ℕ} (Z : RetainedInput K)
    (hA : 4≤A) (hBA : 2*B+2≤A) (hm : ∀i,(Z.core i*(Z.root i)^2).Monic)
    (hb : ∀i,(Z.core i*(Z.root i)^2).natDegree≤B)
    (hz : ∀i,(Z.reduced i).natDegree≤A+B+1) :
    |wAvg (fun a : MonicDegK K A => ∏ i, (lambdaK (Z.b i*a.1+Z.h i):ℝ))| ≤
      |wAvg (fun a : MonicDegK K A => headProduct Z j a.1)|+
        4*(2*((qK K:ℝ)^j)⁻¹+2*(qK K:ℝ)^(((A+B+1)/2:ℕ):ℝ)/(qK K:ℝ)^A) := by
  let L (a : MonicDegK K A) := ∏ i, (lambdaK (Z.b i*a.1+Z.h i):ℝ)
  let H (a : MonicDegK K A) := headProduct Z j a.1
  let g := ∏ i, (lambdaK (Z.g i):ℝ)
  have hg : |g| ≤ 1 := by
    unfold g; rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => by
      have hz : |lambdaK (Z.g i)|≤1 := by unfold lambdaK;split_ifs <;> simp [abs_pow]
      exact_mod_cast hz)
  have htail := Part42s.weighted_lambda_truncation (J:=j) hA hBA Z.b Z.h Z.g
    (fun i => Z.core i*(Z.root i)^2) Z.reduced Z.b_eq Z.h_eq hm hb Z.coprime hz
    (fun _ => 1) (by norm_num : (0:ℝ)≤1) (fun _ => by norm_num)
  simp only [one_mul,Nat.cast_ofNat] at htail
  have herr : |wAvg (fun a => L a-g*H a)| ≤ wAvg (fun a => |L a-g*H a|) := by
    unfold wAvg
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (MonicDegK K A)))]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (Nat.cast_nonneg _)
  have he : wAvg L = wAvg (fun a => L a-g*H a)+g*wAvg H := by
    simp only [wAvg,Finset.sum_sub_distrib,←Finset.mul_sum]
    ring
  change |wAvg L|≤|wAvg H|+_
  rw [he]
  apply (abs_add_le ..).trans
  have h₂ : |g*wAvg H| ≤ |wAvg H| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hg
  apply (add_le_add (herr.trans htail) h₂).trans_eq
  ring

end SuperPolyChar2.Part42z
