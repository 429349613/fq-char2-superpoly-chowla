import SuperPolyChar2.Part54CStripThreeChannel
import SuperPolyChar2.Part46fSignedReduction

/-! # Uniform tensor-comparison factor for the strip -/
namespace SuperPolyChar2.Part54CStripModelConstant
open Finset Polynomial Part46f
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical BigOperators
attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K]

theorem local_inverse_sq_sum_bound (S : Finset K[X]) (hS : ∀ p∈S, p.Monic) :
    (∑ p∈S, ((qK K:ℝ)⁻¹)^ (2*p.natDegree)) ≤ 1/(1-(qK K:ℝ)⁻¹) := by
  let r : ℝ := (qK K:ℝ)⁻¹
  have q0 : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have q1 : 1 < (qK K:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α:=K))
  have r0 : 0 ≤ r := inv_nonneg.mpr q0.le
  have r1 : r < 1 := inv_lt_one_of_one_lt₀ q1
  have hp : (qK K:ℝ)*r = 1 := by exact mul_inv_cancel₀ q0.ne'
  let D := S.image Polynomial.natDegree
  change (∑ p∈S, r^(2*p.natDegree)) ≤ 1/(1-r)
  rw [← sum_fiberwise_of_maps_to (s:=S) (t:=D) (g:=natDegree)
    (fun p hp=>mem_image_of_mem _ hp) (fun p=>r^(2*p.natDegree))]
  calc
    _ ≤ ∑ d∈D, r^d := by
      apply sum_le_sum
      intro d _
      have cardF : (S.filter (fun p=>p.natDegree=d)).card ≤ qK K^d := by
        have sub : S.filter (fun p=>p.natDegree=d) ⊆ monics K d := by
          intro p hp
          obtain ⟨h1,h2⟩ := mem_filter.mp hp
          exact mem_image.mpr ⟨⟨p,hS p h1,h2⟩,mem_univ _,rfl⟩
        have cardM : (monics K d).card = qK K^d := by
          unfold monics
          rw [card_image_of_injective _ Subtype.val_injective,card_univ,card_monicDegK]
        exact cardM ▸ card_le_card sub
      have E : (∑ p∈S.filter (fun p=>p.natDegree=d), r^(2*p.natDegree)) =
          ((S.filter (fun p=>p.natDegree=d)).card:ℝ) * r^(2*d) := by
        rw [←nsmul_eq_mul,←sum_const]
        apply sum_congr rfl
        intro p h
        rw [(mem_filter.mp h).2]
      rw [E]
      calc _ ≤ (qK K:ℝ)^d * r^(2*d) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast cardF) (pow_nonneg r0 _)
           _ = r^d := by
              rw [show 2*d=d+d by omega,pow_add,←mul_assoc,←mul_pow,hp,one_pow,one_mul]
    _ ≤ ∑' d : ℕ, r^d :=
      Summable.sum_le_tsum D (fun d _ => pow_nonneg r0 d) (summable_geometric_of_lt_one r0 r1)
    _ = _ := by rw [tsum_geometric_of_lt_one r0 r1,one_div]

theorem local_tensor_constant (S : Finset K[X]) (hS : ∀ p∈S, p.Monic) :
    (∏ p∈S, (1+8*((qK K:ℝ)⁻¹)^(2*p.natDegree))) ≤
      Real.exp (8/(1-(qK K:ℝ)⁻¹)) := by
  let r : ℝ := (qK K:ℝ)⁻¹
  have r0 : 0≤r := by positivity
  change (∏ p∈S, (1+8*r^(2*p.natDegree))) ≤ _
  calc
    _ ≤ ∏ p∈S, Real.exp (8*r^(2*p.natDegree)) := by
      apply prod_le_prod₀
      · intro p _
        exact add_nonneg (by norm_num) (mul_nonneg (by norm_num) (pow_nonneg r0 _))
      · intro p _
        simpa only [add_comm] using Real.add_one_le_exp (8*r^(2*p.natDegree))
    _ = Real.exp (8*(∑ p∈S,r^(2*p.natDegree))) := by rw [←Real.exp_sum,←mul_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (by
      rw [div_eq_mul_inv]
      simpa only [one_div] using
        (mul_le_mul_of_nonneg_left (local_inverse_sq_sum_bound S hS) (by norm_num : (0:ℝ)≤8)))

end SuperPolyChar2.Part54CStripModelConstant
#print axioms SuperPolyChar2.Part54CStripModelConstant.local_tensor_constant
