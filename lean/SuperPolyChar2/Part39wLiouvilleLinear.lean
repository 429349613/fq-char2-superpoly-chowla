import SuperPolyChar2.Part39tFixedShiftTypeII
import SuperPolyChar2.Part39uLiouvilleSquareClasses

/-! # Passing a square-truncated Liouville pair estimate to complex bilinear weights -/

namespace SuperPolyChar2.Part39w

open Polynomial Finset Filter
open Char2Chowla.Part27a1 SuperPolyChar2.Part39a SuperPolyChar2.Part39t
open scoped Classical Topology

local notation "F₂" => ZMod 2
noncomputable local instance binaryWeightMonics (n : ℕ) : Fintype (MonicDegK F₂ n) := fintypeMonicDegK F₂ n

/-- Fix the square-divisor cutoff before taking the degree limit. This permits
the threshold in the pair estimate to depend on the cutoff. -/
theorem complex_bilinear_of_cutoff_pairs
    (kernel : ∀ A B, MonicDegK F₂ A → MonicDegK F₂ B → ℝ)
    (hkernel : ∀ A B x y, |kernel A B x y| ≤ 1)
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop) {C : ℝ} (hC : 0 ≤ C)
    (hpairs : ∀ J : ℕ, ∀ᶠ A : ℕ in atTop,
      ∀ i j : MonicDegK F₂ (B A), i ≠ j →
      (¬∃ z : F₂[X], z.Monic ∧ J < z.natDegree ∧ z^2 ∣ i.1) →
      (¬∃ z : F₂[X], z.Monic ∧ J < z.natDegree ∧ z^2 ∣ j.1) →
        |wAvg (fun x => kernel A (B A) x i * kernel A (B A) x j)| ≤ C*(1/2:ℝ)^J)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, ∀ α : MonicDegK F₂ A → ℂ, ∀ β : MonicDegK F₂ (B A) → ℂ,
      (∀ x, ‖α x‖ ≤ 1) → (∀ y, ‖β y‖ ≤ 1) →
      ‖(∑ a, ∑ b, α a * β b * (kernel A (B A) a b : ℂ)) /
        ((2:ℂ)^A * (2:ℂ)^(B A))‖ < ε := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ)<1)
  have he2 : 0 < ε^2/32 := by positivity
  have hj := (ht.const_mul (C+4)).eventually_lt_const
    (show (C+4)*0 < ε^2/32 by simpa using he2)
  obtain ⟨J, hJ⟩ := hj.exists
  filter_upwards [hpairs J, (ht.comp hB).eventually_lt_const he2] with A hoff hshort
  intro α β hα hβ
  have hr := complex_monic_square_tail_le (J := J+1) (kernel A (B A)) (hkernel A (B A))
    (mul_nonneg hC (by positivity : (0:ℝ)≤(1/2:ℝ)^J)) hoff α β hα hβ
  have hs : (1/2:ℝ)^(B A) < ε^2/32 := hshort
  have hpow : 0 ≤ (1/2:ℝ)^J := by positivity
  rw [pow_succ (1/2:ℝ) J] at hr
  have hh : (C+4) * (1/2:ℝ)^J < ε^2/32 := hJ
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hr.trans_lt (by nlinarith))

/-- Uniform cancellation for complex bilinear weights on the positive linear
band for the Liouville kernel with shift one. -/
theorem complex_bilinear_liouville_one_linear_F2 (B : ℕ → ℕ)
    (hB : Tendsto B atTop atTop) (hband : ∀ᶠ A : ℕ in atTop, B A ≤ A/4000)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, ∀ (α β : F₂[X] → ℂ),
      (∀ a, ‖α a‖ ≤ 1) → (∀ b, ‖β b‖ ≤ 1) →
      ‖(∑ a : MonicDegK F₂ A, ∑ b : MonicDegK F₂ (B A),
        α a.1 * β b.1 * (lambdaK (b.1*a.1+1) : ℂ)) /
        ((2:ℂ)^A * (2:ℂ)^(B A))‖ < ε := by
  let f (A B : ℕ) (a : MonicDegK F₂ A) (b : MonicDegK F₂ B) : ℝ :=
    lambdaK (b.1*a.1+1)
  have hf : ∀ A B a b, |f A B a b| ≤ 1 := by
    intro A B a b
    have ht : |lambdaK (b.1*a.1+1)| ≤ 1 := by unfold lambdaK; split_ifs <;> simp
    dsimp [f]; exact_mod_cast ht
  have ht := complex_bilinear_of_cutoff_pairs f hf B hB (C := 17) (by norm_num) (fun J => ?_) hε
  · filter_upwards [ht] with A ha α β hα hβ
    simpa [f] using ha (fun a => α a.1) (fun b => β b.1) (fun _ => hα _) (fun _ => hβ _)
  · filter_upwards [Part39u.retained_lambda_pair_F2 J, hband] with A hpair hBA i j hne hi hj
    let b : Fin 2 → F₂[X] := ![i.1,j.1]
    have hm : ∀ s, (b s).Monic := by intro s; fin_cases s <;> first | exact i.2.1 | exact j.2.1
    have hd : ∀ s, (b s).natDegree ≤ B A := by
      intro s; fin_cases s <;> first | exact i.2.2.le | exact j.2.2.le
    have hret : ∀ s, ¬∃ z : F₂[X], z.Monic ∧ J < z.natDegree ∧ z^2 ∣ b s := by
      intro s; fin_cases s <;> first | exact hi | exact hj
    simpa [f,b,Fin.prod_univ_two] using
      hpair (B A) hBA b hm hd (fun heq => hne (Subtype.ext heq)) hret

end SuperPolyChar2.Part39w
