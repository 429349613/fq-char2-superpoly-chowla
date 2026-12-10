import SuperPolyChar2.Part44u2bArithmeticMasks
import SuperPolyChar2.Part44u3aMaskedRates

/-! # Adaptive balanced Type II for almost every target in the full height window -/
namespace SuperPolyChar2.Part44u
open Polynomial Finset Filter Char2Chowla.Part27a1 Part39a Part44t
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

omit [CharP K 2] in
theorem full_balanced_from_masks {f : K[X]→ℤ} (hf : ∀ z, |f z|≤1) (hf₀ : f 0=0)
    {θ δ M : ℝ} (hθ : 0<θ) (hδ : 0<δ) (hM : 0<M)
    (H : ∀ {D l : ℕ}, l<D → ∀ c : K, c≠0 → ∀ z : Fin 4→K[X],
      Function.Injective z → z 0∈degreeLT K D →
      |maskedAverage D f z l c| ≤ ((qK K:ℝ)^l/(qK K:ℝ)^D)*(M*(qK K:ℝ)^(-δ*l))) :
    ∀ᶠ n : ℕ in atTop, FullBalancedExceptions f θ (min (min 1 δ) θ/8) n := by
  classical
  let u := min (min 1 δ) θ
  have hu : 0<u := lt_min (lt_min one_pos hδ) hθ
  apply full_exceptions_of_layer_bounds f hu hM
  intro n A B hs hA hB q t
  let _ : Nonempty (MonicDegK K A) := ⟨⟨X^A,monic_X_pow _,natDegree_X_pow _⟩⟩
  let _ : Nonempty (MonicDegK K B) := ⟨⟨X^B,monic_X_pow _,natDegree_X_pow _⟩⟩
  let z (a:MonicDegK K A) (b:MonicDegK K B) := a.1*b.1
  have hz (a:MonicDegK K A) (b:MonicDegK K B) : z a b∈degreeLT K (n+2) := by
    apply mem_degreeLTK_of_natDegree_lt
    dsimp only [z]
    rw [natDegree_mul a.2.1.ne_zero b.2.1.ne_zero,a.2.2,b.2.2,hs];omega
  have hq : 1≤(qK K:ℝ) := by exact_mod_cast (show 1≤Fintype.card K from Fintype.card_pos)
  have hqp := zero_lt_one.trans_le hq
  let E := (M+4)*q^(-u*(n:ℝ))
  have uniform (l:Fin (n+2)) (c:Kˣ) :
      wAvg (fun h:degreeLT K (n+2) => rectangle (fun a b => (masked f l (c:K) (z a b+h.1):ℝ))) ≤ E := by
    have base := masked_rectangle_bound f hf (fun a:MonicDegK K A => a.1) (fun b:MonicDegK K B => b.1)
      Subtype.val_injective Subtype.val_injective (fun a=>a.2.1.ne_zero) (fun b=>b.2.1.ne_zero) l.2 c
      hz (mul_nonneg hM.le (Real.rpow_nonneg hqp.le _)) (H l.2 c c.ne_zero)
    rw [card_monicDegK,card_monicDegK,Nat.cast_pow,Nat.cast_pow] at base
    exact base.trans (uniform_masked_rate hq hM.le hδ.le hθ.le l.2.le (by omega) hA hB)
  have hm := adaptive_mask_bound f hf₀ z hz (show 0≤E by dsimp only [E];exact mul_nonneg (by linarith) (Real.rpow_nonneg hqp.le _))
    uniform (t:=t) (Real.rpow_pos_of_pos hqp _)
  apply le_trans _ hm
  apply Part41a.mean_mono
  intro s
  by_cases bad : badWeightedShift f A B t s.1
  · obtain ⟨α,β,hα,hβ,hw⟩ := bad
    have e : adaptiveBad (fun (s:degreeLT K (n+2)) a b => (f (z a b+s.1):ℝ)) t s := by
      refine ⟨fun a=>α a.1,fun b=>β b.1,fun a=>hα a.1,fun b=>hβ b.1,?_⟩
      have eq (a:MonicDegK K A) (b:MonicDegK K B) : (f (b.1*a.1+s.1):ℝ)=f (z a b+s.1) := by rw [mul_comm b.1]
      simpa only [weightedMean,Part40d.weightedShift,eq] using hw
    rw [ite_eq_left e,ite_eq_left ⟨α,β,hα,hβ,hw⟩]
  · rw [ite_eq_right bad];split <;> norm_num

/-- On both the entire height box and the same-degree slice, the surviving
targets work simultaneously for all balanced splits and all bounded complex weights. -/
theorem full_height_balanced_mobius {θ : ℝ} (hθ : 0<θ) :
    ∀ᶠ n : ℕ in atTop, FullBalancedExceptions (muK (K:=K)) θ (min (848/1000000000:ℝ) θ/8) n := by
  obtain ⟨M,hM,H⟩ := masked_mobius_four (K:=K)
  simpa only [show min (1:ℝ) (848/1000000000) = 848/1000000000 by norm_num] using
    full_balanced_from_masks abs_muK_le_one (by simp [muK]) hθ (by norm_num : (0:ℝ)<848/1000000000) hM H

theorem full_height_balanced_liouville {θ : ℝ} (hθ : 0<θ) :
    ∀ᶠ n : ℕ in atTop, FullBalancedExceptions (lambdaK (K:=K)) θ
      (min (min 1 (Part41n.lambdaRate 4 (Part41n6.rate 4/2))) θ/8) n := by
  obtain ⟨M,hM,H⟩ := masked_liouville_four (K:=K)
  exact full_balanced_from_masks (fun x => by unfold lambdaK;split_ifs <;> simp [abs_pow])
    (by simp [lambdaK]) hθ (Part41n.lambdaRate_pos (by decide : 0<4) (half_pos (Part41n6.rate_pos 4))) hM H

end SuperPolyChar2.Part44u
