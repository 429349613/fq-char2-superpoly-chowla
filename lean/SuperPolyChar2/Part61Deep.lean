import SuperPolyChar2.Part61Local

/-!
# The contribution where both marked factors are long

The profile is used after retaining the entire square coefficient box.
The estimates for excluded derivative rows and repeated complementary
factors remain unconditional.
-/

namespace SuperPolyChar2.Part61

open Polynomial Finset Filter Part46f Part46h1 Part59 Part60
open Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem good_sign_rows {h : K[X]} (hq : 4096 ≤ qK K) (hg : RationalProfiles h) :
    ∀ᶠ n : ℕ in atTop, ∀ ⦃j d : ℕ⦄ ⦃Q B C₀ D₀ : K[X]⦄,
      RowData h n j d Q B C₀ D₀ →
      |signSum h Q B C₀ D₀ (j+d-n) true| ≤
        7 * ((n:ℝ)+1) * (qK K:ℝ)^(j+d-n) * ((qK K:ℝ)^(-(1:ℝ)/80000))^n := by
  filter_upwards [sum_square_boxes K hq] with n hboxes
  intro j d Q B C₀ D₀ r
  obtain ⟨hl,hu,_,_⟩ := r.window.length
  obtain ⟨hdQ,hdB,_,_,hdC,hdD⟩ := r.degrees
  have hQ := (mem_monic_layer.mp r.qmem).1.ne_zero
  have hB := (mem_monic_layer.mp r.bmem).1.ne_zero
  exact hboxes (j+d-n) hl hu Q B (criticalBase Q C₀ (j+d-n))
    (criticalBase B D₀ (j+d-n)) hQ hB hdQ hdB
    (criticalBase_degree hdQ hdC hu) (criticalBase_degree hdB hdD hu)
    (pairSign h Q B C₀ D₀) (pairSign_le h Q B C₀ D₀)
    (fun u hreg => regular_freeze r rfl u hreg hg)

theorem graph_deep {h : K[X]} (hh : h.natDegree ≤ 2)
    (hq : 4096 ≤ qK K) (hg : RationalProfiles h) :
    ∀ᶠ n : ℕ in atTop, ∀ j d : ℕ, JointRange n j d →
      |markedBlock h n j d| ≤ (7+(qK K:ℝ))*((n:ℝ)+1)^2*(qK K:ℝ)^n *
        ((qK K:ℝ)^(-(1:ℝ)/80000))^n := by
  filter_upwards [good_sign_rows hq hg] with n H
  intro j d r
  have hq0 : 0 < (qK K:ℝ) := by exact_mod_cast (show 0 < qK K by omega)
  have hn := r.size
  obtain ⟨_,_,hl,he⟩ := r.length
  rw [dual_block (by omega) r.left_le r.right_le]
  apply sum_graph_rows he (by norm_num : (0:ℝ) ≤ 7) (dualRow h j d)
  · intro Q hQ B hB
    by_cases ha : admissible h Q B
    · obtain ⟨C₀,D₀,_,_,_,eq⟩ := graph_origin r.left_le r.right_le hl hh hQ hB ha
      rw [eq]
      exact signSum_trivial ..
    · rw [dualRow_zero ha, abs_zero]
      positivity
  · intro Q hQ B hB hsmall
    by_cases ha : admissible h Q B
    · obtain ⟨C₀,D₀,hc,hd,heq,eq⟩ := graph_origin r.left_le r.right_le hl hh hQ hB ha
      rw [eq]
      exact H ⟨r,hQ,hB,ha,hsmall,hc,hd,heq⟩
    · rw [dualRow_zero ha, abs_zero]
      positivity

theorem graph_long {h : K[X]} (hm : h.Monic) (hs : Squarefree h)
    (hd : h.natDegree = 2) (hq : 4096 ≤ qK K)
    (hp : HookProgressions h) (hg : RationalProfiles h) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      |graphLong h n / (qK K:ℝ)^n| ≤
        A * ((n:ℝ)^6 * ((qK K:ℝ)^(-(1:ℝ)/80000))^n) :=
  graph_long_of_blocks hm hs hd hq hp (graph_deep hd.le hq hg)

end
end SuperPolyChar2.Part61
