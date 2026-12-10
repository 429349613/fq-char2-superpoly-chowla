import SuperPolyChar2.Part42mRetainedSlopes
import SuperPolyChar2.Part40dMovingBilinearClosure

/-! # Linear exceptional cutoffs with the exact bilinear diagonal -/
namespace SuperPolyChar2.Part42r
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b1A
open SuperPolyChar2.Part32d SuperPolyChar2.Part37k SuperPolyChar2.Part39a
open SuperPolyChar2.Part39s SuperPolyChar2.Part40c SuperPolyChar2.Part40d
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (d : ℕ) : Fintype (MonicDegK K d) := fintypeMonicDegK K d

/-- Complex Type II for any chosen range of nonzero shifts and short degrees,
after a fixed-pair estimate on the slopes retained by the `A/L` cutoff. -/
theorem true_typeII_of_retained (f : K[X] → ℤ) (hf : ∀ z, |f z|≤1)
    (L : ℕ) (hL : 0<L) (range : ℕ → ℕ → K[X] → Prop)
    (hrange : ∀ {A B h}, range A B h → h≠0 ∧ h.natDegree≤2*A+2)
    {u C : ℝ} (hu : 0<u) (hC : 0≤C)
    (hp : ∀ᶠ A : ℕ in atTop, ∀ B h, range A B h → ∀ b₁ b₂ : MonicDegK K B,
      b₁≠b₂ → ¬ exceptSlope h (A/L) b₁.1 → ¬ exceptSlope h (A/L) b₂.1 →
      |wAvg (fun a : MonicDegK K A =>
        (f (b₁.1*a.1+h):ℝ)*(f (b₂.1*a.1+h):ℝ))| ≤ C*Real.exp (-u*A)) :
    ∃ v : ℝ, 0<v ∧ ∀ᶠ A : ℕ in atTop, ∀ B h, range A B h →
      ∀ α β : K[X] → ℂ, (∀ a, ‖α a‖≤1) → (∀ b, ‖β b‖≤1) →
      ‖weightedShift f h A B α β‖ ≤ 1/Real.sqrt ((qK K:ℝ)^B) +
        Real.sqrt (C+4)*Real.exp (-v*A) := by
  let κ := Real.log (9/8)/(4*(L:ℝ))
  have hl : 0<(L:ℝ) := by exact_mod_cast hL
  have hκ : 0<κ := div_pos (Real.log_pos (by norm_num)) (by positivity)
  let z := min u κ
  have hz : 0<z := lt_min hu hκ
  refine ⟨z/2,by positivity,?_⟩
  filter_upwards [hp,Part42m.exceptional_linear (K:=K) L hL] with A hpair hrare B h hr α β hα hβ
  let _ : Nonempty (MonicDegK K A) := ⟨(monicOfDegLT A) 0⟩
  let _ : Nonempty (MonicDegK K B) := ⟨(monicOfDegLT B) 0⟩
  let bad := fun b : MonicDegK K B => exceptSlope h (A/L) b.1
  let F := fun (a : MonicDegK K A) (b : MonicDegK K B) => (f (b.1*a.1+h):ℝ)
  let e := Real.exp (-z*A)
  have he : 0≤e := (Real.exp_pos _).le
  have hb {c : ℝ} (hc : z≤c) : Real.exp (-c*A) ≤ e :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) (Nat.cast_nonneg _))
  have hh := complex_bilinear_sq_le F (fun a b => by dsimp [F];exact_mod_cast hf _)
    (fun a => α a.1) (fun b => β b.1) (fun a => hα _) (fun b => hβ _)
    bad (mul_nonneg hC he) (fun b₁ b₂ hn h₁ h₂ =>
      (hpair B h hr b₁ b₂ hn h₁ h₂).trans (mul_le_mul_of_nonneg_left (hb (min_le_left ..)) hC))
  change ‖weightedShift f h A B α β‖^2 ≤ _ at hh
  rw [card_monicDegK,Nat.cast_pow] at hh
  obtain ⟨h0,hdegree⟩ := hrange hr
  have hr₁ := (hrare B h h0 hdegree).trans
    (mul_le_mul_of_nonneg_left (hb (min_le_right ..)) (by norm_num : (0:ℝ)≤2))
  change ((univ.filter bad).card:ℝ)/(qK K:ℝ)^B ≤ 2*e at hr₁
  rw [mul_div_assoc] at hh
  have hg : ‖weightedShift f h A B α β‖^2 ≤ 1/(qK K:ℝ)^B+(C+4)*e := by
    nlinarith only [hh,hr₁]
  have ha : (1/Real.sqrt ((qK K:ℝ)^B))^2=1/(qK K:ℝ)^B := by
    rw [div_pow,one_pow,Real.sq_sqrt (by positivity)]
  have he' : (Real.exp (-(z/2)*A))^2=e := by
    rw [← Real.exp_nat_mul]
    dsimp only [e];congr 1;push_cast;ring
  have hv : (Real.sqrt (C+4)*Real.exp (-(z/2)*A))^2=(C+4)*e := by
    rw [mul_pow,Real.sq_sqrt (by linarith),he']
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply hg.trans
  rw [←ha,←hv]
  nlinarith [mul_nonneg (show 0≤1/Real.sqrt ((qK K:ℝ)^B) by positivity)
    (show 0≤Real.sqrt (C+4)*Real.exp (-(z/2)*A) by positivity)]

end SuperPolyChar2.Part42r
