import SuperPolyChar2.ExtensionPatterns
import SuperPolyChar2.ExtensionRatio

/-! # Nonprincipal twists of binary degree-pattern functions

The external estimate is isolated as a proposition. Its specialization
to the actual centered weights and all normalizations is proved below.
-/
namespace SuperPolyChar2.ExtensionTwist

open Finset Polynomial Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open UniqueFactorizationMonoid Part53ArithmeticBoxes Part53HayesBinary
open Part53FixedRoughBinPrime Part53GeneralPooledLimit ExtensionTransfer
open Part53MixedActualAssembly (primeProfile)
open ExtensionPatterns ExtensionRatio
open scoped Classical Topology

noncomputable section
attribute [local instance] fintypeMonicDegK

/-- The degree multiset counts prime factors with multiplicity. The extra
squarefree flag also depends only on the factorization type. -/
def DegreeWeight (n : ℕ) (W : B[X] → ℝ) : Prop :=
  ∀ F G : MonicDegK B n, factorDegrees F.val = factorDegrees G.val →
    (Squarefree F.val ↔ Squarefree G.val) → W F.val = W G.val

def GoodWeight (n : ℕ) (W : B[X] → ℝ) : Prop :=
  DegreeWeight n W ∧ ∀ F : MonicDegK B n, |W F.val| ≤ 1

/-- External analytic input, the Dirichlet specialization of Gorodetsky,
Theorem 2.1, formula (2.2), arXiv:1810.00483. Here q = 2, the infinity
parameter is zero and the modulus degree is at most n. One may extend a
function on a single monic layer by zero on all other degrees. -/
def GorodetskyInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ D : B[X], D.Monic → D.natDegree ≤ n →
    ∀ χ : MulChar (AdjoinRoot D) ℂ, χ ≠ 1 →
    ∀ (W : B[X] → ℝ) (C : ℝ), DegreeWeight n W → 0 ≤ C →
    (∀ F : MonicDegK B n, |W F.val| ≤ C) →
    ‖∑ F : MonicDegK B n, (W F.val : ℂ) * χ (AdjoinRoot.mk D F.val)‖ ≤
      C * ((2:ℝ)^(1/2+ε))^n

private theorem same_count {K : Type*} [Field K] {F G : K[X]} (e : factorDegrees F = factorDegrees G) :
    (normalizedFactors F).card = (normalizedFactors G).card := by
  simpa only [factorDegrees,Multiset.card_map] using congrArg Multiset.card e

private theorem rough_iff {K : Type*} [Field K] (z : ℕ) (F : K[X]) :
    Rough z F ↔ ∀ d ∈ factorDegrees F, z ≤ d := by
  constructor
  · intro h d hd
    obtain ⟨P,hp,rfl⟩ := Multiset.mem_map.mp hd
    exact h P hp
  · exact fun h P hp => h P.natDegree (Multiset.mem_map.mpr ⟨P,hp,rfl⟩)

private theorem signs_eq {K : Type*} [Field K] (g : Population) {F G : K[X]}
    (fm : F.Monic) (gm : G.Monic) (e : factorDegrees F = factorDegrees G)
    (sf : Squarefree F ↔ Squarefree G) : signWeight g F = signWeight g G := by
  cases g with
  | rough => rfl
  | moebius => simp only [signWeight,muK,same_count e,sf]
  | liouville =>
    simp only [signWeight,lambdaK,ite_eq_right fm.ne_zero,ite_eq_right gm.ne_zero, same_count e]

private theorem in_layer {K : Type*} [Field K] [Fintype K] {n : ℕ} (F : MonicDegK K n) :
    F.val ∈ monics (K:=K) n :=
  mem_image.mpr ⟨F,mem_univ _,rfl⟩

/-- The three strict rough-layer weights are bounded degree functions. -/
theorem layer_good (g : Population) (u : ℝ) (n : ℕ) :
    GoodWeight n (layerWeight g u n) := by
  constructor
  · intro F G e sf
    have h : Rough (strictCut u n) F.val ↔ Rough (strictCut u n) G.val := by
      rw [rough_iff, rough_iff, e]
    have eq := signs_eq g F.property.1 G.property.1 e sf
    simp only [layerWeight,h,eq]
  · intro F
    unfold layerWeight
    split
    · apply (Complex.abs_re_le_norm _).trans
      cases g
      · simp [signWeight]
      · rw [signWeight,Complex.norm_intCast]
        exact_mod_cast abs_muK_le_one F.val
      · rw [signWeight,Complex.norm_intCast]
        exact_mod_cast Part34.abs_lamK_le_one F.val
    · norm_num

/-- No hypothesis on the multiset, or on the requested squarefree flag. -/
theorem pattern_good (n : ℕ) (p : Pattern) : GoodWeight n (weight n p) := by
  constructor
  · intro F G e sf
    simp only [weight,patternClass,mem_filter,in_layer,true_and,e,sf]
  · intro F
    unfold weight
    split <;> norm_num

private theorem prime_iff {K : Type*} [Field K] (F : K[X]) (fm : F.Monic) :
    Irreducible F ↔ (normalizedFactors F).card = 1 := by
  constructor
  · intro hi
    rw [normalizedFactors_irreducible hi, Multiset.card_singleton]
  · intro hc
    obtain ⟨P,hP⟩ := Multiset.card_eq_one.mp hc
    have hi := irreducible_of_normalized_factor P (show P ∈ normalizedFactors F by simp [hP])
    have e := prod_normalizedFactors_monic fm
    rw [hP,Multiset.prod_singleton] at e
    exact e ▸ hi

private def centered (W : B[X] → ℝ) (b : ℝ) (F : B[X]) : ℝ :=
  W F - b * if Irreducible F then 1 else 0

private theorem centered_degree {n : ℕ} {W : B[X] → ℝ} (hw : GoodWeight n W) (b : ℝ) :
    DegreeWeight n (centered W b) := by
  intro F G e sf
  have E : Irreducible F.val ↔ Irreducible G.val := by
    rw [prime_iff _ F.property.1,prime_iff _ G.property.1,same_count e]
  simp only [centered, E, hw.1 F G e sf]

private theorem centered_le {n : ℕ} {W : B[X] → ℝ} (hw : GoodWeight n W)
    (b : ℝ) (F : MonicDegK B n) : |centered W b F.val| ≤ 1 + |b| := by
  unfold centered
  apply (abs_sub ..).trans
  apply add_le_add (hw.2 F)
  split <;> simp

private theorem normalization (n : ℕ) (C : ℝ) :
    (C * ((2:ℝ)^(1/2+1/4:ℝ))^n)^2 / ((2:ℝ)^n)^2 =
      C^2 * ((2:ℝ)^(-(1/2:ℝ)))^n := by
  rw [mul_pow, mul_div_assoc, pow_right_comm _ n 2, pow_right_comm (2:ℝ) n 2,
    ← div_pow]
  have h : ((2:ℝ)^(1/2+1/4:ℝ))^2 / 2^2 = (2:ℝ)^(-(1/2:ℝ)) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_natCast (2:ℝ) 2, ← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
    norm_num
  rw [h]

/-- A single threshold works for all rough signs, all patterns, and all
real prime-centering coefficients in the same binary layer. -/
theorem twist_input (input : GorodetskyInput) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : B[X] → ℝ) (b : ℝ) (S : Finset B[X]) (P : ℝ),
      GoodWeight n W → (1+|b|)^2 ≤ P →
      (∀ D ∈ S, Monic D) → (∀ D ∈ S, D.natDegree ≤ n) →
      ∃ T, TwistInput n (residual n W b) S T P := by
  filter_upwards [input (1/4) (by norm_num)] with n H
  intro W b S P hw hp hm hd
  refine ⟨(1+|b|) * ((2:ℝ)^(1/2+1/4:ℝ))^n, ?_, ?_⟩
  · intro D hD χ hχ
    have bound := H D (hm D hD) (hd D hD) χ hχ (centered W b) (1+|b|)
      (centered_degree hw b) (by positivity) (centered_le hw b)
    have eq := (monicEquiv n).sum_comp
      (fun F : MonicDegK B n => (centered W b F.val : ℂ) * χ (AdjoinRoot.mk D F.val))
    rw [←eq] at bound
    exact bound
  · rw [normalization]
    exact mul_le_mul_of_nonneg_right hp (by positivity)

end
end SuperPolyChar2.ExtensionTwist
