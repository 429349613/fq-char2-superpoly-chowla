import Char2Chowla.Part27a1FrobSplitAndMobiusFq

/-! # Removing a common factor from polynomial progression sums

Multiplication by a monic common factor identifies the two residue classes in
their exact degree layers. For Liouville the factor contributes its value. For
Möbius the shorter sum also has a coprimality restriction.
-/

namespace SuperPolyChar2.Part47a

open Polynomial Char2Chowla.Part27a1
open scoped Classical

variable {K : Type*} [Field K]

/-- Monic polynomials of degree `d` in the residue class of `h` modulo `m`. -/
abbrev Progression (d : ℕ) (m h : K[X]) :=
  {F : MonicDegK K d // m ∣ F.1 - h}

/-- Multiplication by a common monic factor shifts the degree of a progression. -/
noncomputable def scaleProgression {g : K[X]} (hg : g.Monic) (d : ℕ) (m h : K[X]) :
    Progression d m h → Progression (g.natDegree + d) (g * m) (g * h) :=
  fun F => ⟨⟨g * F.1.1, hg.mul F.1.2.1, by rw [hg.natDegree_mul F.1.2.1, F.1.2.2]⟩,
    by rw [← mul_sub]; exact mul_dvd_mul_left g F.2⟩

theorem scaleProgression_bijective {g : K[X]} (hg : g.Monic) (d : ℕ) (m h : K[X]) :
    Function.Bijective (scaleProgression hg d m h) := by
  constructor
  · intro F G hFG
    apply Subtype.ext
    apply Subtype.ext
    exact mul_left_cancel₀ hg.ne_zero (congrArg (fun x => x.1.1) hFG)
  · rintro ⟨⟨F, hFm, hFd⟩, hclass⟩
    change g * m ∣ F - g * h at hclass
    obtain ⟨k, hk⟩ := hclass
    let H := h + m * k
    have hF : F = g * H := by
      calc
        F = (F - g * h) + g * h := by ring
        _ = g * H := by rw [hk]; dsimp [H]; ring
    have hHm := hg.of_mul_monic_left (hF ▸ hFm)
    have hHd : H.natDegree = d := by
      rw [hF, hg.natDegree_mul hHm] at hFd
      exact Nat.add_left_cancel hFd
    have hHclass : m ∣ H - h := ⟨k, by dsimp [H]; ring⟩
    exact ⟨⟨⟨H, hHm, hHd⟩, hHclass⟩, Subtype.ext (Subtype.ext hF.symm)⟩

noncomputable local instance [Fintype K] (d : ℕ) : Fintype (MonicDegK K d) :=
  fintypeMonicDegK K d

/-- Sum over the exact degree layer of one polynomial residue class. -/
noncomputable def progressionSum [Fintype K] (d : ℕ) (m h : K[X]) (f : K[X] → ℤ) : ℤ :=
  ∑ F : Progression d m h, f F.1.1

theorem progressionSum_common_factor [Fintype K] {g : K[X]} (hg : g.Monic)
    (d : ℕ) (m h : K[X]) (f : K[X] → ℤ) :
    progressionSum (g.natDegree + d) (g*m) (g*h) f =
      progressionSum d m h (fun F => f (g*F)) := by
  classical
  let e := Equiv.ofBijective _ (scaleProgression_bijective hg d m h)
  exact (e.sum_comp (fun F => f F.1.1)).symm

theorem liouville_progression_common_factor [Fintype K] {g : K[X]} (hg : g.Monic)
    (d : ℕ) (m h : K[X]) :
    progressionSum (g.natDegree + d) (g*m) (g*h) lambdaK =
      lambdaK g * progressionSum d m h lambdaK := by
  rw [progressionSum_common_factor hg]
  simp only [progressionSum, lambdaK_mul, Finset.mul_sum]

theorem mobius_progression_common_factor [Fintype K] {g : K[X]} (hg : g.Monic)
    (d : ℕ) (m h : K[X]) :
    progressionSum (g.natDegree + d) (g*m) (g*h) muK =
      muK g * progressionSum d m h (fun F => if IsCoprime g F then muK F else 0) := by
  classical
  rw [progressionSum_common_factor hg]
  unfold progressionSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F _
  change muK (g * F.1.1) = muK g * (if IsCoprime g F.1.1 then muK F.1.1 else 0)
  split_ifs with hc
  · exact muK_mul_coprime hc
  · rw [mul_zero]
    exact muK_of_not_squarefree (fun hs => hc (isRelPrime_iff_isCoprime.mp
      (squarefree_mul_iff.mp hs).1))

end SuperPolyChar2.Part47a
