import SuperPolyChar2.Part32d1aAxisSubgroupsAndCrossColl
import SuperPolyChar2.Part39aWitnessVariance

/-! # Exact mixed-axis densities for prime-factor witnesses -/

namespace SuperPolyChar2.Part39b

open Polynomial Finset
open Char2Chowla.Part27a1 SuperPolyChar2.Part32a SuperPolyChar2.Part32d
open SuperPolyChar2.Part39a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (degreeLT L n) := fintypeDegreeLTK L n

/-- Count the tuples of marked factors on the axis. -/
noncomputable def witnessCount {k : ℕ} (tuples : Finset (Fin k → K[X])) (π : K[X])
    (h : Fin k → K[X]) (F : K[X]) : ℝ :=
  ∑ P ∈ tuples, if ∀ i, P i ∣ axisD π (F + h i) then 1 else 0

theorem witnessCount_axis_invariant {k : ℕ} (tuples : Finset (Fin k → K[X])) (π : K[X])
    (h : Fin k → K[X]) (F W : K[X]) :
    witnessCount tuples π h (F + π * W ^ 2) = witnessCount tuples π h F := by
  unfold witnessCount
  simp only [show ∀ i, F + π * W ^ 2 + h i = (F + h i) + π * W ^ 2 from
    fun i => by ring, axisD_add_pi_mul_sq]

omit [Fintype K] [CharP K 2] in
private theorem exists_affine_residue {k : ℕ} (P C : Fin k → K[X]) (B : K[X])
    (hcop : Pairwise fun i j => IsCoprime (P i) (P j))
    (hunit : ∀ i, IsCoprime (P i) B) (s : Finset (Fin k)) :
    ∃ z : K[X], ∀ i ∈ s, P i ∣ C i + B * z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨v, hv⟩ := ih
    let M := ∏ i ∈ s, P i
    have hpM : IsCoprime (P a) M :=
      IsCoprime.prod_right fun i hi => hcop (fun h => ha (h ▸ hi))
    obtain ⟨u, e, hue⟩ := (hunit a).mul_right hpM
    refine ⟨v - M * e * (C a + B*v), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · use u * (C i + B*v)
      linear_combination -(C i + B * v) * hue
    · have hd : P i ∣ M := Finset.dvd_prod_of_mem P hi
      have hid := dvd_mul_of_dvd_left hd (B * e * (C a + B*v))
      convert dvd_sub (hv i hi) hid using 1; ring

omit [CharP K 2] in
/-- An affine system of pairwise coprime monic congruences cuts out exactly one
residue class of the product, including for degree boxes meeting the CRT bound exactly. -/
theorem card_affine_system {k m : ℕ} (P C : Fin k → K[X]) (B : K[X])
    (hmon : ∀ i, (P i).Monic)
    (hcop : Pairwise fun i j => IsCoprime (P i) (P j))
    (hunit : ∀ i, IsCoprime (P i) B)
    (hdeg : (∏ i, P i).natDegree ≤ m) :
    ((univ : Finset (degreeLT K m)).filter
      (fun w => ∀ i, P i ∣ C i + B * w.1)).card =
        qK K ^ (m - (∏ i, P i).natDegree) := by
  let M := ∏ i, P i
  have hMm : M.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => hmon i)
  obtain ⟨z, hz'⟩ := exists_affine_residue P C B hcop hunit univ
  have hz : ∀ i, P i ∣ C i + B*z := fun i => hz' i (mem_univ _)
  let r : degreeLT K M.natDegree := ⟨z %ₘ M, modByMonic_mem_degreeLTK hMm _⟩
  have heq : ((univ : Finset (degreeLT K m)).filter
      (fun w => ∀ i, P i ∣ C i + B * w.1)) =
      univ.filter (fun w : degreeLT K m => w.1 %ₘ M = r.1) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      apply modByMonic_eq_of_dvd_sub_K hMm
      refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => hcop hij) (fun i _ => ?_)
      apply (hunit i).dvd_of_dvd_mul_left
      convert dvd_sub (h i) (hz i) using 1; ring
    · intro h i
      have hzM := dvd_sub_modByMonic_K z M
      have hwM := dvd_sub_modByMonic_K w.1 M
      change w.1 %ₘ M = z %ₘ M at h
      rw [h] at hwM
      have hdiff : M ∣ w.1 - z := by convert dvd_sub hwM hzM using 1; ring
      have hid := dvd_trans (Finset.dvd_prod_of_mem P (mem_univ i)) hdiff
      convert dvd_add (hz i) (dvd_mul_of_dvd_right hid B) using 1; ring
  rw [heq]
  exact card_degreeLTK_modByMonic_eq hMm hdeg r

/-- Exact mass of all witnesses for the axis `τ` along a fibre of `π`.
The determinant is required to be a unit only at the marked primes. -/
theorem witnessCount_fibre_sum {k m T : ℕ} (tuples : Finset (Fin k → K[X]))
    (τ π F : K[X]) (h : Fin k → K[X])
    (hmon : ∀ P ∈ tuples, ∀ i, (P i).Monic)
    (hcop : ∀ P ∈ tuples, Pairwise fun i j => IsCoprime (P i) (P j))
    (hunit : ∀ P ∈ tuples, ∀ i, IsCoprime (P i) (axisDet τ π))
    (hT : ∀ P ∈ tuples, (∏ i, P i).natDegree = T) (hm : T ≤ m) :
    ∑ w : degreeLT K m, witnessCount tuples τ h (F + π * w.1 ^ 2) =
      (tuples.card : ℝ) * (qK K : ℝ) ^ (m - T) := by
  classical
  unfold witnessCount
  rw [Finset.sum_comm]
  calc
    _ = ∑ _P ∈ tuples, (qK K : ℝ) ^ (m - T) := by
      apply Finset.sum_congr rfl
      intro P hP
      simp only [show ∀ (w : degreeLT K m) i, F + π * w.1 ^ 2 + h i =
        (F + h i) + π * w.1 ^ 2 from fun w i => by ring, axisD_add_other_pi_mul_sq]
      have hc := card_affine_system P (fun i => axisD τ (F + h i)) (axisDet τ π)
        (hmon P hP) (hcop P hP) (hunit P hP) ((hT P hP).le.trans hm)
      rw [hT P hP] at hc
      rw [← Nat.cast_pow, ← hc]
      simp only [Finset.sum_boole]
    _ = _ := by simp

private theorem wAvg_translates {G U : Type*} [Fintype G] [AddCommGroup G]
    [Fintype U] [Nonempty U] (v : U → G) (f : G → ℝ) :
    wAvg f = wAvg (fun x => wAvg (fun w => f (x + v w))) := by
  classical
  have hU : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold wAvg
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [show ∀ w, (∑ x, f (x + v w)) = ∑ x, f x from
    fun w => Fintype.sum_equiv (Equiv.addRight (v w)) _ f (fun _ => rfl)]
  simp [nsmul_eq_mul, hU]

/-- The normalized first moment on monic polynomials factors even against
an arbitrary weight invariant under shifts in the auxiliary axis. -/
theorem witnessCount_weighted_mean {k n m T : ℕ} (tuples : Finset (Fin k → K[X]))
    (τ π : K[X]) (h : Fin k → K[X])
    (hmon : ∀ P ∈ tuples, ∀ i, (P i).Monic)
    (hcop : ∀ P ∈ tuples, Pairwise fun i j => IsCoprime (P i) (P j))
    (hunit : ∀ P ∈ tuples, ∀ i, IsCoprime (P i) (axisDet τ π))
    (hT : ∀ P ∈ tuples, (∏ i, P i).natDegree = T) (hm : T ≤ m)
    (hdeg : π.natDegree + 2 * m ≤ n + 1)
    (g : degreeLT K n → ℝ) (hinv : ∀ x w, g (x + axisShiftEl π hdeg w) = g x) :
    wAvg (fun x => g x * witnessCount tuples τ h (monicOfDegLT n x).1) =
      wAvg g * (tuples.card / (qK K : ℝ)^T) := by
  classical
  rw [wAvg_translates (axisShiftEl π hdeg)]
  have hq : (qK K : ℝ) ≠ 0 := (qK_cast_pos (K := K)).ne'
  have hnorm : (tuples.card : ℝ) * (qK K : ℝ) ^ (m-T) /
      (Fintype.card (degreeLT K m) : ℝ) = tuples.card / (qK K : ℝ)^T := by
    rw [card_degreeLTK, Nat.cast_pow]
    apply (div_eq_div_iff (pow_ne_zero _ hq) (pow_ne_zero _ hq)).mpr
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
  have hpoint (x : degreeLT K n) :
      wAvg (fun w : degreeLT K m => g (x + axisShiftEl π hdeg w) *
        witnessCount tuples τ h (monicOfDegLT n (x + axisShiftEl π hdeg w)).1) =
        g x * (tuples.card / (qK K : ℝ)^T) := by
    simp_rw [hinv, monicOfDegLT_add]
    unfold wAvg
    change (∑ w : degreeLT K m, g x * witnessCount tuples τ h
      ((monicOfDegLT n x).1 + π * w.1 ^ 2)) / _ = _
    rw [← Finset.mul_sum, witnessCount_fibre_sum tuples τ π _ h hmon hcop hunit hT hm,
      mul_div_assoc, hnorm]
  simp_rw [hpoint]
  unfold wAvg
  rw [← Finset.sum_mul]
  ring

/-- A distinct auxiliary axis with invertible determinant at the marks gives the first moment. -/
theorem witnessCount_mean {k n m T : ℕ} (tuples : Finset (Fin k → K[X]))
    (τ π : K[X]) (h : Fin k → K[X])
    (hmon : ∀ P ∈ tuples, ∀ i, (P i).Monic)
    (hcop : ∀ P ∈ tuples, Pairwise fun i j => IsCoprime (P i) (P j))
    (hunit : ∀ P ∈ tuples, ∀ i, IsCoprime (P i) (axisDet τ π))
    (hT : ∀ P ∈ tuples, (∏ i, P i).natDegree = T) (hm : T ≤ m)
    (hdeg : π.natDegree + 2 * m ≤ n + 1) :
    wAvg (fun x : degreeLT K n => witnessCount tuples τ h (monicOfDegLT n x).1) =
      tuples.card / (qK K : ℝ)^T := by
  have hp : (Fintype.card (degreeLT K n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa [wAvg, hp] using witnessCount_weighted_mean tuples τ π h hmon hcop hunit hT hm hdeg
    (fun _ => 1) (fun _ _ => rfl)

/-- Exact mixed second moment for a pair of axes.  Identical primes may be
selected by the two witnesses, since the translations average one entire factor. -/
theorem witnessCount_mixed_mean {k n m T : ℕ} (tuples : Finset (Fin k → K[X]))
    (π τ : K[X]) (h : Fin k → K[X])
    (hmon : ∀ P ∈ tuples, ∀ i, (P i).Monic)
    (hcop : ∀ P ∈ tuples, Pairwise fun i j => IsCoprime (P i) (P j))
    (hunit : ∀ P ∈ tuples, ∀ i, IsCoprime (P i) (axisDet τ π))
    (hT : ∀ P ∈ tuples, (∏ i, P i).natDegree = T) (hm : T ≤ m)
    (hdegπ : π.natDegree + 2 * m ≤ n + 1) (hdegτ : τ.natDegree + 2 * m ≤ n + 1) :
    wAvg (fun x : degreeLT K n => witnessCount tuples π h (monicOfDegLT n x).1 *
      witnessCount tuples τ h (monicOfDegLT n x).1) =
      (tuples.card / (qK K : ℝ)^T)^2 := by
  have hinv (x : degreeLT K n) (w : degreeLT K m) :
      witnessCount tuples π h (monicOfDegLT n (x + axisShiftEl π hdegπ w)).1 =
        witnessCount tuples π h (monicOfDegLT n x).1 := by
    rw [monicOfDegLT_add]
    exact witnessCount_axis_invariant tuples π h _ _
  rw [witnessCount_weighted_mean tuples τ π h hmon hcop hunit hT hm hdegπ _ hinv,
    witnessCount_mean tuples π τ h hmon hcop (fun P hP i => by
      rw [axisDet_symm π τ]; exact hunit P hP i) hT hm hdegτ, sq]

end SuperPolyChar2.Part39b
