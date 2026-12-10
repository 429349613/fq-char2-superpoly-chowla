import SuperPolyChar2.Part42oaFieldSparse
import SuperPolyChar2.Part42r8NarrowEndpoint
import SuperPolyChar2.Part42z6NarrowLiouvilleEndpoint

/-! # Prime-pair averages from the exponential fixed-slope bounds -/
namespace SuperPolyChar2.Part42o
open Polynomial Finset Filter Char2Chowla.Part27a1
open Part32d Part37k Part39a Part42q Part42r
open scoped Classical Topology
private abbrev F := ZMod 2
noncomputable local instance sparseMonic (n : ℕ) : Fintype (MonicDegK F n) := fintypeMonicDegK F n

/-- The diagonal costs only the square root of the two inverse prime densities. -/
theorem primeKernelMean_sparse_of_pairs (f : F[X]→ℤ)
    {C : ℝ} (hC : 0<C) (H : NarrowPairEstimateFor f C 40000) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B → 20*B≤n →
      ∀ h : F[X], binaryHeight n A B h →
      ∀ G : F[X]→F[X]→ℝ, (∀ a b, |G a b|≤1) →
      (∀ i j : MonicDegK F B,
        |wAvg (fun a : MonicDegK F A => G a.1 i.1*G a.1 j.1)| ≤
        |wAvg (fun a : MonicDegK F A => (f (i.1*a.1+h):ℝ)*(f (j.1*a.1+h):ℝ))|) →
      |primeKernelMean G A B| ≤ 2*Real.sqrt ((A:ℝ)*B)/Real.sqrt ((2:ℝ)^B)+(2:ℝ)^(-c*n) := by
  have hp : Part42u.NarrowPairEstimateFor f C 40000 := by
    simpa only [Part42u.NarrowPairEstimateFor,Part42r.NarrowPairEstimateFor,
      show qK F=2 by decide,Nat.cast_ofNat] using H
  have h := field_primeKernelMean_sparse_of_pairs f hC hp
  simpa only [Part42u.lowOrUpper,binaryHeight,show qK F=2 by decide,Nat.cast_ofNat] using h

theorem primePairMean_sparse_of_pairs (f : F[X]→ℤ) (hf : ∀ x, |f x|≤1)
    {C : ℝ} (hC : 0<C) (H : NarrowPairEstimateFor f C 40000) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B → 20*B≤n →
      ∀ h : F[X], binaryHeight n A B h →
      |primePairMean f h A B| ≤ 2*Real.sqrt ((A:ℝ)*B)/Real.sqrt ((2:ℝ)^B)+(2:ℝ)^(-c*n) := by
  obtain ⟨c,hc,H'⟩ := primeKernelMean_sparse_of_pairs f hC H
  refine ⟨c,hc,?_⟩
  filter_upwards [H'] with n hn A B hB hshort h hheight
  exact hn A B hB hshort h hheight (fun a b => (f (b*a+h):ℝ))
    (fun a b => by exact_mod_cast hf (b*a+h)) (fun _ _ => le_rfl)

theorem primePairMean_sparse_mobius :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B → 20*B≤n →
      ∀ h : F[X], binaryHeight n A B h →
      |primePairMean muK h A B|≤2*Real.sqrt ((A:ℝ)*B)/Real.sqrt ((2:ℝ)^B)+(2:ℝ)^(-c*n) :=
  primePairMean_sparse_of_pairs muK abs_muK_le_one (by norm_num) (narrow_mobius_pairs 40000 (by decide))

theorem primePairMean_sparse_liouville :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B → 20*B≤n →
      ∀ h : F[X], binaryHeight n A B h →
      |primePairMean lambdaK h A B|≤2*Real.sqrt ((A:ℝ)*B)/Real.sqrt ((2:ℝ)^B)+(2:ℝ)^(-c*n) := by
  apply primePairMean_sparse_of_pairs lambdaK _ (by norm_num : (0:ℝ)<5324) (Part42z.narrow_liouville_pairs 40000 (by decide))
  intro x
  unfold lambdaK;split_ifs <;> simp [abs_pow]

end SuperPolyChar2.Part42o
