import SuperPolyChar2.Part48a4LargePrimeVaughan
import SuperPolyChar2.Part48g3CombinedPrimeBound
import SuperPolyChar2.Part48g2ShiftedPrimeRows
import SuperPolyChar2.Part48h2SignedBlocks

/-! # Prime-averaged Type I in characteristic two

The external prime is the only modulus varied in the large sieve. The other
modulus is fixed while this sieve is applied and counted at its exact degree.
-/

namespace SuperPolyChar2.Part49d

open Filter Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part47a Part47c Part47e Part47j Part47k Part48a Part48b Part48g Part48h Part49c
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Each small modulus has a single reduced degree, common to all large
prime moduli and independent of every character in the large sieve. -/
theorem large_mark_rows {h : K[X]} (hh : h≠0) : LargeMarkRows h := by
  obtain ⟨n₀,base⟩ := eventually_atTop.mp (Part48g3.combined_prime_bound (K:=K))
  filter_upwards [eventually_ge_atTop (1000*(h.natDegree+1)+n₀)] with n hn
  intro D l hl hD room d hd hdl f hf
  obtain ⟨N,m,g,a,Nn,nN,hm,hg,dg,ha,cp,H⟩ := Part48g2.fixed_small_modulus_reduction
    (n:=n) (D:=D) hd hh f hf (by omega) (by omega : h.natDegree<D) (by omega : d.natDegree<D)
  refine ⟨N,by omega,Nn,(sum_le_sum fun P _ => H P).trans ?_⟩
  have dd : (g*m).natDegree ≤ l := dg.trans_eq hdl
  exact base N (by omega) (D:=D) (l:=l) hm hg dd (by omega) (by omega) ha cp f hf

/-- The signed Bonferroni rows with logarithmic distance from half degree. -/
theorem marked_typeI {h : K[X]} (hh : h≠0) :
    ∀ᶠ n : ℕ in atTop, ∀ z k D l : ℕ, 200*l≤n →
      D+l+bvMargin (qK K) n+h.natDegree≤n/2 →
      ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
      |∑ P ∈ monicIrredFinsetK K D, ∑ d ∈ smallModuli K z k l,
        smallSign d*(progressionSum n (P*d) h f:ℝ)| ≤
        28*(n:ℝ)^3*(qK K:ℝ)^(n-bvMargin (qK K) n) :=
  signed_blocks_of_large_rows (large_mark_rows hh)

/-- Normalization for the marked rows on the exact sieve schedule. -/
theorem scheduled_marked_rows {h : K[X]} (hh : h≠0) :
    ∀ᶠ n : ℕ in atTop, ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
      ∀ D∈Icc (Part47f.roughCut n) (topMark (qK K) h.natDegree n),
      ∀ l∈range (depth n*cutoff (qK K) n+1),
      |∑ P ∈ monicIrredFinsetK K D, ∑ d ∈ smallModuli K (cutoff (qK K) n) (depth n) l,
        smallSign d*(progressionSum n (P*d) h f:ℝ)| ≤ (qK K:ℝ)^n/(n:ℝ)^7 := by
  filter_upwards [marked_typeI hh, polynomial_block_absorption (two_le_qK (K:=K)),
    (fast_geometry (two_le_qK (K:=K)) h.natDegree).choose_spec.2] with n H absorb geom
  intro f hf D hD l hl
  have top := (mem_Icc.mp hD).2
  have short : l ≤ modulusBudget (qK K) n := by
    dsimp only [modulusBudget];have := mem_range.mp hl;omega
  have total := geom.2.2.2.2.2.1
  have tiny := geom.2.2.2.2.2.2.1
  exact (H _ _ D l (by omega) (by omega) f hf).trans absorb

end SuperPolyChar2.Part49d
