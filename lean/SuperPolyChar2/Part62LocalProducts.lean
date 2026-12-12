import SuperPolyChar2.Part62LocalEvents
import SuperPolyChar2.Part55UniversalMertens

/-!
# The two conditional Euler products

At primes of degree at least b the local survival density is 1 - 2/|p|.
It is bounded by the square of the ordinary density. Multiplying by
the Mertens product below b restores the missing second factors.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter Part46a Part46f Part46h1 Part46i Part55SwitchProfile
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section

/-- One ordinary Euler factor below b completes the square. -/
theorem local_euler_product {S b : ℕ} (hb : b ≤ S) :
    localEuler S b * universalMertensProduct K b ≤ (universalMertensProduct K S)^2 := by
  have he : allPlaces K b = (allPlaces K S).filter (fun p => p.natDegree < b) := by
    ext p
    rw [mem_filter,mem_allPlaces,mem_allPlaces]
    exact ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2.trans_le hb⟩,h.2.2⟩,
      fun h => ⟨h.1.1,h.1.2.1,h.2⟩⟩
  unfold localEuler universalMertensProduct
  rw [he, prod_filter, ← prod_mul_distrib, ← prod_pow]
  apply prod_le_prod₀
  · intro p hp
    have h := sub_nonneg.mpr (local_prob_le hp b)
    apply mul_nonneg h
    split
    · rename_i hl
      simpa only [localProb,localTag,ite_eq_right hl.not_ge,zero_mul,zero_add] using h
    · exact zero_le_one
  · intro p _
    by_cases h : p.natDegree < b
    · simp [h,localProb,localTag,h.not_ge,sq]
    · simp only [ite_eq_right h, localProb, localTag, ite_eq_left (le_of_not_gt h), one_mul, mul_one]
      nlinarith only [sq_nonneg (residueRecip p)]

/-- A common numerical constant for both the one-residue and two-residue counts. -/
def localScale (c : ℝ) : ℝ := 2*(c+1)^2/c + 1

private theorem local_euler_bound {S b : ℕ} {c : ℝ} (hc : 0 < c)
    (hs : 0 < S) (hb : b ≤ S)
    (hl : c/2 ≤ (b:ℝ) * universalMertensProduct K b)
    (hu : (S:ℝ) * universalMertensProduct K S ≤ c+1) :
    localEuler S b ≤ (2*(c+1)^2/c) * b / (S:ℝ)^2 := by
  have he := local_euler_product hb
  have h0 := local_euler_nonneg S b
  have hs' : (0:ℝ) < S := by exact_mod_cast hs
  have hsieve := Part55UniversalMertens.universal_positive (K:=K) S
  have hsq := pow_le_pow_left₀ (mul_pos hs' hsieve).le hu 2
  rw [le_div_iff₀ (by positivity : (0:ℝ) < (S:ℝ)^2), div_mul_eq_mul_div, le_div_iff₀ hc]
  calc
    _ ≤ localEuler S b * (S:ℝ)^2 * (2 * (b * universalMertensProduct K b)) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h0 (by positivity))
    _ = (localEuler S b * universalMertensProduct K b) * (S:ℝ)^2 * (2*b) := by ring
    _ ≤ (universalMertensProduct K S)^2 * (S:ℝ)^2 * (2*b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity)
    _ = ((S:ℝ) * universalMertensProduct K S)^2 * (2*b) := by ring
    _ ≤ (c+1)^2 * (2*b) := mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = _ := by ring

private theorem local_small_error {S b n : ℕ} (hb : 1 ≤ b) (hbs : b ≤ S)
    (hs : S ≤ n) : 1 / ((n:ℝ)+1)^3 ≤ (b:ℝ) / (S:ℝ)^2 := by
  have hs' : (1:ℝ) ≤ S := by exact_mod_cast hb.trans hbs
  have hn : (S:ℝ) ≤ n := by exact_mod_cast hs
  have hS : (0:ℝ) < S := by linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h : (S:ℝ)^2 ≤ ((n:ℝ)+1)^3 :=
    (pow_le_pow_left₀ hS.le (by linarith : (S:ℝ) ≤ n+1) 2).trans
      (pow_le_pow_right₀ (by linarith) (by decide))
  exact mul_le_mul (by exact_mod_cast hb) h (by positivity) (by positivity)

/-- A conditional survivor count on one monic layer. -/
theorem local_survivor_bound {n S b k N : ℕ} {c : ℝ}
    (hc : 0 < c) (hb : 3 ≤ b) (hbs : b ≤ S) (hs : S ≤ n) (hk : k*S ≤ N)
    (hl : c/2 ≤ (b:ℝ) * universalMertensProduct K b)
    (hu : (S:ℝ) * universalMertensProduct K S ≤ c+1)
    (hf : (3 * (1+Real.log n))^k / k.factorial ≤ 1 / ((n:ℝ)+1)^3)
    {B : Pol} (hB : B ≠ 0) (hr : Rough S B) :
    (∑ A ∈ monics K N, localSurvivor S b B A) ≤
      (2:ℝ)^N * (localScale c * b / (S:ℝ)^2) := by
  refine (local_box_sieve (by omega) hs hb hk hB hr).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (add_le_add (local_euler_bound hc (by omega) hbs hl hu)
    (hf.trans (local_small_error (by omega : 1 ≤ b) hbs hs))).trans_eq
  unfold localScale
  ring

/-- The ordinary rough count is the special case with no second residue. -/
theorem local_rough_bound {n S k N : ℕ} {c : ℝ} (hc : 0 < c)
    (hs : 3 ≤ S) (hsn : S ≤ n) (hk : k*S ≤ N)
    (hl : c/2 ≤ (S:ℝ) * universalMertensProduct K S)
    (hu : (S:ℝ) * universalMertensProduct K S ≤ c+1)
    (hf : (3 * (1+Real.log n))^k / k.factorial ≤ 1 / ((n:ℝ)+1)^3) :
    (∑ B ∈ monics K N, rwgt S B) ≤ (2:ℝ)^N * (localScale c * S / (S:ℝ)^2) := by
  have hr : Rough S (1:Pol) := by simp [Rough]
  exact (sum_le_sum fun B hB => local_single_le hs (mem_monic_layer.mp hB).1.ne_zero).trans
    (local_survivor_bound hc hs le_rfl hsn hk hl hu hf one_ne_zero hr)

/-- Both loose Mertens bounds use the same positive limiting constant. -/
theorem local_mertens_window :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ z : ℕ in atTop,
      c/2 ≤ (z:ℝ) * universalMertensProduct K z ∧
      (z:ℝ) * universalMertensProduct K z ≤ c+1 := by
  let c := Real.exp (-Real.eulerMascheroniConstant)
  have hc : 0 < c := Real.exp_pos _
  have H := Part55UniversalMertens.universal_mertens (K:=K)
  refine ⟨c,hc,?_⟩
  filter_upwards [H.eventually (lt_mem_nhds (show c/2 < c by linarith)),
    H.eventually (gt_mem_nhds (show c < c+1 by linarith))] with z h1 h2
  exact ⟨h1.le,h2.le⟩

end
end SuperPolyChar2.Part62
