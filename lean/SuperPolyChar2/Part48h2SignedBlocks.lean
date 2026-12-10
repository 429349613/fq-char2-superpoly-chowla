import SuperPolyChar2.Part48hDegreeAggregation
import SuperPolyChar2.Part48d2PrincipalMark
import SuperPolyChar2.Part49c4FastTypeIMass

/-! # Signed fixed-degree blocks and the full scheduled Type I mass -/

namespace SuperPolyChar2.Part48h

open Finset Filter Polynomial Char2Chowla.Part27a1
open Part46f Part46j2 Part47a Part47e Part49c
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

/-- The small-prime cutoff used later in Buchstab's identity is absent
from the row condition. The short factor can be any monic of degree l. -/
def LargeMarkRows (h : K[X]) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ D l : ℕ, 200*l≤n → 3*n≤500*D →
    D+l+bvMargin (qK K) n+h.natDegree≤n/2 →
    ∀ d : K[X], d.Monic → d.natDegree=l → ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
    ∃ N : ℕ, n-h.natDegree≤N ∧ N≤n ∧
      (∑ P ∈ monicIrredFinsetK K D, |(progressionSum n (P*d) h f:ℝ)|) ≤
        fixedModulusCap (qK K) N D l

omit [CharP K 2] in
private theorem small_moduli_card (z k l : ℕ) : (smallModuli K z k l).card ≤ qK K^l := by
  classical
  have sub : smallModuli K z k l ⊆ monics K l := by
    intro d hd
    obtain ⟨hm,_,dg,_⟩ := small_modulus_properties hd
    exact mem_image.mpr ⟨⟨d,hm,dg⟩,mem_univ _,rfl⟩
  apply (card_le_card sub).trans_eq
  simp [monics, card_image_of_injective _ Subtype.val_injective,card_monicDegK]

/-- A complete fixed-degree estimate. All small cutoffs z and truncation
depths k are permitted, with no lower bound on the mark degree D. -/
theorem signed_blocks_of_large_rows {h : K[X]} (large : LargeMarkRows h) :
    ∀ᶠ n : ℕ in atTop, ∀ z k D l : ℕ, 200*l≤n →
      D+l+bvMargin (qK K) n+h.natDegree≤n/2 →
      ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
      |∑ P ∈ monicIrredFinsetK K D, ∑ d ∈ smallModuli K z k l,
        smallSign d*(progressionSum n (P*d) h f:ℝ)| ≤
        28*(n:ℝ)^3*(qK K:ℝ)^(n-bvMargin (qK K) n) := by
  classical
  filter_upwards [large,margin_eventually (qK K) (two_le_qK (K:=K)),
    Part48d2.small_marked_block (K:=K),eventually_ge_atTop 1] with n big m small hn
  intro z k D l hl room f hf
  let Δ := bvMargin (qK K) n
  have qge := qK_cast_ge_two (K:=K)
  by_cases hd : 3*n≤500*D
  · let S := smallModuli K z k l
    have ex (d : K[X]) (mem : d∈S) := big D l hl hd room d (small_modulus_properties mem).1
      (small_modulus_properties mem).2.2.1 f hf
    let N (d : K[X]) := if mem : d∈S then (ex d mem).choose else n
    have spec (d : K[X]) (mem : d∈S) : n-h.natDegree≤N d ∧ N d≤n ∧
        (∑ P ∈ monicIrredFinsetK K D, |(progressionSum n (P*d) h f:ℝ)|) ≤
        fixedModulusCap (qK K) (N d) D l := by
      simpa only [N,dite_eq_left mem] using (ex d mem).choose_spec
    exact fixed_degree_block _ S N smallSign (fun P d => (progressionSum n (P*d) h f:ℝ))
      (two_le_qK (K:=K)) (small_moduli_card ..) hn room hl hd m
      (fun d mem => ⟨(spec d mem).1,(spec d mem).2.1⟩)
      (fun d _ => (smallSign_abs d).le) (fun d mem => (spec d mem).2.2)
  · apply (small z k D l (by omega) h f hf).trans
    change (qK K:ℝ)^n*(qK K:ℝ)^(-(n:ℝ)/500) ≤ 28*(n:ℝ)^3*(qK K:ℝ)^(n-Δ)
    have he : (n:ℝ)+(-(n:ℝ)/500) ≤ (n-Δ:ℕ) := by
      have dm : 1000*Δ≤n := m
      rw [Nat.cast_sub (show Δ≤n by omega)]
      have e : 1000*(Δ:ℝ)≤n := by exact_mod_cast dm
      linarith
    have pow := Real.rpow_le_rpow_of_exponent_le (show 1≤(qK K:ℝ) by linarith) he
    rw [Real.rpow_add (qK_cast_pos (K:=K)),Real.rpow_natCast,Real.rpow_natCast] at pow
    apply pow.trans
    have one : (1:ℝ)≤(n:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hn)
    exact le_mul_of_one_le_left (by positivity) (by linarith)

/-- The same full signed rows at the traditional n^(7/2) scale. -/
theorem signed_blocks_seven_halves {h : K[X]} (large : LargeMarkRows h) :
    ∀ᶠ n : ℕ in atTop, ∀ z k D l : ℕ, 200*l≤n →
      D+l+bvMargin (qK K) n+h.natDegree≤n/2 →
      ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
      |∑ P ∈ monicIrredFinsetK K D, ∑ d ∈ smallModuli K z k l,
        smallSign d*(progressionSum n (P*d) h f:ℝ)| ≤
        28*(n:ℝ)^(7/2:ℝ)*(qK K:ℝ)^(n-bvMargin (qK K) n) := by
  filter_upwards [signed_blocks_of_large_rows large,eventually_ge_atTop 1] with n bound hn
  intro z k D l hl room f hf
  apply (bound z k D l hl room f hf).trans
  have he : (n:ℝ)^3≤(n:ℝ)^(7/2:ℝ) := by
    rw [←Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
    norm_num
  gcongr

/-- Fixed-shift Type I error on the full fast sieve schedule. -/
theorem fast_typeI_of_large_rows {h : K[X]} (large : LargeMarkRows h)
    {f : K[X]→ℤ} (hf : f=muK ∨ f=lambdaK) (ap : ElementaryAP f) :
    ∀ᶠ n : ℕ in atTop,
      roughTypeIMass K f h n (cutoff (qK K) n) (depth n) (Part47f.roughCut n)
        (topMark (qK K) h.natDegree n) ≤ (qK K:ℝ)^n / (n:ℝ)^4 := by
  filter_upwards [signed_blocks_of_large_rows large,
    polynomial_block_absorption (two_le_qK (K:=K)), rough_typeI_from_degree_pairs ap h,
    (fast_geometry (two_le_qK (K:=K)) h.natDegree).choose_spec.2] with n rows absorb combine geo
  apply combine _ _ (by have := geo.2.2.2.1; omega)
  intro D hD l hl
  have hd := (mem_Icc.mp hD).2
  have hl' : l ≤ modulusBudget (qK K) n := by
    dsimp only [modulusBudget]; have := mem_range.mp hl; omega
  have budget := geo.2.2.2.2.2.1
  have size := geo.2.2.2.2.2.2.1
  exact (rows _ _ D l (by omega) (by omega) f hf).trans absorb

end SuperPolyChar2.Part48h
