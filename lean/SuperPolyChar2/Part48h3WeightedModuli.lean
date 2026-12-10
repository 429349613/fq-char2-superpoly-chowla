import SuperPolyChar2.Part48h2SignedBlocks

/-! # Uniform real weights on arbitrary sets of short moduli -/

namespace SuperPolyChar2.Part48h

open Finset Filter Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part46j2 Part47a Part49c
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

omit [CharP K 2] in
private theorem class_progression_eq (n : ℕ) (m h : K[X]) (f : K[X]→ℤ) :
    classSum f n m h 0 = progressionSum n m h f := by
  classical
  unfold classSum progressionSum
  simp only [monics,sum_image (fun a _ b _ eq => Subtype.ext eq),add_zero]
  rw [←sum_filter]
  exact Finset.sum_subtype _ (p:=fun a : MonicDegK K n => m∣a.1-h)
    (fun _ => by simp) (fun a => f a.1)

omit [CharP K 2] in
private theorem layer_card_bound {l : ℕ} (S : Finset K[X]) (sub : S ⊆ monics K l) :
    S.card ≤ qK K^l := by
  classical
  apply (card_le_card sub).trans_eq
  simp [monics, card_image_of_injective _ Subtype.val_injective,card_monicDegK]

/-- Degree-D by degree-l Bombieri--Vinogradov block with arbitrary
signed unit weights, including upper and lower sieve weights. The
bound is uniform over subsets of the full monic degree-l layer. -/
theorem arbitrary_signed_blocks {h : K[X]} (large : LargeMarkRows h) :
    ∀ᶠ n : ℕ in atTop, ∀ D l : ℕ, 200*l≤n →
      D+l+bvMargin (qK K) n+h.natDegree≤n/2 →
      ∀ (S : Finset K[X]), S⊆monics K l → ∀ w : K[X]→ℝ, (∀ d∈S, |w d|≤1) →
      ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
      |∑ P ∈ monicIrredFinsetK K D, ∑ d ∈ S, w d*(progressionSum n (P*d) h f:ℝ)| ≤
        28*(n:ℝ)^3*(qK K:ℝ)^(n-bvMargin (qK K) n) := by
  classical
  filter_upwards [large,margin_eventually (qK K) (two_le_qK (K:=K)),
    Part48d.class_cancellation (K:=K) (δ:=13/1000) (by norm_num) (by norm_num),
    eventually_ge_atTop 1] with n big margin small hn
  intro D l hl room S sub w hw f hf
  let Δ := bvMargin (qK K) n
  let q : ℝ := qK K
  let ps := monicIrredFinsetK K D
  have qpos : 0<q := qK_cast_pos (K:=K)
  have q1 : 1≤q := (by norm_num : (1:ℝ)≤2).trans (qK_cast_ge_two (K:=K))
  have hmod d (mem : d∈S) := Part46h1.mem_monic_layer.mp (sub mem)
  have SC := layer_card_bound S sub
  by_cases hd : 3*n≤500*D
  · have ex (d : K[X]) (hd' : d∈S) := big D l hl hd room d (hmod d hd').1 (hmod d hd').2 f hf
    let N (d : K[X]) := if mem : d∈S then (ex d mem).choose else n
    have spec d (mem : d∈S) : n-h.natDegree≤N d ∧ N d≤n ∧
        (∑ P ∈ ps, |(progressionSum n (P*d) h f:ℝ)|) ≤ fixedModulusCap q (N d) D l := by
      simpa only [N,dite_eq_left mem] using (ex d mem).choose_spec
    exact fixed_degree_block ps S N w _ (two_le_qK (K:=K)) SC hn room hl hd margin
      (fun d mem => ⟨(spec d mem).1,(spec d mem).2.1⟩) hw (fun d mem => (spec d mem).2.2)
  · let V := q^n*q^(-(13/1000:ℝ)*n)
    have V0 : 0≤V := by dsimp only [V]; positivity
    have PC : ps.card≤qK K^D := layer_card_bound ps (fun p hp =>
      Part46h1.mem_monic_layer.mpr ⟨(mem_monicIrredFinsetK_iff.mp hp).1,(mem_monicIrredFinsetK_iff.mp hp).2.2⟩)
    have ht (P) (pP : P∈ps) (d) (pd : d∈S) :
        |w d*(progressionSum n (P*d) h f:ℝ)|≤V := by
      rw [abs_mul,←class_progression_eq]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw d pd)).trans
        (small (P*d) h ((mem_monicIrredFinsetK_iff.mp pP).1.mul (hmod d pd).1) f hf)
    have b : (ps.card:ℝ)*(S.card:ℝ)≤q^(D+l) := by
      rw [pow_add]
      dsimp only [q]
      exact_mod_cast Nat.mul_le_mul PC SC
    have size : 1000*(D+l)≤11*n := by omega
    have Δn : 1000*Δ≤n := margin
    have Δn' : Δ≤n := by omega
    have r1 : 1000*((D:ℝ)+l)≤11*n := by exact_mod_cast size
    have r2 : 1000*(Δ:ℝ)≤n := by exact_mod_cast Δn
    have e : ((D+l:ℕ):ℝ)+(n:ℝ)+(-(13/1000:ℝ)*n)≤(n-Δ:ℕ) := by
      rw [Nat.cast_sub Δn',Nat.cast_add]; linarith
    have rate := Real.rpow_le_rpow_of_exponent_le q1 e
    rw [Real.rpow_add qpos, Real.rpow_add qpos,Real.rpow_natCast,Real.rpow_natCast,
      Real.rpow_natCast] at rate
    calc
      _ ≤ ∑ P ∈ ps,∑ d ∈ S,|w d*(progressionSum n (P*d) h f:ℝ)| :=
        (abs_sum_le_sum_abs ..).trans (sum_le_sum fun P _ => abs_sum_le_sum_abs ..)
      _ ≤ ∑ _P ∈ ps, ∑ _d ∈ S,V := sum_le_sum fun P pP => sum_le_sum fun d pd => ht P pP d pd
      _ = ((ps.card:ℝ)*S.card)*V := by simp [nsmul_eq_mul,mul_assoc]
      _ ≤ q^(D+l)*V := mul_le_mul_of_nonneg_right b V0
      _ ≤ q^(n-Δ) := by dsimp only [V]; rw [←mul_assoc]; exact rate
      _ ≤ _ := by
        have one : (1:ℝ)≤(n:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hn)
        exact le_mul_of_one_le_left (pow_nonneg qpos.le _) (by linarith)

/-- Convenient fixed-margin inverse-power version of the same result. -/
theorem arbitrary_signed_blocks_inverse {h : K[X]} (large : LargeMarkRows h) :
    ∀ᶠ n : ℕ in atTop, ∀ D l : ℕ, 200*l≤n →
      D+l+bvMargin (qK K) n+h.natDegree≤n/2 →
      ∀ (S : Finset K[X]), S⊆monics K l → ∀ w : K[X]→ℝ, (∀ d∈S, |w d|≤1) →
      ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
      |∑ P ∈ monicIrredFinsetK K D, ∑ d ∈ S, w d*(progressionSum n (P*d) h f:ℝ)| ≤
        (qK K:ℝ)^n/(n:ℝ)^7 := by
  filter_upwards [arbitrary_signed_blocks large,polynomial_block_absorption (two_le_qK (K:=K))] with n H A
  intro D l hl room S sub w hw f hf
  exact (H D l hl room S sub w hw f hf).trans A

/-- The degree-layer bound in the n^(7/2) normalization, for either sign. -/
theorem arbitrary_signed_blocks_seven_halves {h : K[X]} (large : LargeMarkRows h) :
    ∀ᶠ n : ℕ in atTop, ∀ D l : ℕ, 200*l≤n →
      D+l+bvMargin (qK K) n+h.natDegree≤n/2 →
      ∀ (S : Finset K[X]), S⊆monics K l → ∀ w : K[X]→ℝ, (∀ d∈S, |w d|≤1) →
      ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
      |∑ P ∈ monicIrredFinsetK K D, ∑ d ∈ S, w d*(progressionSum n (P*d) h f:ℝ)| ≤
        28*(n:ℝ)^(7/2:ℝ)*(qK K:ℝ)^(n-bvMargin (qK K) n) := by
  filter_upwards [arbitrary_signed_blocks large,eventually_ge_atTop 1] with n bound hn
  intro D l hl room S sub w hw f hf
  apply (bound D l hl room S sub w hw f hf).trans
  have he : (n:ℝ)^3≤(n:ℝ)^(7/2:ℝ) := by
    rw [←Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
    norm_num
  gcongr

end SuperPolyChar2.Part48h
