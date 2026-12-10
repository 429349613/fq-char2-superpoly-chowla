import SuperPolyChar2.Part44a4LiouvilleWalsh
import SuperPolyChar2.Part46j2SmallTypeI
import SuperPolyChar2.Part47cDirichletInput

/-! # Small-conductor cancellation from the one-point Walsh estimates

Each progression is bounded by an additive-character average. An arbitrary
bounded complex weight on residues then costs at most one factor equal to
the number of residues. This argument also applies to imprimitive characters
multiplied by further coprimality restrictions.
-/
namespace SuperPolyChar2.Part48d
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part30a
open Part32d Part34 Part39a Part41j Part41k Part44a Part46f Part46j2 Part47c
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

/-- Every individual additive class costs exactly the full-space Walsh
budget. The exponent can approach the common Möbius and Liouville endpoint. -/
theorem class_cancellation {δ : ℝ} (hδ : 0<δ) (lim : δ<1/74) :
    ∀ᶠ n : ℕ in atTop, ∀ (M r : K[X]), M.Monic → ∀ f : K[X]→ℤ,
    (f=muK ∨ f=lambdaK) →
      |(classSum f n M r 0:ℝ)| ≤ (qK K:ℝ)^n*(qK K:ℝ)^(-δ*n) := by
  obtain ⟨u,hu,hu'⟩ := exists_between lim
  obtain ⟨C,hC,hl⟩ := one_point_liouville_walsh (K:=K) (hδ.trans hu) hu'
  have ht := absorb_q_polynomial (q:=(qK K:ℝ)) (a:=u) (δ:=δ) (C:=C)
    (by linarith [qK_cast_ge_two (K:=K)]) hu hC 0
  filter_upwards [one_point_walsh (K:=K) lim,ht,eventually_ge_atTop 1] with n mu pay hn
  intro M r hm f hf
  apply class_of_walsh _ _ _ _ _ hm
  intro χ
  rcases hf with rfl|rfl
  · have H := mu (fun _ : Fin 1 => (0:K[X])) (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ => by simp;omega) χ
    rw [←singleMu_eq] at H
    simpa only [singleMuWalshCorrK,add_zero,wAvg,card_monicDegK,Nat.cast_pow,one_div_mul_eq_div] using H
  · simp only [pow_zero,mul_one] at pay
    have H := (hl n χ).trans pay
    simpa only [liouvilleWalshCorrK,add_zero,wAvg,card_monicDegK,Nat.cast_pow,one_div_mul_eq_div,
      show lamK (K:=K)=lambdaK (K:=K) by rfl] using H

/-- Uniform estimate for any one-bounded complex weight constant on
residues modulo M. The degree loss is displayed before absorption. -/
theorem periodic_cancellation {δ : ℝ} (hδ : 0<δ) (lim : δ<1/74) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : K[X]), M.Monic → ∀ W : K[X]→ℂ,
      (∀ a, ‖W a‖≤1) → (∀ a b, M∣a-b → W a=W b) → ∀ f : K[X]→ℤ,
      (f=muK ∨ f=lambdaK) →
        ‖∑ F : MonicDegK K n,W F.1*(f F.1:ℂ)‖ ≤
          (qK K:ℝ)^M.natDegree*((qK K:ℝ)^n*(qK K:ℝ)^(-δ*n)) := by
  classical
  filter_upwards [class_cancellation (K:=K) hδ lim] with n hc
  intro M hm W hW per f hf
  let res (F : MonicDegK K n) : degreeLT K M.natDegree :=
    ⟨F.1%ₘM,mem_degreeLT.mpr (by rw [←degree_eq_natDegree hm.ne_zero];exact degree_modByMonic_lt _ hm)⟩
  have iffR (F : MonicDegK K n) (r : degreeLT K M.natDegree) : res F=r ↔ M∣F.1-r.1 := by
    have fix : r.1%ₘM=r.1 := (modByMonic_eq_self_iff hm).mpr
      (by rw [degree_eq_natDegree hm.ne_zero]; exact mem_degreeLT.mp r.2)
    rw [←modByMonic_eq_zero_iff_dvd hm,sub_modByMonic,fix,sub_eq_zero]
    exact Subtype.ext_iff
  rw [←sum_fiberwise_of_maps_to (t:=univ) (g:=res) (fun _ _ => mem_univ _)]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _r : degreeLT K M.natDegree, (qK K:ℝ)^n*(qK K:ℝ)^(-δ*n) := sum_le_sum fun r _ => by
      have he : (∑ F ∈ univ.filter (fun F => res F=r), W F.1*(f F.1:ℂ)) =
          W r.1*(classSum f n M r.1 0:ℂ) := by
        simp only [classSum,monics,sum_image (fun a _ b _ e => Subtype.ext e),add_zero,
          Int.cast_sum,Int.cast_ite,Int.cast_zero,mul_sum,Finset.sum_filter,mul_ite,mul_zero]
        apply sum_congr rfl
        intro F _
        by_cases H : res F=r
        · simp [H,(iffR F r).mp H,per _ _ ((iffR F r).mp H)]
        · simp [H,mt (iffR F r).mpr H]
      rw [he,norm_mul]
      have nz := norm_nonneg ((classSum f n M r.1 0:ℤ):ℂ)
      apply (mul_le_of_le_one_left nz (hW _)).trans
      simpa using hc M r.1 hm f hf
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,card_degreeLTK,Nat.cast_pow]

/-- The entire sum with lifted conductor degree at most n/200 saves a
factor q^(n/125). Both bounds are uniform over the field's monic moduli
and all bounded residue weights at the same degree threshold. -/
theorem small_modulus {K : Type*} [Field K] [Fintype K] [CharP K 2] :
    ∀ᶠ n : ℕ in atTop, ∀ M : K[X], M.Monic → 200*M.natDegree≤n →
      ∀ W : K[X]→ℂ, (∀ a, ‖W a‖≤1) → (∀ a b, M∣a-b → W a=W b) →
      ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
      ‖∑ F : MonicDegK K n,W F.1*(f F.1:ℂ)‖ ≤ (qK K:ℝ)^n*(qK K:ℝ)^(-(n:ℝ)/125) := by
  filter_upwards [periodic_cancellation (K:=K) (δ:=13/1000) (by norm_num) (by norm_num)] with n H
  intro M hm dM W hw hp f hf
  apply (H M hm W hw hp f hf).trans
  let q := (qK K:ℝ)
  have hq : 0<q := qK_cast_pos
  have q1 : 1≤q := by dsimp only [q];linarith [qK_cast_ge_two (K:=K)]
  change q^M.natDegree*(q^n*q^(-(13/1000:ℝ)*n))≤q^n*q^(-(n:ℝ)/125)
  rw [mul_left_comm,←Real.rpow_natCast q M.natDegree,←Real.rpow_add hq]
  have dm : 200*(M.natDegree:ℝ) ≤ n := by exact_mod_cast dM
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q1 (by linarith)) (pow_pos hq _).le

/-- Imposing a further coprimality condition does not change the periodic
argument. It suffices for the conductor and the mask modulus both to divide
the same small M; no primitivity or squarefreeness of either is required. -/
theorem masked_character_cancellation :
    ∀ᶠ n : ℕ in atTop, ∀ {M m ℓ : K[X]}, M.Monic → m∣M → ℓ∣M → 200*M.natDegree≤n →
      ∀ χ : PolynomialCharacter m, ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
      ‖∑ F : MonicDegK K n, (if IsCoprime F.1 ℓ then χ.value F.1 else 0)*(f F.1:ℂ)‖ ≤
        (qK K:ℝ)^n*(qK K:ℝ)^(-(n:ℝ)/125) := by
  classical
  filter_upwards [small_modulus (K:=K)] with n H
  intro M m ℓ hm dm dℓ dn χ f hf
  apply H M hm dn (fun a => if IsCoprime a ℓ then χ.value a else 0) _ _ f hf
  · intro a
    split_ifs
    · rw [χ.norm_eq];split_ifs <;> norm_num
    · simp
  · intro a b eqn
    have val := χ.periodic _ _ (dm.trans eqn)
    obtain ⟨t,ht⟩ := dℓ.trans eqn
    have ab : a=b+ℓ*t := by linear_combination ht
    have cop : IsCoprime a ℓ ↔ IsCoprime b ℓ := by
      rw [ab]
      exact ⟨fun h => h.of_add_mul_left_left,fun ⟨u,v,e⟩ =>
        ⟨u,v-u*t,by linear_combination e⟩⟩
    simp only [cop,val]

end SuperPolyChar2.Part48d
