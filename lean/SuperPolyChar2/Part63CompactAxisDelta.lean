import SuperPolyChar2.Part63CompactLongAxis
import Mathlib.Tactic.Tauto

/-!
# Cost of deleting witness factors on the axis determinant

This isolates the finite deletion in S68 §2.3. All axes and all monic
short boxes are retained. We do not discard axes with a large common
factor; that separate pruning estimate is not used here.
-/
namespace SuperPolyChar2.Part63

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

variable {K : Type*} [Field K] [Fintype K] {J v k L : ℕ}
  {s Q Δ c : K[X]} {ρ : Fin J → ℕ}

omit [Fintype K] in
/-- A prime in a witness layer cannot distinguish the two multiplicities
of the common factor s. The change is exactly deletion at Δ. -/
private theorem axis_delta_mask {P : K[X]} (hp : Prime P) :
    ¬ P ∣ s*Q*Δ ↔ ¬ P ∣ s^2*Q ∧ ¬ P ∣ Δ := by
  rw [hp.dvd_mul,hp.dvd_mul,hp.dvd_mul, sq, hp.dvd_mul]
  tauto

private theorem axis_delta_sub (ρ : Fin J → ℕ) (s Q Δ : K[X]) :
    axisTuples ρ (s*Q*Δ) ⊆ axisTuples ρ (s^2*Q) := by
  intro p hp
  apply Fintype.mem_piFinset.mpr
  intro i
  obtain ⟨h,hd⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hp i)
  exact mem_filter.mpr ⟨h,
    ((axis_delta_mask (mem_monicIrredFinsetK.mp h).2.2.prime).mp hd).1⟩

private theorem axis_delta_mass {B : ℕ} {F : K[X]} (hF : IsMonicOfDegree F L)
    (hρ : ∀ i, 0 < ρ i) (hB : ∀ i, L / ρ i ≤ B) (s Q Δ : K[X]) :
    ‖axisDivisorCount ρ (s^2*Q) F - axisDivisorCount ρ (s*Q*Δ) F‖ ≤ (B:ℝ)^J := by
  let f := fun p : Fin J → K[X] => (∏ i, p i) ∣ F
  let S := (axisTuples ρ (s^2*Q)).filter f
  let T := (axisTuples ρ (s*Q*Δ)).filter f
  have hST : T ⊆ S := filter_subset_filter f (axis_delta_sub ρ s Q Δ)
  let A := fun i => (monicIrredFinsetK K (ρ i)).filter fun P => P ∣ F
  have hSA : S ⊆ Fintype.piFinset A := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_filter.mpr ⟨(mem_filter.mp (Fintype.mem_piFinset.mp h1 i)).1,
      (dvd_prod_of_mem p (mem_univ i)).trans h2⟩
  have hA (i : Fin J) : (A i).card ≤ B := by
    refine (Part33a.card_irred_dvd_le hF.monic.ne_zero (hρ i)).trans ?_
    rw [hF.natDegree_eq]
    exact hB i
  have hSTL : (S \ T).card ≤ B^J := by
    refine (card_le_card ((sdiff_subset : S \ T ⊆ S).trans hSA)).trans ?_
    rw [Fintype.card_piFinset]
    simpa using (Finset.prod_le_prod (s := univ) (f := fun i => (A i).card)
      (g := fun _ => B) (fun i _ => hA i))
  rw [axisDivisorCount, axisDivisorCount, sum_boole, sum_boole]
  change ‖(S.card : ℂ) - T.card‖ ≤ _
  rw [← Nat.cast_sub (card_le_card hST), ← card_sdiff_of_subset hST, Complex.norm_natCast]
  exact_mod_cast hSTL

/-- A single union, not a sum over degree indices. Distinct primes dividing
the determinant cost at most its degree even when ρ repeats a layer. -/
private def axisDeltaBad (ρ : Fin J → ℕ) (s Q Δ : K[X]) : Finset K[X] :=
  (univ.biUnion fun i => monicIrredFinsetK K (ρ i)).filter fun P => ¬ P ∣ s*Q ∧ P ∣ Δ

private theorem axis_delta_bad_facts {P : K[X]} (hP : P ∈ axisDeltaBad ρ s Q Δ) :
    P.Monic ∧ Irreducible P ∧ (∃ i, P.natDegree = ρ i) ∧ ¬ P ∣ s*Q ∧ P ∣ Δ := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hP
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
  obtain ⟨hm,hd,hp⟩ := mem_monicIrredFinsetK.mp hi
  exact ⟨hm,hp,⟨i,hd⟩,hb⟩

private theorem axis_delta_bad_count (ρ : Fin J → ℕ) (s Q : K[X]) (hΔ : Δ ≠ 0) :
    (axisDeltaBad ρ s Q Δ).card ≤ Δ.natDegree := by
  let B := axisDeltaBad ρ s Q Δ
  have hm : ∀ P ∈ B, P.Monic := fun _ hp => (axis_delta_bad_facts hp).1
  have hp : ∀ P ∈ B, Prime P := fun _ hx => (axis_delta_bad_facts hx).2.1.prime
  have hd : (∏ P ∈ B, P) ∣ Δ :=
    (prod_monic_primes_dvd_iff_K hm hp Δ).mpr fun _ hx =>
      (axis_delta_bad_facts hx).2.2.2.2
  calc
    B.card = ∑ _P ∈ B, (1:ℕ) := by simp
    _ ≤ ∑ P ∈ B, P.natDegree := sum_le_sum fun P hP =>
      (hm P hP).natDegree_pos.mpr (hp P hP).ne_one
    _ = (∏ P ∈ B, P).natDegree := (natDegree_prod_of_monic _ _ hm).symm
    _ ≤ Δ.natDegree := natDegree_le_of_dvd hd hΔ

private theorem axis_delta_no_loss {F : K[X]}
    (h : ∀ P ∈ axisDeltaBad ρ s Q Δ, ¬ P ∣ F) :
    axisDivisorCount ρ (s^2*Q) F = axisDivisorCount ρ (s*Q*Δ) F := by
  rw [axisDivisorCount, axisDivisorCount, sum_boole, sum_boole]
  apply congrArg (fun S : Finset (Fin J → K[X]) => (S.card : ℂ))
  refine Subset.antisymm ?_ (filter_subset_filter _ (axis_delta_sub ρ s Q Δ))
  intro p hp
  obtain ⟨hT,hF⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,hF⟩
  intro i
  obtain ⟨ha,hb⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hT i)
  have hpi := (mem_monicIrredFinsetK.mp ha).2.2.prime
  refine mem_filter.mpr ⟨ha,(axis_delta_mask hpi).mpr ⟨hb,fun hd => ?_⟩⟩
  have hsQ : ¬ p i ∣ s*Q := fun h' => hb (h'.trans (mul_dvd_mul (dvd_pow_self _ (by decide)) (dvd_refl Q)))
  exact h (p i) (mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,ha⟩,hsQ,hd⟩)
    ((dvd_prod_of_mem p (mem_univ i)).trans hF)

private theorem axis_delta_pointwise {B : ℕ} {F : K[X]} (hF : IsMonicOfDegree F L)
    (hρ : ∀ i, 0 < ρ i) (hB : ∀ i, L / ρ i ≤ B) (s Q Δ : K[X]) :
    ‖axisDivisorCount ρ (s^2*Q) F - axisDivisorCount ρ (s*Q*Δ) F‖^2 ≤
      ∑ P ∈ axisDeltaBad ρ s Q Δ, if P ∣ F then (B:ℝ)^(2*J) else 0 := by
  have hnn (P : K[X]) (_ : P ∈ axisDeltaBad ρ s Q Δ) :
      (0:ℝ) ≤ if P ∣ F then (B:ℝ)^(2*J) else 0 := by split <;> positivity
  by_cases h : ∀ P ∈ axisDeltaBad ρ s Q Δ, ¬ P ∣ F
  · rw [axis_delta_no_loss h, sub_self, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sum_nonneg hnn
  push Not at h
  obtain ⟨P,hP,hd⟩ := h
  refine le_trans ?_ (single_le_sum hnn hP)
  rw [ite_eq_left hd, mul_comm 2 J, pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (axis_delta_mass hF hρ hB s Q Δ) _

private theorem axis_delta_ap {P : K[X]}
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i ∧ ρ i ≤ k)
    (hP : P ∈ axisDeltaBad ρ s Q Δ) (c : K[X]) (B : ℕ) :
    (∑ U : MonicDegK K k, if P ∣ s*Q*U.val+c then (B:ℝ)^(2*J) else 0) ≤
      (qK K : ℝ)^k * (B:ℝ)^(2*J) / (qK K : ℝ)^v := by
  obtain ⟨hm,hp,⟨i,hi⟩,hne,_⟩ := axis_delta_bad_facts hP
  have hk : P.natDegree ≤ k := hi.le.trans (hρ i).2.2
  have hv : v ≤ P.natDegree := (hρ i).2.1.trans hi.ge
  have hq : (1:ℝ) ≤ qK K := by exact_mod_cast (show 1 ≤ qK K from Fintype.card_pos)
  rw [← sum_filter, sum_const, nsmul_eq_mul,
    Part33a.card_monicDegK_ap_dvd hm (hp.coprime_iff_not_dvd.mpr hne).symm hk,
    Nat.cast_pow, le_div_iff₀ (pow_pos (zero_lt_one.trans_le hq) _),
    mul_right_comm, ← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (by omega)) (by positivity)

/-- Exact mean-square price of pruning the determinant witnesses. No
injectivity of the prescribed degrees, coprimality of Q and Δ, or
assumption on the gcd of a particular axis row is required. -/
theorem compact_axis_delta_second_restricted {B : ℕ}
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i ∧ ρ i ≤ k) (hΔ : Δ ≠ 0)
    (hU : ∀ U : MonicDegK K k, IsMonicOfDegree (s*Q*U.val+c) L)
    (hB : ∀ i, L / ρ i ≤ B) :
    (∑ U : MonicDegK K k, ‖axisDivisorCount ρ (s^2*Q) (s*Q*U.val+c) -
      axisDivisorCount ρ (s*Q*Δ) (s*Q*U.val+c)‖^2) ≤
      (qK K:ℝ)^k * (B:ℝ)^(2*J) * Δ.natDegree / (qK K:ℝ)^v := by
  refine (sum_le_sum (s := univ) (fun U _ =>
    axis_delta_pointwise (hU U) (fun i => (hρ i).1) hB s Q Δ)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (s := axisDeltaBad ρ s Q Δ)
    (fun _ hp => axis_delta_ap hρ hp c B)).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_comm, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (axis_delta_bad_count ρ s Q hΔ))
      (by positivity)) (by positivity)

/-- A polynomial loss version not requiring a supplied factor cap. -/
theorem compact_axis_delta_second
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i ∧ ρ i ≤ k) (hΔ : Δ ≠ 0)
    (hU : ∀ U : MonicDegK K k, IsMonicOfDegree (s*Q*U.val+c) L) :
    (∑ U : MonicDegK K k, ‖axisDivisorCount ρ (s^2*Q) (s*Q*U.val+c) -
      axisDivisorCount ρ (s*Q*Δ) (s*Q*U.val+c)‖^2) ≤
      (qK K:ℝ)^k * (L:ℝ)^(2*J) * Δ.natDegree / (qK K:ℝ)^v :=
  compact_axis_delta_second_restricted hρ hΔ hU (fun _ => Nat.div_le_self _ _)

private theorem axis_delta_layer (s Q : K[X]) (hΔ : Δ ≠ 0)
    {d : ℕ} (hd : 0 < d) (hv : v ≤ d) :
    let a := (((monicIrredFinsetK K d).filter fun P => ¬ P ∣ s^2*Q).card : ℝ) /
      (qK K : ℝ)^d
    let b := (((monicIrredFinsetK K d).filter fun P => ¬ P ∣ s*Q*Δ).card : ℝ) /
      (qK K : ℝ)^d
    0 ≤ b ∧ b ≤ a ∧ a ≤ 1 ∧ a - b ≤ (Δ.natDegree:ℝ)/(qK K : ℝ)^v := by
  let A := (monicIrredFinsetK K d).filter fun P => ¬ P ∣ s^2*Q
  let B := (monicIrredFinsetK K d).filter fun P => ¬ P ∣ s*Q*Δ
  have hBA : B ⊆ A := by
    intro P h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨ha,
      ((axis_delta_mask (mem_monicIrredFinsetK.mp ha).2.2.prime).mp hb).1⟩
  have ha : A.card ≤ qK K ^ d := by
    refine (card_filter_le _ _).trans ?_
    unfold monicIrredFinsetK
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    rw [card_univ, card_monicDegK]
  have hdif : A \ B ⊆ (monicIrredFinsetK K d).filter fun P => P ∣ Δ := by
    intro P h
    obtain ⟨hA,hB⟩ := mem_sdiff.mp h
    obtain ⟨hp,hp'⟩ := mem_filter.mp hA
    refine mem_filter.mpr ⟨hp,?_⟩
    by_contra hne
    exact hB (mem_filter.mpr ⟨hp,
      (axis_delta_mask (mem_monicIrredFinsetK.mp hp).2.2.prime).mpr ⟨hp',hne⟩⟩)
  have hdiff : (A \ B).card ≤ Δ.natDegree :=
    (card_le_card hdif).trans ((Part33a.card_irred_dvd_le hΔ hd).trans (Nat.div_le_self _ _))
  have hq : (1:ℝ) ≤ qK K := by exact_mod_cast (show 1 ≤ qK K from Fintype.card_pos)
  dsimp only
  refine ⟨by positivity, div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card hBA)) (by positivity),
    (div_le_one (pow_pos (zero_lt_one.trans_le hq) d)).mpr (by exact_mod_cast ha), ?_⟩
  rw [← sub_div, ← Nat.cast_sub (card_le_card hBA), ← card_sdiff_of_subset hBA]
  exact div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hdiff)
    (pow_pos (zero_lt_one.trans_le hq) _) (pow_le_pow_right₀ hq hv)

private theorem axis_delta_prod {f g : Fin J → ℝ} {E : ℝ}
    (h : ∀ i, 0 ≤ g i ∧ g i ≤ f i ∧ f i ≤ 1 ∧ f i - g i ≤ E)
    (S : Finset (Fin J)) :
    0 ≤ ∏ i ∈ S, g i ∧ (∏ i ∈ S, g i) ≤ (∏ i ∈ S, f i) ∧
      (∏ i ∈ S, f i) ≤ 1 ∧
      (∏ i ∈ S, f i) - (∏ i ∈ S, g i) ≤ (S.card : ℝ) * E := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    obtain ⟨hg,hgf,hf,hd⟩ := h i
    obtain ⟨ha,hb,hc,he⟩ := ih
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    refine ⟨mul_nonneg hg ha, mul_le_mul hgf hb ha (hg.trans hgf),
      (mul_le_of_le_one_right (hg.trans hgf) hc).trans hf, ?_⟩
    have h1 := (mul_le_of_le_one_right (sub_nonneg.mpr hgf) hc).trans hd
    have h2 := (mul_le_of_le_one_left (sub_nonneg.mpr hb) (hgf.trans hf)).trans he
    linarith only [h1,h2]

/-- The reference density is changed only by the corresponding prime
deletions. This bound also permits repeated indices and an empty tuple. -/
theorem compact_axis_delta_density (s Q : K[X])
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i) (hΔ : Δ ≠ 0) :
    |compactWitnessDensity ρ (s^2*Q) - compactWitnessDensity ρ (s*Q*Δ)| ≤
      (J:ℝ) * Δ.natDegree / (qK K : ℝ)^v := by
  rw [compactWitnessDensity_eq, compactWitnessDensity_eq]
  have hb := axis_delta_prod
    (f := fun i => (((monicIrredFinsetK K (ρ i)).filter fun P => ¬ P ∣ s^2*Q).card : ℝ) /
      (qK K : ℝ)^(ρ i))
    (g := fun i => (((monicIrredFinsetK K (ρ i)).filter fun P => ¬ P ∣ s*Q*Δ).card : ℝ) /
      (qK K : ℝ)^(ρ i))
    (E := (Δ.natDegree:ℝ)/(qK K : ℝ)^v)
    (fun i => axis_delta_layer s Q hΔ (hρ i).1 (hρ i).2) univ
  rw [abs_of_nonneg (sub_nonneg.mpr hb.2.1), mul_div_assoc]
  simpa only [card_univ,Fintype.card_fin] using hb.2.2.2

/-- Averaging first in the z-variable and then in the row label costs
exactly one factor q^m. The estimate works for any row parametrization. -/
theorem compact_axis_row_jensen {I : Type*} [Fintype I] {m : ℕ}
    (row : I × degreeLT K m ≃ MonicDegK K k) (f : MonicDegK K k → ℂ) :
    (∑ i : I, ‖(∑ z : degreeLT K m, f (row (i,z))) / (qK K : ℂ)^m‖^2) ≤
      (∑ U : MonicDegK K k, ‖f U‖^2) / (qK K : ℝ)^m := by
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos (α := K))
  have ht (i : I) : (∑ z : degreeLT K m, ‖f (row (i,z))‖)^2 ≤
      (∑ _z : degreeLT K m, (1:ℝ)) * ∑ z : degreeLT K m, ‖f (row (i,z))‖^2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun _ _ => by positivity)
      (fun _ _ => by positivity) (fun _ _ => by rw [one_mul])
  rw [← row.sum_comp (fun U => ‖f U‖^2), Fintype.sum_prod_type, sum_div]
  refine sum_le_sum fun i _ => ?_
  have hi := ht i
  rw [sum_const, card_univ, card_degreeLTK, nsmul_eq_mul, mul_one, Nat.cast_pow] at hi
  rw [norm_div, norm_pow, Complex.norm_natCast, div_pow, sq ((qK K : ℝ)^m),
    div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hi

end
end SuperPolyChar2.Part63
