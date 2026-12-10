import SuperPolyChar2.Part45bIncompleteWeyl

/-! # Incomplete cubic sums on a polynomial residue box

When a prime divides the coordinate multiplier exactly once, low-degree inputs
map injectively to a binary subspace of the residue field. This identifies the
normalization in the incomplete Weyl estimate over an arbitrary fixed finite
field of characteristic two.
-/

namespace SuperPolyChar2.Part45h

open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open Char2Chowla.Part22a1 SuperPolyChar2.Part32a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
variable {P : K[X]} [Fact (Irreducible P)]

noncomputable local instance boxFintype (n : ℕ) : Fintype (degreeLT K n) := fintypeDegreeLTK K n

/-- The odd Frobenius coordinate in the residue field at the target prime. -/
noncomputable def residueCoord (P M : K[X]) (n : ℕ) :
    degreeLT K n →+ AdjoinRoot P where
  toFun u := AdjoinRoot.mk P (split1K (M*u.1))
  map_zero' := by simp
  map_add' u v := by simp only [Submodule.coe_add, mul_add, split1K_add, map_add]

variable [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]

/-- The residue map agrees with the trace-coordinate square-root convention. -/
theorem residueCoord_eq_scaled_root {M : K[X]} (hM : P ∣ M) {n : ℕ} (u : degreeLT K n) :
    residueCoord P M n u = dLocalK P M * sqrtK (AdjoinRoot.mk P u.1) := by
  have h := Part41c.split1_product_residue_sq hM u.1
  have hsq : (residueCoord P M n u)^2 = (dLocalK P M * sqrtK (AdjoinRoot.mk P u.1))^2 := by
    rw [mul_pow, sq_sqrtK]
    exact h
  simpa only [sqrtK_sq] using congrArg (sqrtK (K := AdjoinRoot P)) hsq

theorem residueCoord_injective (hP : P.Monic) {M : K[X]} (hM : P ∣ M) (hM2 : ¬ P^2 ∣ M)
    {n : ℕ} (hn : n ≤ P.natDegree) : Function.Injective (residueCoord P M n) := by
  intro u v huv
  rw [residueCoord_eq_scaled_root hM, residueCoord_eq_scaled_root hM] at huv
  have hres := sqrtK_injective (mul_left_cancel₀ (dLocalK_ne_zero hM hM2) huv)
  have hu (w : degreeLT K n) : w.1 ∈ degreeLT K P.natDegree :=
    Polynomial.mem_degreeLT.mpr ((Polynomial.mem_degreeLT.mp w.2).trans_le (by exact_mod_cast hn))
  have he := congrArg (AdjoinRoot.modByMonicHom hP) hres
  apply Subtype.ext
  simpa only [AdjoinRoot.modByMonicHom_mk, modByMonic_eq_self_of_mem_degreeLTK hP (hu u),
    modByMonic_eq_self_of_mem_degreeLTK hP (hu v)] using he

variable [Module (ZMod 2) (AdjoinRoot P)]

/-- The additive image of the actual low-degree inputs is a binary subspace. -/
noncomputable def residueBox (P M : K[X]) [Module (ZMod 2) (AdjoinRoot P)] (n : ℕ) :
    Submodule (ZMod 2) (AdjoinRoot P) where
  carrier := Set.range (residueCoord P M n)
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u+v, map_add _ _ _⟩
  smul_mem' := by
    rintro z _ ⟨u,rfl⟩
    rcases (by decide : ∀ z : ZMod 2, z=0 ∨ z=1) z with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨u, by simp⟩

theorem sum_residueBox {A : Type*} [AddCommMonoid A] (hP : P.Monic) {M : K[X]}
    (hM : P ∣ M) (hM2 : ¬ P^2 ∣ M) {n : ℕ} (hn : n ≤ P.natDegree) (f : AdjoinRoot P → A) :
    (∑ u : degreeLT K n, f (residueCoord P M n u)) =
      ∑ w ∈ subspaceFinset (residueBox P M n), f w := by
  apply Finset.sum_bij (fun u _ => residueCoord P M n u)
  · intro u _
    exact (mem_subspaceFinset _ _).mpr ⟨u,rfl⟩
  · intro u _ v _ he
    exact residueCoord_injective hP hM hM2 hn he
  · intro w hw
    obtain ⟨u,rfl⟩ := (mem_subspaceFinset _ _).mp hw
    exact ⟨u, mem_univ _,rfl⟩
  · intros; rfl

theorem card_residueBox (hP : P.Monic) {M : K[X]} (hM : P ∣ M) (hM2 : ¬ P^2 ∣ M)
    {n : ℕ} (hn : n ≤ P.natDegree) :
    (subspaceFinset (residueBox P M n)).card = qK K ^ n := by
  simpa [card_degreeLTK] using (sum_residueBox hP hM hM2 hn (fun _ => (1 : ℕ))).symm

/-- The non-pole rows use a trace cubic on the low-degree box. At a pole the
local factor vanishes identically. -/
noncomputable def cubicRow (P M : K[X]) [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2]
    [Fintype (AdjoinRoot P)] [Module (ZMod 2) (AdjoinRoot P)] (n : ℕ)
    (H : Submodule (ZMod 2) (AdjoinRoot P)) (d : AdjoinRoot P)
    (B C D : AdjoinRoot P → AdjoinRoot P) (η : AdjoinRoot P) : ℤ :=
  if η ∈ H then 0 else
    ∑ u : degreeLT K n, let w := residueCoord P M n u
      Char2Chowla.Part2.signZ2 (trEF2 P
        (((∑ h ∈ subspaceFinset H, (η+h)⁻¹) / d^2) * w^3 +
          B η * w^2 + C η * w + D η))

theorem residue_cubic_energy (hP : P.Monic) {M : K[X]} (hM : P ∣ M) (hM2 : ¬ P^2 ∣ M)
    {n : ℕ} (hn : n ≤ P.natDegree) (H : Submodule (ZMod 2) (AdjoinRoot P))
    {d : AdjoinRoot P} (hd : d ≠ 0) (B C D : AdjoinRoot P → AdjoinRoot P) :
    (∑ η : AdjoinRoot P, (cubicRow P M n H d B C D η)^2) ≤
      (qK K ^ n : ℕ) * ((1 + 2 * ((subspaceFinset H).card : ℤ)) * Fintype.card (AdjoinRoot P)) := by
  classical
  let f (η w : AdjoinRoot P) := Char2Chowla.Part2.signZ2 (trEF2 P
    (((∑ h ∈ subspaceFinset H, (η+h)⁻¹) / d^2) * w^3 + B η*w^2+C η*w+D η))
  have hrow (η : AdjoinRoot P) : (cubicRow P M n H d B C D η)^2 =
      if η ∉ H then (∑ w ∈ subspaceFinset (residueBox P M n), f η w)^2 else 0 := by
    by_cases h : η ∈ H
    · simp [cubicRow,h]
    · simp only [cubicRow,h,ite_false,not_false_eq_true,ite_true]
      exact congrArg (fun z : ℤ => z^2) (sum_residueBox hP hM hM2 hn (f η))
  simp_rw [hrow]
  rw [← Finset.sum_filter, ← card_residueBox hP hM hM2 hn]
  exact Part45b.incomplete_reciprocal_cubic_sq_le (trEF2 P) (trEF2_ne_zero P hP)
    (trEF2_sq P hP) _ H hd B C D


/-- The mean absolute row sum, normalized over the complete pole parameter
and the incomplete polynomial input, for at most nine independent pole steps. -/
theorem nine_step_residue_cubic_bound (hP : P.Monic) {M : K[X]} (hM : P ∣ M)
    (hM2 : ¬ P^2 ∣ M) {n : ℕ} (hn : n ≤ P.natDegree)
    (H : Submodule (ZMod 2) (AdjoinRoot P)) (hH : Module.finrank (ZMod 2) H ≤ 9)
    {d : AdjoinRoot P} (hd : d ≠ 0) (B C D : AdjoinRoot P → AdjoinRoot P) :
    (∑ η : AdjoinRoot P, |(cubicRow P M n H d B C D η : ℝ)|) /
      ((Fintype.card (AdjoinRoot P) : ℝ) * (qK K : ℝ)^n) ≤
      33 / Real.sqrt ((qK K : ℝ)^n) := by
  let row := cubicRow P M n H d B C D
  let N : ℝ := Fintype.card (AdjoinRoot P)
  let Q : ℝ := (qK K : ℝ)^n
  have hN : 0 < N := by dsimp [N]; positivity
  have hQ : 0 < Q := by
    exact pow_pos (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)) n
  have hH' : (subspaceFinset H).card ≤ 512 := by
    rw [card_subspaceFinset]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hH).trans_eq (by norm_num)
  have he : (∑ η : AdjoinRoot P, (row η : ℝ)^2) ≤ Q * (1025*N) := by
    have hr : (∑ η : AdjoinRoot P, (row η : ℝ)^2) ≤
        Q*((1 + 2*((subspaceFinset H).card : ℝ))*N) := by
      dsimp [Q,N,row]
      exact_mod_cast residue_cubic_energy hP hM hM2 hn H hd B C D
    apply hr.trans
    gcongr
    exact_mod_cast (by omega : 1 + 2*(subspaceFinset H).card ≤ 1025)
  let S := ∑ η : AdjoinRoot P, |(row η : ℝ)|
  have hcs : S^2 ≤ N * ∑ η : AdjoinRoot P, (row η : ℝ)^2 := by
    simpa [S,N,sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq
      (univ : Finset (AdjoinRoot P)) (fun _ => (1:ℝ)) (fun η => |(row η : ℝ)|)
  have hs : S ≤ 33*N*Real.sqrt Q := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ N*(Q*(1025*N)) := hcs.trans (mul_le_mul_of_nonneg_left he hN.le)
      _ ≤ _ := by
        rw [mul_pow,Real.sq_sqrt hQ.le]
        nlinarith [mul_nonneg (sq_nonneg N) hQ.le]
  change S / (N*Q) ≤ 33 / Real.sqrt Q
  rw [div_le_div_iff₀ (mul_pos hN hQ) (Real.sqrt_pos.mpr hQ)]
  calc
    _ ≤ (33*N*Real.sqrt Q)*Real.sqrt Q := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_assoc (33*N), ← sq, Real.sq_sqrt hQ.le]; ring

end SuperPolyChar2.Part45h
