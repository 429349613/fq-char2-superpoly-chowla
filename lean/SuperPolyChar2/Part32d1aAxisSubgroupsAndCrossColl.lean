import SuperPolyChar2.Part32c3CofactorSumClosure

/-!
# Frontier 4A — Part 32d1a: Axis Subgroups, Uniform `axisD` Tails & Cross-Collision Density

This module establishes the first half of the Frontier 4A multi-axis bridge over any
characteristic-2 finite field `K`:
1. Ambient additive group `degreeLT K n`, bijection `monicOfDegLT`, and `axisSubgroupK`.
2. Exact fiber-size uniformity (`≤ q^{mW}`) of `F ↦ axisD π (F + h_s)` and exact `sqfull`/`smooth`
   tail probability bounds.
3. `axisSubgroupK`-invariant bad event `isAxisBadK`, support-aware multi-axis telescoping, and
   `d`-way bad-set intersection density bound (combining `Part32c3.prob_eventS_and_all_rough_le`
   with `sqfull`/`smooth` tails).
4. Cross-collision density bound (`≤ (k * 2^j)^2 * dD * q^{-j₀}`) via `Equiv.piSplitAt`,
   `axisD_add_other_pi_mul_sq`, and `card_degreeLTK_congr_le`.
-/

namespace SuperPolyChar2.Part32d

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2D
open SuperPolyChar2.Part32a
open SuperPolyChar2.Part32b
open SuperPolyChar2.Part32c
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (degreeLT F n) := fintypeDegreeLTK F n

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n

/-! ## Section 1: Ambient Additive Group `degreeLT K n`, `monicOfDegLT`, and `axisSubgroupK` -/

/-- Canonical bijection `degreeLT K n ≃ MonicDegK K n`, `x ↦ X^n + x`. -/
noncomputable def monicOfDegLT (n : ℕ) : degreeLT K n ≃ MonicDegK K n where
  toFun x := ⟨Polynomial.X ^ n + x.1,
    (Polynomial.monic_X_pow n).add_of_left (by
      rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp x.2),
    by
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by
        rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp x.2),
        Polynomial.natDegree_X_pow]⟩
  invFun F := ⟨F.1 + Polynomial.X ^ n, by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    by_cases hmn : m = n
    · rw [ite_eq_left hmn]
      have hc : F.1.coeff F.1.natDegree = 1 := F.2.1.leadingCoeff
      rw [F.2.2] at hc
      rw [hmn, hc]
      exact CharTwo.add_self_eq_zero (1 : K)
    · rw [ite_eq_right hmn, add_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega)⟩
  left_inv x := Subtype.ext (by
    change (Polynomial.X ^ n + x.1) + Polynomial.X ^ n = x.1
    calc Polynomial.X ^ n + x.1 + Polynomial.X ^ n
        = x.1 + (Polynomial.X ^ n + Polynomial.X ^ n) := by ring
      _ = x.1 := by rw [add_self_polyK, add_zero])
  right_inv F := Subtype.ext (by
    change Polynomial.X ^ n + (F.1 + Polynomial.X ^ n) = F.1
    calc Polynomial.X ^ n + (F.1 + Polynomial.X ^ n)
        = F.1 + (Polynomial.X ^ n + Polynomial.X ^ n) := by ring
      _ = F.1 := by rw [add_self_polyK, add_zero])

omit [Fintype K] in
theorem monicOfDegLT_add (n : ℕ) (x v : degreeLT K n) :
    (monicOfDegLT (K := K) n (x + v)).1 = (monicOfDegLT (K := K) n x).1 + v.1 := by
  change Polynomial.X ^ n + (x.1 + v.1) = (Polynomial.X ^ n + x.1) + v.1; ring

/-- Real-valued Chowla correlation integrand on `degreeLT K n`. -/
noncomputable def corrIntegrandK {k : ℕ} (h : Fin k → K[X]) (n : ℕ) (x : degreeLT K n) : ℝ :=
  ((∏ i : Fin k, muK ((monicOfDegLT (K := K) n x).1 + h i) : ℤ) : ℝ)

omit [Fintype K] in
theorem abs_corrIntegrandK_le_one {k : ℕ} (h : Fin k → K[X]) (n : ℕ) (x : degreeLT K n) :
    |corrIntegrandK h n x| ≤ 1 := by
  unfold corrIntegrandK
  have hint : |∏ i : Fin k, muK ((monicOfDegLT (K := K) n x).1 + h i)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => by
      unfold muK; split_ifs <;> simp [abs_pow])).trans_eq Finset.prod_const_one
  exact_mod_cast hint

omit [Fintype K] in
theorem corrIntegrandK_eq_zero_of_not_eventS {k : ℕ} {h : Fin k → K[X]} {n : ℕ} {x : degreeLT K n}
    (hns : ¬ eventS h (monicOfDegLT (K := K) n x).1) : corrIntegrandK h n x = 0 := by
  unfold eventS at hns; push Not at hns
  obtain ⟨i, hi⟩ := hns
  unfold corrIntegrandK
  have h0 : muK ((monicOfDegLT (K := K) n x).1 + h i) = 0 := by
    unfold muK; rw [ite_eq_right hi]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, Int.cast_zero]

theorem fullSpaceCorrK_eq_avg_degLT {k : ℕ} (h : Fin k → K[X]) (n : ℕ) :
    fullSpaceCorrK K h n =
      (∑ x : degreeLT K n, corrIntegrandK h n x) / (Fintype.card (degreeLT K n) : ℝ) := by
  unfold fullSpaceCorrK corrIntegrandK
  rw [card_degreeLTK, Nat.cast_pow, one_div, inv_mul_eq_div]
  congr 1
  rw [Int.cast_sum]
  exact (Fintype.sum_equiv (monicOfDegLT (K := K) n) _ _ (fun _ => rfl)).symm

theorem probMonicDegK_eq_avg_degLT {n : ℕ} (P : K[X] → Prop) :
    probMonicDegK K n P =
      (∑ x : degreeLT K n, if P (monicOfDegLT (K := K) n x).1 then (1 : ℝ) else 0) /
        (Fintype.card (degreeLT K n) : ℝ) := by
  rw [probMonicDegK_eq_div, card_degreeLTK, Nat.cast_pow]
  congr 1
  have hcard : (((univ : Finset (MonicDegK K n)).filter (fun F => P F.1)).card : ℝ) =
      ∑ F : MonicDegK K n, if P F.1 then (1 : ℝ) else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard]
  exact (Fintype.sum_equiv (monicOfDegLT (K := K) n) _ _ (fun _ => rfl)).symm

/-- Axis shift element `π * W^2 ∈ degreeLT K n` for `W ∈ degreeLT K mW`. -/
noncomputable def axisShiftEl {n mW : ℕ} (π : K[X])
    (hdeg : π.natDegree + 2 * mW ≤ n + 1) (W : degreeLT K mW) : degreeLT K n :=
  ⟨π * W.1 ^ 2, by
    rw [Polynomial.mem_degreeLT]
    by_cases h0 : π * W.1 ^ 2 = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hW0 : W.1 ≠ 0 := fun h => h0 (by simp [h])
      have hWlt : W.1.natDegree < mW := natDegree_lt_of_mem_degreeLTK W.2 hW0
      rw [Polynomial.degree_eq_natDegree h0]
      have hd : (π * W.1 ^ 2).natDegree ≤ π.natDegree + 2 * W.1.natDegree :=
        Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left Polynomial.natDegree_pow_le _)
      have hlt_n : (π * W.1 ^ 2).natDegree < n := by omega
      exact_mod_cast hlt_n⟩

omit [Fintype K] in
theorem axisShiftEl_injective {n mW : ℕ} {π : K[X]} (hπ0 : π ≠ 0)
    (hdeg : π.natDegree + 2 * mW ≤ n + 1) :
    Function.Injective (axisShiftEl (K := K) π hdeg) := by
  intro W₁ W₂ heq
  have hv : π * W₁.1 ^ 2 = π * W₂.1 ^ 2 := congrArg Subtype.val heq
  have hsq : W₁.1 ^ 2 = W₂.1 ^ 2 := mul_left_cancel₀ hπ0 hv
  have h0 : (W₁.1 + W₂.1) ^ 2 = 0 := by rw [CharTwo.add_sq, hsq, add_self_polyK]
  exact Subtype.ext (add_eq_zero_iff_eq_polyK.mp (sq_eq_zero_iff.mp h0))

/-- The `π`-axis additive subgroup `K_π = {π * W^2 | W ∈ degreeLT K mW} ≤ degreeLT K n`. -/
noncomputable def axisSubgroupK {n mW : ℕ} (π : K[X])
    (hdeg : π.natDegree + 2 * mW ≤ n + 1) : AddSubgroup (degreeLT K n) where
  carrier := {v | ∃ W : degreeLT K mW, v = axisShiftEl π hdeg W}
  zero_mem' := ⟨0, Subtype.ext (by simp [axisShiftEl])⟩
  add_mem' := by
    rintro _ _ ⟨W₁, rfl⟩ ⟨W₂, rfl⟩
    refine ⟨W₁ + W₂, Subtype.ext ?_⟩
    change π * W₁.1 ^ 2 + π * W₂.1 ^ 2 = π * (W₁.1 + W₂.1) ^ 2
    rw [CharTwo.add_sq, mul_add]
  neg_mem' := by
    rintro _ ⟨W, rfl⟩
    refine ⟨W, Subtype.ext ?_⟩
    change -(π * W.1 ^ 2) = π * W.1 ^ 2
    exact CharTwo.neg_eq _

omit [Fintype K] in
theorem mem_axisSubgroupK_iff {n mW : ℕ} (π : K[X]) (hdeg : π.natDegree + 2 * mW ≤ n + 1)
    (v : degreeLT K n) :
    v ∈ axisSubgroupK π hdeg ↔ ∃ W : degreeLT K mW, v = axisShiftEl π hdeg W := Iff.rfl

theorem subgroupCard_axisSubgroupK {n mW : ℕ} {π : K[X]} (hπ0 : π ≠ 0)
    (hdeg : π.natDegree + 2 * mW ≤ n + 1) :
    subgroupCard (axisSubgroupK π hdeg) = qK K ^ mW := by
  unfold subgroupCard
  rw [← card_degreeLTK (K := K) mW, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun W _ => axisShiftEl π hdeg W)
    (fun W _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨W, rfl⟩⟩)
    (fun _ _ _ _ h => axisShiftEl_injective hπ0 hdeg h)
    (fun v hv => by
      obtain ⟨W, rfl⟩ := (Finset.mem_filter.mp hv).2
      exact ⟨W, Finset.mem_univ W, rfl⟩)

theorem sum_axisSubgroupK_eq {n mW : ℕ} {π : K[X]} (hπ0 : π ≠ 0)
    (hdeg : π.natDegree + 2 * mW ≤ n + 1) (f : degreeLT K n → ℝ) :
    (∑ v ∈ (univ : Finset (degreeLT K n)).filter (· ∈ axisSubgroupK π hdeg), f v) =
      ∑ W : degreeLT K mW, f (axisShiftEl π hdeg W) := by
  symm
  refine Finset.sum_bij (fun W _ => axisShiftEl π hdeg W)
    (fun W _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨W, rfl⟩⟩)
    (fun _ _ _ _ h => axisShiftEl_injective hπ0 hdeg h)
    (fun v hv => by
      obtain ⟨W, rfl⟩ := (Finset.mem_filter.mp hv).2
      exact ⟨W, Finset.mem_univ W, rfl⟩)
    (fun _ _ => rfl)

theorem deltaListR_eq_prod_bits {G : Type*} [AddCommMonoid G] (ds : List G) (f : G → ℝ) (x : G) :
    deltaListR ds f x = ∏ ε : Fin ds.length → Bool, f (x + bitShiftSum ds ε) := by
  induction ds generalizing f x with
  | nil =>
    simp only [deltaListR, List.length_nil, bitShiftSum, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext ε; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact Fin.elim0 i
    rw [huniq, Finset.prod_singleton]
  | cons δ ds ih =>
    simp only [deltaListR]
    rw [ih (deltaOneR δ f) x]
    unfold deltaOneR; rw [Finset.prod_mul_distrib]
    let e : (Bool × (Fin ds.length → Bool)) ≃ (Fin (δ :: ds).length → Bool) :=
      { toFun := fun p i => Fin.cases p.1 p.2 i
        invFun := fun ε => (ε 0, fun j => ε j.succ)
        left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
        right_inv := fun _ => funext fun i => by refine Fin.cases rfl (fun _ => rfl) i }
    rw [← Fintype.prod_equiv e (fun p => f (x + bitShiftSum (δ :: ds) (e p)))
      (fun ε => f (x + bitShiftSum (δ :: ds) ε)) (fun _ => rfl)]
    rw [Fintype.prod_prod_type, Fintype.prod_bool]
    have hfalse : ∀ g : Fin ds.length → Bool,
        bitShiftSum (δ :: ds) (e (false, g)) = bitShiftSum ds g := fun g => by
      unfold bitShiftSum
      change (∑ i : Fin (ds.length + 1), if e (false, g) i then (δ :: ds)[i] else 0) = _
      rw [Fin.sum_univ_succ]; simp [e]; rfl
    have htrue : ∀ g : Fin ds.length → Bool,
        bitShiftSum (δ :: ds) (e (true, g)) = δ + bitShiftSum ds g := fun g => by
      unfold bitShiftSum
      change (∑ i : Fin (ds.length + 1), if e (true, g) i then (δ :: ds)[i] else 0) = _
      rw [Fin.sum_univ_succ]; simp [e]; rfl
    simp_rw [hfalse, htrue]
    rw [mul_comm]; congr 1
    exact Finset.prod_congr rfl (fun g _ => by rw [add_assoc, add_comm δ, ← add_assoc])

/-! ## Section 2: Exact `axisD` Fiber Uniformity & `sqfull` / `smooth` Tails -/

omit [Fintype K] [CharP K 2] in
theorem monic_add_shift_of_lt {n : ℕ} {F h_s : K[X]} (hFm : F.Monic) (hFd : F.natDegree = n)
    (hh : h_s.natDegree < n) :
    (F + h_s).Monic ∧ (F + h_s).natDegree = n := by
  have hlt : h_s.degree < F.degree := by
    rw [Polynomial.degree_eq_natDegree hFm.ne_zero, hFd]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hh)
  exact ⟨hFm.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hFd]⟩

/-- Every fiber of `F ↦ axisD π (F + h_s)` from `MonicDegK K n` to `MonicDegK K dD` has
cardinality at most `qK K ^ mW`, yielding `probMonicDegK K n (P ∘ axisD π (· + h_s)) ≤ probMonicDegK K dD P`. -/
theorem prob_axisD_le {n r₀ dD mW : ℕ} {π h_s : K[X]}
    (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree = r₀)
    (hodd : n + r₀ = 2 * dD + 1) (hmW : dD + mW = n) (hh : h_s.natDegree < n)
    (P : K[X] → Prop) :
    probMonicDegK K n (fun F => P (axisD π (F + h_s))) ≤ probMonicDegK K dD P := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hdeg_map : ∀ F : MonicDegK K n,
      (axisD π (F.1 + h_s)).Monic ∧ (axisD π (F.1 + h_s)).natDegree = dD := by
    intro F
    obtain ⟨hm, hd⟩ := monic_add_shift_of_lt F.2.1 F.2.2 hh
    have hmul : (π * (F.1 + h_s)).natDegree = 2 * dD + 1 := by
      rw [Polynomial.natDegree_mul hπm.ne_zero hm.ne_zero, hπd, hd]; omega
    have hax := axisD_monic_and_deg_of_odd_prod hπm hm hmul
    exact ⟨hax.1, hax.2.1⟩
  let φ : MonicDegK K n → MonicDegK K dD := fun F =>
    ⟨axisD π (F.1 + h_s), (hdeg_map F).1, (hdeg_map F).2⟩
  have hW_deg_lt : ∀ (F₀ : MonicDegK K n) (W : degreeLT K mW), (π * W.1 ^ 2).degree < F₀.1.degree := by
    intro F₀ W
    rw [Polynomial.degree_eq_natDegree F₀.2.1.ne_zero, F₀.2.2]
    by_cases h0 : π * W.1 ^ 2 = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hW0 : W.1 ≠ 0 := fun h => h0 (by simp [h])
      have hWlt : W.1.natDegree < mW := natDegree_lt_of_mem_degreeLTK W.2 hW0
      have hd : (π * W.1 ^ 2).natDegree ≤ π.natDegree + 2 * W.1.natDegree :=
        Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left Polynomial.natDegree_pow_le _)
      have hlt_n : (π * W.1 ^ 2).natDegree < n := by omega
      rw [Polynomial.degree_eq_natDegree h0]; exact_mod_cast hlt_n
  have hfib_le : ∀ D : MonicDegK K dD,
      ((univ : Finset (MonicDegK K n)).filter (fun F => φ F = D)).card ≤ qK K ^ mW := by
    intro D
    set S := (univ : Finset (MonicDegK K n)).filter (fun F => φ F = D)
    by_cases hne : S.Nonempty
    · obtain ⟨F₀, hF0⟩ := hne
      have hF0eq : axisD π (F₀.1 + h_s) = D.1 := congrArg Subtype.val (Finset.mem_filter.mp hF0).2
      have hsub : S ⊆ (univ : Finset (degreeLT K mW)).image (fun W =>
          ⟨F₀.1 + π * W.1 ^ 2, F₀.2.1.add_of_left (hW_deg_lt F₀ W),
            by rw [Polynomial.natDegree_add_eq_left_of_degree_lt (hW_deg_lt F₀ W), F₀.2.2]⟩) := by
        intro F hF
        have hFeq : axisD π (F.1 + h_s) = D.1 := congrArg Subtype.val (Finset.mem_filter.mp hF).2
        have hD0 : axisD π (F.1 + F₀.1) = 0 := by
          have heq : (F.1 + h_s) + (F₀.1 + h_s) = F.1 + F₀.1 := by
            calc F.1 + h_s + (F₀.1 + h_s) = F.1 + F₀.1 + (h_s + h_s) := by ring
              _ = F.1 + F₀.1 := by rw [add_self_polyK, add_zero]
          rw [← heq, axisD_add, hFeq, hF0eq, add_self_polyK]
        have hsq : π * (F.1 + F₀.1) = (axisE π (F.1 + F₀.1)) ^ 2 := by
          have hid := axis_frob_identity π (F.1 + F₀.1)
          rw [hD0] at hid; simpa using hid
        have hPr : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπi
        obtain ⟨W, hW⟩ := hPr.dvd_of_dvd_pow ⟨F.1 + F₀.1, hsq.symm⟩
        have hFdiff : F.1 + F₀.1 = π * W ^ 2 := by
          apply mul_left_cancel₀ hπm.ne_zero
          rw [hsq, hW]; ring
        have hWmem : W ∈ degreeLT K mW := by
          rw [Polynomial.mem_degreeLT]
          by_cases hW0 : W = 0
          · rw [hW0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hdiff_lt : (F.1 + F₀.1).degree < (n : WithBot ℕ) := by
              rw [Polynomial.degree_lt_iff_coeff_zero]
              intro m hm
              rw [Polynomial.coeff_add]
              by_cases hmn : m = n
              · have hc1 : F.1.coeff F.1.natDegree = 1 := F.2.1.leadingCoeff
                have hc2 : F₀.1.coeff F₀.1.natDegree = 1 := F₀.2.1.leadingCoeff
                rw [F.2.2] at hc1; rw [F₀.2.2] at hc2
                rw [hmn, hc1, hc2]; exact CharTwo.add_self_eq_zero (1 : K)
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega),
                  Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F₀.2.2]; omega), add_zero]
            have hne : π * W ^ 2 ≠ 0 := mul_ne_zero hπm.ne_zero (pow_ne_zero 2 hW0)
            rw [hFdiff, Polynomial.degree_eq_natDegree hne] at hdiff_lt
            have hlt_n : (π * W ^ 2).natDegree < n := WithBot.coe_lt_coe.mp hdiff_lt
            rw [Polynomial.natDegree_mul hπm.ne_zero (pow_ne_zero 2 hW0), hπd,
              Polynomial.natDegree_pow] at hlt_n
            have hWlt : W.natDegree < mW := by omega
            rw [Polynomial.degree_eq_natDegree hW0]
            exact_mod_cast hWlt
        refine Finset.mem_image.mpr ⟨⟨W, hWmem⟩, Finset.mem_univ _, Subtype.ext ?_⟩
        change F₀.1 + π * W ^ 2 = F.1
        rw [← hFdiff]
        calc F₀.1 + (F.1 + F₀.1) = F.1 + (F₀.1 + F₀.1) := by ring
          _ = F.1 := by rw [add_self_polyK, add_zero]
      calc S.card ≤ _ := Finset.card_le_card hsub
        _ ≤ (univ : Finset (degreeLT K mW)).card := Finset.card_image_le
        _ = qK K ^ mW := by rw [Finset.card_univ, card_degreeLTK]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  rw [probMonicDegK_eq_div, probMonicDegK_eq_div]
  have hcov : (univ : Finset (MonicDegK K n)).filter (fun F => P (axisD π (F.1 + h_s))) ⊆
      ((univ : Finset (MonicDegK K dD)).filter (fun D => P D.1)).biUnion
        (fun D => (univ : Finset (MonicDegK K n)).filter (fun F => φ F = D)) := by
    intro F hF
    refine Finset.mem_biUnion.mpr ⟨φ F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ F, rfl⟩⟩
  have hcard_le : ((univ : Finset (MonicDegK K n)).filter (fun F => P (axisD π (F.1 + h_s)))).card ≤
      ((univ : Finset (MonicDegK K dD)).filter (fun D => P D.1)).card * qK K ^ mW := by
    calc _ ≤ ∑ D ∈ (univ : Finset (MonicDegK K dD)).filter (fun D => P D.1),
            ((univ : Finset (MonicDegK K n)).filter (fun F => φ F = D)).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ ≤ ∑ _D ∈ (univ : Finset (MonicDegK K dD)).filter (fun D => P D.1), qK K ^ mW :=
          Finset.sum_le_sum (fun D _ => hfib_le D)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have hpow_eq : (qK K : ℝ) ^ n = (qK K : ℝ) ^ dD * (qK K : ℝ) ^ mW := by
    rw [← pow_add, hmW]
  rw [hpow_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (((univ : Finset (MonicDegK K n)).filter (fun F => P (axisD π (F.1 + h_s)))).card : ℝ) *
        (qK K : ℝ) ^ dD
      ≤ (((univ : Finset (MonicDegK K dD)).filter (fun D => P D.1)).card * qK K ^ mW : ℕ) *
        (qK K : ℝ) ^ dD :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
    _ = (((univ : Finset (MonicDegK K dD)).filter (fun D => P D.1)).card : ℝ) *
        ((qK K : ℝ) ^ dD * (qK K : ℝ) ^ mW) := by push_cast; ring

theorem prob_axisD_sqfull_tail {n r₀ dD mW hstar : ℕ} {π h_s : K[X]}
    (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree = r₀)
    (hodd : n + r₀ = 2 * dD + 1) (hmW : dD + mW = n) (hh : h_s.natDegree < n) :
    probMonicDegK K n (fun F => hstar < (sqfullPartK (axisD π (F + h_s))).natDegree) ≤
      (12 : ℝ) * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hq2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have h1 := prob_axisD_le hπm hπi hπd hodd hmW hh (fun D => hstar < (sqfullPartK D).natDegree)
  have h2 : probMonicDegK K dD (fun D => hstar < (sqfullPartK D).natDegree) ≤
      (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) := by
    rw [probMonicDegK_eq_div]; exact sqfull_monicDegK_tail (K := K) dD hstar
  refine (h1.trans h2).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hqpos.le _))
  have hinv_le : (qK K : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (71 / 100 : ℝ) := by
    rw [Real.rpow_neg hqpos.le]
    have hsq : (100 / 71 : ℝ) ^ 2 ≤ (qK K : ℝ) := by nlinarith
    have hsqrt : (100 / 71 : ℝ) ≤ (qK K : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le hsq
    calc ((qK K : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ (100 / 71 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsqrt
      _ = 71 / 100 := by norm_num
  have hsub : (29 / 100 : ℝ) ≤ 1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
  have hinv2 : (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ (100 / 29 : ℝ) := by
    calc _ ≤ (29 / 100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsub
      _ = 100 / 29 := by norm_num
  have hinv_nn : (0 : ℝ) ≤ (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by positivity
  calc (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 ≤ (100 / 29 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hinv_nn hinv2 2
    _ ≤ 12 := by norm_num

theorem prob_axisD_smooth_tail {n r₀ dD mW j₀ D₀ : ℕ} (hj0 : 1 ≤ j₀) {π h_s : K[X]}
    (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree = r₀)
    (hodd : n + r₀ = 2 * dD + 1) (hmW : dD + mW = n) (hh : h_s.natDegree < n) :
    probMonicDegK K n (fun F => D₀ < (j0SmoothSqfK j₀ (axisD π (F + h_s))).natDegree) ≤
      (qK K : ℝ) ^ (-(D₀ : ℝ) / (j₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ)) := by
  have hj0pos : (0 : ℝ) < (j₀ : ℝ) := by exact_mod_cast (by omega : 0 < j₀)
  have h1 := prob_axisD_le hπm hπi hπd hodd hmW hh (fun D => D₀ < (j0SmoothSqfK j₀ D).natDegree)
  have h2 : probMonicDegK K dD (fun D => D₀ < (j0SmoothSqfK j₀ D).natDegree) ≤
      (qK K : ℝ) ^ (-(1 / (j₀ : ℝ)) * (D₀ : ℝ)) *
        Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (1 / (j₀ : ℝ) * (j₀ : ℝ))) := by
    rw [probMonicDegK_eq_div]
    exact rankin_j0_smooth_tail_K (K := K) dD j₀ D₀ (α := 1 / (j₀ : ℝ)) (by positivity)
  refine (h1.trans h2).trans_eq ?_
  have hmul1 : -(1 / (j₀ : ℝ)) * (D₀ : ℝ) = -(D₀ : ℝ) / (j₀ : ℝ) := by ring
  have hmul2 : 1 / (j₀ : ℝ) * (j₀ : ℝ) = 1 := one_div_mul_cancel hj0pos.ne'
  rw [hmul1, hmul2, Real.rpow_one]

/-! ## Section 3: Axis Bad Event `isAxisBadK`, Invariance & `d`-Way Intersection Density -/

/-- Single-axis bad event at direction `π`: some shift `h i` has either too large squarefull part,
too large `j₀`-smooth squarefree part, or hits the tiny-cofactor rough event `isRoughEventK`. -/
def isAxisBadK {k : ℕ} (π : K[X]) (h : Fin k → K[X]) (hstar j₀ D₀ Wstar y_min : ℕ)
    (F : K[X]) : Prop :=
  ∃ i : Fin k,
    hstar < (sqfullPartK (axisD π (F + h i))).natDegree ∨
    D₀ < (j0SmoothSqfK j₀ (axisD π (F + h i))).natDegree ∨
    isRoughEventK Wstar y_min (axisD π (F + h i))

/-- Real `{0, 1}` indicator of `isAxisBadK` on `degreeLT K n`. -/
noncomputable def axisBadIndK {k : ℕ} (π : K[X]) (h : Fin k → K[X])
    (hstar j₀ D₀ Wstar y_min n : ℕ) (x : degreeLT K n) : ℝ :=
  if isAxisBadK π h hstar j₀ D₀ Wstar y_min (monicOfDegLT (K := K) n x).1 then 1 else 0

theorem axisBadIndK_nonneg {k : ℕ} (π : K[X]) (h : Fin k → K[X])
    (hstar j₀ D₀ Wstar y_min n : ℕ) (x : degreeLT K n) :
    0 ≤ axisBadIndK π h hstar j₀ D₀ Wstar y_min n x := by
  unfold axisBadIndK; split_ifs <;> norm_num

theorem abs_axisBadIndK_le_one {k : ℕ} (π : K[X]) (h : Fin k → K[X])
    (hstar j₀ D₀ Wstar y_min n : ℕ) (x : degreeLT K n) :
    |axisBadIndK π h hstar j₀ D₀ Wstar y_min n x| ≤ 1 := by
  unfold axisBadIndK; split_ifs <;> norm_num

theorem axisBadIndK_inv {k n mW : ℕ} (π : K[X]) (hdeg : π.natDegree + 2 * mW ≤ n + 1)
    (h : Fin k → K[X]) (hstar j₀ D₀ Wstar y_min : ℕ)
    (x v : degreeLT K n) (hv : v ∈ axisSubgroupK π hdeg) :
    axisBadIndK π h hstar j₀ D₀ Wstar y_min n (x + v) =
      axisBadIndK π h hstar j₀ D₀ Wstar y_min n x := by
  obtain ⟨W, rfl⟩ := hv
  unfold axisBadIndK
  have hax : ∀ i : Fin k,
      axisD π ((monicOfDegLT (K := K) n (x + axisShiftEl π hdeg W)).1 + h i) =
        axisD π ((monicOfDegLT (K := K) n x).1 + h i) := fun i => by
    rw [monicOfDegLT_add]
    change axisD π ((monicOfDegLT (K := K) n x).1 + π * W.1 ^ 2 + h i) = _
    rw [show (monicOfDegLT (K := K) n x).1 + π * W.1 ^ 2 + h i =
        ((monicOfDegLT (K := K) n x).1 + h i) + π * W.1 ^ 2 by ring]
    exact axisD_add_pi_mul_sq π _ W.1
  exact if_congr (by unfold isAxisBadK; simp_rw [hax]) rfl rfl

/-- Multi-axis telescoping bound retaining the support event `S` (so `M x = 0` outside `S`). -/
theorem multi_axis_telescoping_bound_support {G : Type*} [Fintype G] [Nonempty G]
    (d : ℕ) (M : G → ℝ) (S : G → Prop)
    (hM1 : ∀ x, |M x| ≤ 1) (hM0 : ∀ x, ¬ S x → M x = 0)
    (E : Fin d → G → ℝ) (hE01 : ∀ j x, E j x = 0 ∨ E j x = 1) :
    |(∑ x : G, M x) / (Fintype.card G : ℝ)| ≤
      (∑ j : Fin d,
        |(∑ x : G, M x * (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) /
          (Fintype.card G : ℝ)|) +
      (∑ x : G, if S x ∧ ∀ j : Fin d, E j x = 1 then (1 : ℝ) else 0) /
        (Fintype.card G : ℝ) := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  have hsplit : (∑ x : G, M x) =
      (∑ j : Fin d, ∑ x : G, M x * (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) +
      ∑ x : G, M x * ∏ j : Fin d, E j x := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have ht := telescoping_prod_identity d (fun j => E j x)
    calc M x = M x * 1 := (mul_one _).symm
      _ = M x * ((∑ j : Fin d, (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) +
            ∏ j : Fin d, E j x) := by rw [← ht]
      _ = _ := by rw [mul_add, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hsplit, add_div]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Finset.sum_div]; exact Finset.abs_sum_le_sum_abs _ _
  · rw [abs_div, abs_of_pos hGpos]
    refine div_le_div_of_nonneg_right ?_ hGpos.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
    by_cases hSx : S x
    · by_cases hEall : ∀ j : Fin d, E j x = 1
      · rw [ite_eq_left ⟨hSx, hEall⟩]
        simp_rw [hEall, Finset.prod_const_one, mul_one]; exact hM1 x
      · rw [ite_eq_right (fun h => hEall h.2)]
        push Not at hEall; obtain ⟨j, hj⟩ := hEall
        have hj0 : E j x = 0 := (hE01 j x).resolve_right hj
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hj0, mul_zero, abs_zero]
    · rw [ite_eq_right (fun h => hSx h.1), hM0 x hSx, zero_mul, abs_zero]

/-- `d`-way bad-set intersection density bound on `eventS h`:
splits into `sqfull` tail + `smooth` tail + `Part32c.prob_eventS_and_all_rough_le`. -/
theorem prob_eventS_and_all_axisBad_le {n k d r₀ dD mW hstar j₀ D₀ Wstar y_min Dsieve z jMin : ℕ}
    (hd : 1 ≤ d) (hDpos : 1 ≤ Dsieve) (hj0 : 1 ≤ j₀) (hjMin1 : 1 ≤ jMin) (hjz : jMin ≤ z)
    (hdz : 2 * d * z ≤ Dsieve) (hzy : z < y_min)
    (hbudget : 2 * (d * Wstar + 2 * Dsieve) ≤ n)
    (hjMin_gt : 2 * d < qK K ^ jMin)
    (hodd : n + r₀ = 2 * dD + 1) (hmW : dD + mW = n)
    (h : Fin k → K[X]) (π : Fin d → K[X])
    (hh_lt : ∀ i, (h i).natDegree < n)
    (hπm : ∀ j, (π j).Monic) (hπi : ∀ j, Irreducible (π j)) (hπd : ∀ j, (π j).natDegree = r₀)
    (hdet2_ne : ∀ a b : Fin d, a ≠ b → axisDet (π a) (π b) ≠ 0)
    (hdet3_ne : ∀ a b c : Fin d, a ≠ b → a ≠ c → b ≠ c →
      ∀ ia ib ic : Fin k, ia ≠ ib → ia ≠ ic → ib ≠ ic →
        axis3x3Det (π a) (π b) (π c) (h ia) (h ib) (h ic) ≠ 0) :
    probMonicDegK K n (fun F =>
      eventS h F ∧ ∀ j : Fin d, isAxisBadK (π j) h hstar j₀ D₀ Wstar y_min F) ≤
      (d : ℝ) * (k : ℝ) * (12 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
        (qK K : ℝ) ^ (-(D₀ : ℝ) / (j₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ))) +
      2 * ((k : ℝ) * Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
        Real.exp (detMertensSum K d jMin (axisDbad h π)) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hDne0 : ∀ F : MonicDegK K n, ∀ j : Fin d, ∀ i : Fin k, axisD (π j) (F.1 + h i) ≠ 0 := by
    intro F j i
    obtain ⟨hm, hd'⟩ := monic_add_shift_of_lt F.2.1 F.2.2 (hh_lt i)
    have hmul : (π j * (F.1 + h i)).natDegree = 2 * dD + 1 := by
      rw [Polynomial.natDegree_mul (hπm j).ne_zero hm.ne_zero, hπd j, hd']; omega
    exact (axisD_monic_and_deg_of_odd_prod (hπm j) hm hmul).1.ne_zero
  set A_bad := (univ : Finset (MonicDegK K n)).filter (fun F =>
    eventS h F.1 ∧ ∀ j : Fin d, isAxisBadK (π j) h hstar j₀ D₀ Wstar y_min F.1)
  set A_sqf := ((univ : Finset (Fin d × Fin k))).biUnion (fun p =>
    (univ : Finset (MonicDegK K n)).filter (fun F =>
      hstar < (sqfullPartK (axisD (π p.1) (F.1 + h p.2))).natDegree))
  set A_sm := ((univ : Finset (Fin d × Fin k))).biUnion (fun p =>
    (univ : Finset (MonicDegK K n)).filter (fun F =>
      D₀ < (j0SmoothSqfK j₀ (axisD (π p.1) (F.1 + h p.2))).natDegree))
  set A_rgh := (univ : Finset (MonicDegK K n)).filter (fun F =>
    eventS h F.1 ∧ ∀ j : Fin d, ∃ i : Fin k, isRoughEventK Wstar y_min (axisD (π j) (F.1 + h i)))
  have hcov : A_bad ⊆ A_sqf ∪ A_sm ∪ A_rgh := by
    intro F hF
    obtain ⟨hS, hall⟩ := (Finset.mem_filter.mp hF).2
    by_cases h1 : ∃ j : Fin d, ∃ i : Fin k,
        hstar < (sqfullPartK (axisD (π j) (F.1 + h i))).natDegree
    · obtain ⟨j, i, hji⟩ := h1
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨(j, i), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ F, hji⟩⟩))
    · by_cases h2 : ∃ j : Fin d, ∃ i : Fin k,
          D₀ < (j0SmoothSqfK j₀ (axisD (π j) (F.1 + h i))).natDegree
      · obtain ⟨j, i, hji⟩ := h2
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨(j, i), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ F, hji⟩⟩))
      · push Not at h1 h2
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ F, hS, fun j => ?_⟩)
        obtain ⟨i, hi⟩ := hall j
        rcases hi with hsq | hsm | hrgh
        · exact absurd hsq (not_lt.mpr (h1 j i))
        · exact absurd hsm (not_lt.mpr (h2 j i))
        · exact ⟨i, hrgh⟩
  have hcard : A_bad.card ≤ A_sqf.card + A_sm.card + A_rgh.card :=
    (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hprob_split : probMonicDegK K n (fun F =>
      eventS h F ∧ ∀ j : Fin d, isAxisBadK (π j) h hstar j₀ D₀ Wstar y_min F) ≤
      (∑ p : Fin d × Fin k, probMonicDegK K n (fun F =>
        hstar < (sqfullPartK (axisD (π p.1) (F + h p.2))).natDegree)) +
      (∑ p : Fin d × Fin k, probMonicDegK K n (fun F =>
        D₀ < (j0SmoothSqfK j₀ (axisD (π p.1) (F + h p.2))).natDegree)) +
      probMonicDegK K n (fun F =>
        eventS h F ∧ ∀ j : Fin d, ∃ i : Fin k, isRoughEventK Wstar y_min (axisD (π j) (F + h i))) := by
    rw [probMonicDegK_eq_div, probMonicDegK_eq_div]
    simp_rw [probMonicDegK_eq_div, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (pow_nonneg hqpos.le n))
    have hsqf_c : A_sqf.card ≤ ∑ p : Fin d × Fin k,
        ((univ : Finset (MonicDegK K n)).filter (fun F =>
          hstar < (sqfullPartK (axisD (π p.1) (F.1 + h p.2))).natDegree)).card := Finset.card_biUnion_le
    have hsm_c : A_sm.card ≤ ∑ p : Fin d × Fin k,
        ((univ : Finset (MonicDegK K n)).filter (fun F =>
          D₀ < (j0SmoothSqfK j₀ (axisD (π p.1) (F.1 + h p.2))).natDegree)).card := Finset.card_biUnion_le
    have htot : A_bad.card ≤
        (∑ p : Fin d × Fin k, ((univ : Finset (MonicDegK K n)).filter (fun F =>
          hstar < (sqfullPartK (axisD (π p.1) (F.1 + h p.2))).natDegree)).card) +
        (∑ p : Fin d × Fin k, ((univ : Finset (MonicDegK K n)).filter (fun F =>
          D₀ < (j0SmoothSqfK j₀ (axisD (π p.1) (F.1 + h p.2))).natDegree)).card) +
        A_rgh.card := hcard.trans (Nat.add_le_add_right (Nat.add_le_add hsqf_c hsm_c) _)
    exact_mod_cast htot
  have hsqf_bd : (∑ p : Fin d × Fin k, probMonicDegK K n (fun F =>
      hstar < (sqfullPartK (axisD (π p.1) (F + h p.2))).natDegree)) ≤
      (d : ℝ) * (k : ℝ) * (12 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2)) := by
    calc _ ≤ ∑ _p : Fin d × Fin k, (12 : ℝ) * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) :=
          Finset.sum_le_sum (fun p _ => prob_axisD_sqfull_tail (hπm p.1) (hπi p.1) (hπd p.1) hodd hmW (hh_lt p.2))
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
  have hsm_bd : (∑ p : Fin d × Fin k, probMonicDegK K n (fun F =>
      D₀ < (j0SmoothSqfK j₀ (axisD (π p.1) (F + h p.2))).natDegree)) ≤
      (d : ℝ) * (k : ℝ) * ((qK K : ℝ) ^ (-(D₀ : ℝ) / (j₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ))) := by
    calc _ ≤ ∑ _p : Fin d × Fin k, ((qK K : ℝ) ^ (-(D₀ : ℝ) / (j₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ))) :=
          Finset.sum_le_sum (fun p _ => prob_axisD_smooth_tail hj0 (hπm p.1) (hπi p.1) (hπd p.1) hodd hmW (hh_lt p.2))
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
  have hrgh_bd := prob_eventS_and_all_rough_le (n := n) hd hDpos hjMin1 hjz hdz hzy hbudget hjMin_gt
    h π hπm hπi hdet2_ne hdet3_ne hDne0
  linarith

/-! ## Section 4: Cross-Collision Density Bound (`≤ (k * 2^j)^2 * dD * q^{-j₀}`) -/

/-- Cross-collision event across the `2^j * k` shifted fibres `(ε, i)` at direction `π_j`. -/
def hasCrossCollK {k n j : ℕ} (πj : K[X]) (h : Fin k → K[X]) (j₀ : ℕ)
    (us : List (degreeLT K n)) (hus : us.length = j) (x : degreeLT K n) : Prop :=
  ∃ (r₁ r₂ : (Fin j → Bool) × Fin k), r₁ ≠ r₂ ∧
    ∃ P : K[X], P.Monic ∧ Irreducible P ∧ j₀ < P.natDegree ∧
      P ∣ axisD πj ((monicOfDegLT (K := K) n (x + bitShiftSum us (r₁.1 ∘ Fin.cast hus))).1 + h r₁.2) ∧
      P ∣ axisD πj ((monicOfDegLT (K := K) n (x + bitShiftSum us (r₂.1 ∘ Fin.cast hus))).1 + h r₂.2)

private theorem card_degreeLTK_congr_le_qpow_sub {mW j₀ : ℕ} {P : K[X]}
    (hPm : P.Monic) (hPj0 : j₀ < P.natDegree) (hj0mW : j₀ ≤ mW) (r : K[X]) :
    ((univ : Finset (degreeLT K mW)).filter (fun w => P ∣ w.1 - r)).card ≤ qK K ^ (mW - j₀) := by
  have h1 := card_degreeLTK_congr_le (K := K) (N := mW) hPm r
  have hq2 : 2 ≤ qK K := two_le_qK (K := K)
  by_cases hle : P.natDegree ≤ mW
  · have hdiv : qK K ^ mW / qK K ^ P.natDegree = qK K ^ (mW - P.natDegree) := by
      have hmul : qK K ^ mW = qK K ^ P.natDegree * qK K ^ (mW - P.natDegree) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hmul, Nat.mul_div_right _ (Nat.pow_pos qK_pos)]
    have hpow_le : qK K ^ (mW - P.natDegree) ≤ qK K ^ (mW - j₀ - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h1le : 1 ≤ qK K ^ (mW - j₀ - 1) := Nat.one_le_pow _ _ qK_pos
    have hmul2 : 2 * qK K ^ (mW - j₀ - 1) ≤ qK K ^ (mW - j₀) := by
      have hsucc : mW - j₀ = (mW - j₀ - 1) + 1 := by omega
      calc 2 * qK K ^ (mW - j₀ - 1) ≤ qK K * qK K ^ (mW - j₀ - 1) := Nat.mul_le_mul_right _ hq2
        _ = qK K ^ ((mW - j₀ - 1) + 1) := by rw [pow_succ, mul_comm]
        _ = qK K ^ (mW - j₀) := by rw [← hsucc]
    omega
  · push Not at hle
    have hlt : qK K ^ mW < qK K ^ P.natDegree := Nat.pow_lt_pow_right (by omega) hle
    have hdiv0 : qK K ^ mW / qK K ^ P.natDegree = 0 := Nat.div_eq_of_lt hlt
    have h1le : 1 ≤ qK K ^ (mW - j₀) := Nat.one_le_pow _ _ qK_pos
    omega

/-- Bijection between `Fin j → degreeLT K mW` and `listProd` of `j` axis subgroups. -/
private theorem sum_listProd_axisSubgroups {n mW d : ℕ} (j : Fin d)
    (π : Fin d → K[X]) (hπ0 : ∀ l, π l ≠ 0)
    (hdeg : ∀ l, (π l).natDegree + 2 * mW ≤ n + 1)
    (f : List (degreeLT K n) → ℝ) :
    let Ys := (List.finRange j.1).map (fun l =>
      axisSubgroupK (π ⟨l.1, Nat.lt_trans l.2 j.2⟩) (hdeg ⟨l.1, Nat.lt_trans l.2 j.2⟩))
    (∑ us ∈ listProd Ys, f us) =
      ∑ Ws : Fin j.1 → degreeLT K mW,
        f ((List.finRange j.1).map (fun l =>
          axisShiftEl (π ⟨l.1, Nat.lt_trans l.2 j.2⟩) (hdeg ⟨l.1, Nat.lt_trans l.2 j.2⟩) (Ws l))) := by
  have hgen : ∀ (t : ℕ) (πs : Fin t → K[X]) (h0 : ∀ l, πs l ≠ 0)
      (hd : ∀ l, (πs l).natDegree + 2 * mW ≤ n + 1) (g : List (degreeLT K n) → ℝ),
      (∑ us ∈ listProd ((List.finRange t).map (fun l => axisSubgroupK (πs l) (hd l))), g us) =
        ∑ Ws : Fin t → degreeLT K mW,
          g ((List.finRange t).map (fun l => axisShiftEl (πs l) (hd l) (Ws l))) := by
    intro t
    induction t with
    | zero =>
      intro πs _ _ g
      simp only [List.finRange_zero, List.map_nil, listProd, Finset.sum_singleton]
      have huniq : (univ : Finset (Fin 0 → degreeLT K mW)) = {Fin.elim0} := by
        ext W; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact Fin.elim0 i
      rw [huniq, Finset.sum_singleton]
    | succ t ih =>
      intro πs h0 hd g
      rw [List.finRange_succ, List.map_cons, sum_listProd_cons]
      rw [sum_axisSubgroupK_eq (h0 0) (hd 0)]
      have hmap_tail : ((List.finRange t).map Fin.succ).map (fun l => axisSubgroupK (πs l) (hd l)) =
          (List.finRange t).map (fun l => axisSubgroupK (πs l.succ) (hd l.succ)) := by
        rw [List.map_map]; rfl
      simp_rw [hmap_tail]
      have hinner : ∀ W₀ : degreeLT K mW,
          (∑ us ∈ listProd ((List.finRange t).map (fun l => axisSubgroupK (πs l.succ) (hd l.succ))),
            g (axisShiftEl (πs 0) (hd 0) W₀ :: us)) =
          ∑ Wt : Fin t → degreeLT K mW,
            g (axisShiftEl (πs 0) (hd 0) W₀ ::
              (List.finRange t).map (fun l => axisShiftEl (πs l.succ) (hd l.succ) (Wt l))) :=
        fun W₀ => ih (fun l => πs l.succ) (fun l => h0 l.succ) (fun l => hd l.succ)
          (fun us => g (axisShiftEl (πs 0) (hd 0) W₀ :: us))
      simp_rw [hinner]
      let e : (degreeLT K mW × (Fin t → degreeLT K mW)) ≃ (Fin (t + 1) → degreeLT K mW) :=
        { toFun := fun p i => Fin.cases p.1 p.2 i
          invFun := fun W => (W 0, fun l => W l.succ)
          left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
          right_inv := fun _ => funext fun i => by refine Fin.cases rfl (fun _ => rfl) i }
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ (fun ⟨W₀, Wt⟩ => ?_)
      congr 1
      simp only [List.map_cons, List.map_map]
      exact congrArg₂ List.cons rfl (List.map_congr_left (fun _ _ => rfl))
  exact hgen j.1 (fun l => π ⟨l.1, Nat.lt_trans l.2 j.2⟩)
    (fun l => hπ0 ⟨l.1, Nat.lt_trans l.2 j.2⟩)
    (fun l => hdeg ⟨l.1, Nat.lt_trans l.2 j.2⟩) f

/-- Cross-collision density average over `(us, x)` is at most `(k * 2^j)^2 * dD * q^{-j₀}`. -/
theorem cross_collision_avg_le {k d n r₀ dD mW j₀ Hmax : ℕ} (j : Fin d)
    (hodd : n + r₀ = 2 * dD + 1) (hmW : dD + mW = n)
    (hj0mW : j₀ ≤ mW) (hHlt : Hmax < r₀) (hr0H : r₀ + Hmax ≤ j₀) (h2r0 : 2 * r₀ ≤ j₀)
    (h : Fin k → K[X]) (hinj : Function.Injective h)
    (hh_H : ∀ i, (h i).natDegree ≤ Hmax) (hh_lt : ∀ i, (h i).natDegree < n)
    (π : Fin d → K[X])
    (hπm : ∀ l, (π l).Monic) (hπi : ∀ l, Irreducible (π l)) (hπd : ∀ l, (π l).natDegree = r₀)
    (hdet2_ne : ∀ a b : Fin d, a ≠ b → axisDet (π a) (π b) ≠ 0) :
    let hdeg : ∀ l : Fin d, (π l).natDegree + 2 * mW ≤ n + 1 := fun l => by rw [hπd l]; omega
    let Ys := (List.finRange j.1).map (fun l =>
      axisSubgroupK (π ⟨l.1, Nat.lt_trans l.2 j.2⟩) (hdeg ⟨l.1, Nat.lt_trans l.2 j.2⟩))
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ∑ us ∈ listProd Ys, (1 / (Fintype.card (degreeLT K n) : ℝ)) *
        ∑ x : degreeLT K n,
          (if hlen : us.length = j.1 then
            (if hasCrossCollK (π j) h j₀ us hlen x then (1 : ℝ) else 0)
          else 0) ≤
      (((k * 2 ^ j.1 : ℕ) : ℝ) ^ 2) * (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
  intro hdeg Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hGpos : (0 : ℝ) < (Fintype.card (degreeLT K n) : ℝ) := by
    rw [card_degreeLTK, Nat.cast_pow]; exact pow_pos hqpos n
  have hprod_eq : (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod =
      ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 := by
    have hmap : Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ)) =
        List.replicate j.1 ((1 : ℝ) / (qK K : ℝ) ^ mW) := by
      dsimp only [Ys]; rw [List.map_map]
      refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
      simp only [List.getElem_map, List.getElem_replicate, Function.comp_apply]
      rw [subgroupCard_axisSubgroupK (hπm _).ne_zero (hdeg _), Nat.cast_pow]
    rw [hmap, List.prod_replicate]
  rw [hprod_eq, sum_listProd_axisSubgroups j π (fun l => (hπm l).ne_zero) hdeg]
  let usOf : (Fin j.1 → degreeLT K mW) → List (degreeLT K n) := fun Ws =>
    (List.finRange j.1).map (fun l =>
      axisShiftEl (π ⟨l.1, Nat.lt_trans l.2 j.2⟩) (hdeg ⟨l.1, Nat.lt_trans l.2 j.2⟩) (Ws l))
  have husLen : ∀ Ws, (usOf Ws).length = j.1 := fun Ws => by simp [usOf]
  have hbit_eq : ∀ (Ws : Fin j.1 → degreeLT K mW) (ε : Fin j.1 → Bool),
      (bitShiftSum (usOf Ws) (ε ∘ Fin.cast (husLen Ws))).1 =
        ∑ l : Fin j.1, if ε l then π ⟨l.1, Nat.lt_trans l.2 j.2⟩ * (Ws l).1 ^ 2 else 0 := by
    intro Ws ε
    unfold bitShiftSum
    have hval : ∀ (s : Finset (Fin (usOf Ws).length)) (g : Fin (usOf Ws).length → degreeLT K n),
        (∑ i ∈ s, g i).1 = ∑ i ∈ s, (g i).1 := fun s g => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih
    rw [hval]
    refine Fintype.sum_equiv (finCongr (husLen Ws)) _ _ (fun i => ?_)
    simp only [finCongr_apply, Function.comp_apply]
    have hilt : i.1 < j.1 := by have h1 := i.2; have h2 := husLen Ws; omega
    by_cases hε : ε (Fin.cast (husLen Ws) i) = true
    · simp only [hε, ↓reduceIte]
      have hget : ((usOf Ws)[i.1]'(i.2)).1 =
          π ⟨i.1, Nat.lt_trans hilt j.2⟩ * (Ws (Fin.cast (husLen Ws) i)).1 ^ 2 := by
        simp only [usOf, List.getElem_map, List.getElem_finRange, axisShiftEl]; rfl
      exact hget
    · simp [hε]
  let pairColl : ((Fin j.1 → Bool) × Fin k) → ((Fin j.1 → Bool) × Fin k) →
      (Fin j.1 → degreeLT K mW) → degreeLT K n → Prop := fun r₁ r₂ Ws x =>
    ∃ P : K[X], P.Monic ∧ Irreducible P ∧ j₀ < P.natDegree ∧
      P ∣ axisD (π j) ((monicOfDegLT (K := K) n (x + bitShiftSum (usOf Ws) (r₁.1 ∘ Fin.cast (husLen Ws)))).1 + h r₁.2) ∧
      P ∣ axisD (π j) ((monicOfDegLT (K := K) n (x + bitShiftSum (usOf Ws) (r₂.1 ∘ Fin.cast (husLen Ws)))).1 + h r₂.2)
  have hpair_bd : ∀ (r₁ r₂ : (Fin j.1 → Bool) × Fin k), r₁ ≠ r₂ →
      ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
        ∑ Ws : Fin j.1 → degreeLT K mW, (1 / (Fintype.card (degreeLT K n) : ℝ)) *
          ∑ x : degreeLT K n, (if pairColl r₁ r₂ Ws x then (1 : ℝ) else 0) ≤
        (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
    intro r₁ r₂ hne
    by_cases hεeq : r₁.1 = r₂.1
    · have hi_ne : r₁.2 ≠ r₂.2 := fun hi => hne (Prod.ext hεeq hi)
      have hnone : ∀ Ws x, ¬ pairColl r₁ r₂ Ws x := by
        intro Ws x ⟨P, _, _, hPj0, hd1, hd2⟩
        have hdiff : P ∣ axisD (π j) (h r₁.2 + h r₂.2) := by
          have heq : axisD (π j) (h r₁.2 + h r₂.2) =
              axisD (π j) ((monicOfDegLT (K := K) n (x + bitShiftSum (usOf Ws) (r₁.1 ∘ Fin.cast (husLen Ws)))).1 + h r₁.2) +
              axisD (π j) ((monicOfDegLT (K := K) n (x + bitShiftSum (usOf Ws) (r₂.1 ∘ Fin.cast (husLen Ws)))).1 + h r₂.2) := by
            rw [← axisD_add, hεeq]
            congr 1
            set F := (monicOfDegLT (K := K) n (x + bitShiftSum (usOf Ws) (r₂.1 ∘ Fin.cast (husLen Ws)))).1
            calc h r₁.2 + h r₂.2 = (F + F) + h r₁.2 + h r₂.2 := by rw [add_self_polyK, zero_add]
              _ = (F + h r₁.2) + (F + h r₂.2) := by ring
          rw [heq]; exact dvd_add hd1 hd2
        have hg0 : h r₁.2 + h r₂.2 ≠ 0 := fun h0 => hi_ne (hinj (add_eq_zero_iff_eq_polyK.mp h0))
        have hgdeg : (h r₁.2 + h r₂.2).natDegree ≤ Hmax :=
          (Polynomial.natDegree_add_le _ _).trans (max_le (hh_H r₁.2) (hh_H r₂.2))
        have hax0 : axisD (π j) (h r₁.2 + h r₂.2) ≠ 0 := by
          intro hz
          have hsq : π j * (h r₁.2 + h r₂.2) = (axisE (π j) (h r₁.2 + h r₂.2)) ^ 2 := by
            have hid := axis_frob_identity (π j) (h r₁.2 + h r₂.2); rw [hz] at hid; simpa using hid
          have hPr : Prime (π j) := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hπi j)
          obtain ⟨Q, hQ⟩ := hPr.dvd_of_dvd_pow ⟨h r₁.2 + h r₂.2, hsq.symm⟩
          have hπg : π j ∣ h r₁.2 + h r₂.2 := ⟨Q ^ 2, mul_left_cancel₀ (hπm j).ne_zero (by rw [hsq, hQ]; ring)⟩
          have hle := Polynomial.natDegree_le_of_dvd hπg hg0
          rw [hπd j] at hle; omega
        have haxdeg : (axisD (π j) (h r₁.2 + h r₂.2)).natDegree ≤ r₀ + Hmax :=
          axisD_natDegree_le (le_of_eq (hπd j)) hgdeg
        have hPle := Polynomial.natDegree_le_of_dvd hdiff hax0
        omega
      have hsum0 : (∑ Ws : Fin j.1 → degreeLT K mW, (1 / (Fintype.card (degreeLT K n) : ℝ)) *
          ∑ x : degreeLT K n, (if pairColl r₁ r₂ Ws x then (1 : ℝ) else 0)) = 0 := by
        refine Finset.sum_eq_zero (fun Ws _ => ?_)
        rw [Finset.sum_eq_zero (fun x _ => ite_eq_right (hnone Ws x)), mul_zero]
      rw [hsum0, mul_zero]; positivity
    · have hex_l0 : ∃ l₀ : Fin j.1, r₁.1 l₀ ≠ r₂.1 l₀ := by
        by_contra hall; push Not at hall; exact hεeq (funext hall)
      obtain ⟨l₀, hl0⟩ := hex_l0
      have hsymm : ∀ (a b : (Fin j.1 → Bool) × Fin k), a.1 l₀ = false → b.1 l₀ = true →
          ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
            ∑ Ws : Fin j.1 → degreeLT K mW, (1 / (Fintype.card (degreeLT K n) : ℝ)) *
              ∑ x : degreeLT K n, (if pairColl a b Ws x then (1 : ℝ) else 0) ≤
            (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
        intro a b ha0 hb0
        rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc,
          mul_comm (((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1), mul_assoc, Finset.mul_sum]
        suffices hfx : ∀ x : degreeLT K n,
            ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
              ∑ Ws : Fin j.1 → degreeLT K mW, (if pairColl a b Ws x then (1 : ℝ) else 0) ≤
              (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) by
          calc (1 / (Fintype.card (degreeLT K n) : ℝ)) *
                ∑ x : degreeLT K n, (((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
                  ∑ Ws : Fin j.1 → degreeLT K mW, (if pairColl a b Ws x then (1 : ℝ) else 0))
              ≤ (1 / (Fintype.card (degreeLT K n) : ℝ)) *
                ∑ _x : degreeLT K n, ((dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ))) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hfx x)) (by positivity)
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
                one_div_mul_cancel hGpos.ne', one_mul]
        intro x
        let eSplit := Equiv.piSplitAt l₀ (fun _ : Fin j.1 => degreeLT K mW)
        rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
        have hpow_split : ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 =
            ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ (j.1 - 1) * ((1 : ℝ) / (qK K : ℝ) ^ mW) := by
          have hjpos : 1 ≤ j.1 := Nat.pos_of_ne_zero (fun h0 => by have := l₀.2; omega)
          rw [← pow_succ, Nat.sub_add_cancel hjpos]
        rw [hpow_split, mul_assoc, Finset.mul_sum]
        have hcard_rest : (Fintype.card ({l : Fin j.1 // l ≠ l₀} → degreeLT K mW) : ℝ) =
            ((qK K : ℝ) ^ mW) ^ (j.1 - 1) := by
          rw [Fintype.card_fun, card_degreeLTK, Fintype.card_subtype_compl, Fintype.card_fin,
            Fintype.card_subtype_eq, Nat.cast_pow, Nat.cast_pow]
        suffices hinner : ∀ Wrest : {l : Fin j.1 // l ≠ l₀} → degreeLT K mW,
            ((1 : ℝ) / (qK K : ℝ) ^ mW) *
              ∑ W : degreeLT K mW, (if pairColl a b (eSplit.symm (W, Wrest)) x then (1 : ℝ) else 0) ≤
              (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) by
          calc ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ (j.1 - 1) *
                ∑ Wrest : {l : Fin j.1 // l ≠ l₀} → degreeLT K mW,
                  ((1 : ℝ) / (qK K : ℝ) ^ mW) *
                    ∑ W : degreeLT K mW, (if pairColl a b (eSplit.symm (W, Wrest)) x then (1 : ℝ) else 0)
              ≤ ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ (j.1 - 1) *
                ∑ _Wrest : {l : Fin j.1 // l ≠ l₀} → degreeLT K mW,
                  ((dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ))) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun Wrest _ => hinner Wrest)) (by positivity)
            _ = _ := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_rest, ← mul_assoc,
                  ← mul_pow, one_div_mul_cancel (pow_ne_zero mW hqpos.ne'), one_pow, one_mul]
        intro Wrest
        let Ws0 : Fin j.1 → degreeLT K mW := eSplit.symm (0, Wrest)
        let Da : K[X] := axisD (π j) ((monicOfDegLT (K := K) n (x + bitShiftSum (usOf Ws0) (a.1 ∘ Fin.cast (husLen Ws0)))).1 + h a.2)
        let Db0 : K[X] := axisD (π j) ((monicOfDegLT (K := K) n (x + bitShiftSum (usOf Ws0) (b.1 ∘ Fin.cast (husLen Ws0)))).1 + h b.2)
        let l0_d : Fin d := ⟨l₀.1, Nat.lt_trans l₀.2 j.2⟩
        have hl0_ne_j : j ≠ l0_d := fun h => by
          have hv := congrArg Fin.val h; dsimp only [l0_d] at hv; have := l₀.2; omega
        have hDa_indep : ∀ W : degreeLT K mW,
            axisD (π j) ((monicOfDegLT (K := K) n (x + bitShiftSum (usOf (eSplit.symm (W, Wrest))) (a.1 ∘ Fin.cast (husLen _)))).1 + h a.2) = Da := by
          intro W; dsimp only [Da]; congr 2; rw [monicOfDegLT_add, monicOfDegLT_add]; congr 1
          rw [hbit_eq, hbit_eq]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          by_cases hl : l = l₀
          · subst hl; simp [ha0]
          · simp [Ws0, eSplit, Equiv.piSplitAt_symm_apply, hl]
        have hDb_lin : ∀ W : degreeLT K mW,
            axisD (π j) ((monicOfDegLT (K := K) n (x + bitShiftSum (usOf (eSplit.symm (W, Wrest))) (b.1 ∘ Fin.cast (husLen _)))).1 + h b.2) =
              Db0 + axisDet (π j) (π l0_d) * W.1 := by
          intro W
          have hbit_diff : (bitShiftSum (usOf (eSplit.symm (W, Wrest))) (b.1 ∘ Fin.cast (husLen _))).1 =
              (bitShiftSum (usOf Ws0) (b.1 ∘ Fin.cast (husLen Ws0))).1 + π l0_d * W.1 ^ 2 := by
            rw [hbit_eq, hbit_eq]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)]
            have hrest_eq : (∑ l ∈ univ.erase l₀,
                if b.1 l then π ⟨l.1, Nat.lt_trans l.2 j.2⟩ * (eSplit.symm (W, Wrest) l).1 ^ 2 else 0) =
                ∑ l ∈ univ.erase l₀, if b.1 l then π ⟨l.1, Nat.lt_trans l.2 j.2⟩ * (Ws0 l).1 ^ 2 else 0 :=
              Finset.sum_congr rfl (fun l hl => by
                have hne' : l ≠ l₀ := Finset.ne_of_mem_erase hl
                simp [Ws0, eSplit, Equiv.piSplitAt_symm_apply, hne'])
            rw [hrest_eq]; simp only [hb0, ↓reduceIte, Ws0, eSplit, Equiv.piSplitAt_symm_apply,
              ↓reduceDIte, ZeroMemClass.coe_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
            change π l0_d * W.1 ^ 2 + _ = _ + π l0_d * W.1 ^ 2; ring
          have hF_eq : (monicOfDegLT (K := K) n (x + bitShiftSum (usOf (eSplit.symm (W, Wrest))) (b.1 ∘ Fin.cast (husLen _)))).1 + h b.2 =
              ((monicOfDegLT (K := K) n (x + bitShiftSum (usOf Ws0) (b.1 ∘ Fin.cast (husLen Ws0)))).1 + h b.2) +
                π l0_d * W.1 ^ 2 := by
            rw [monicOfDegLT_add, monicOfDegLT_add, hbit_diff]; ring
          rw [hF_eq, axisD_add_other_pi_mul_sq]
        have hDa_deg : Da.Monic ∧ Da.natDegree = dD := by
          let F_a := monicOfDegLT (K := K) n (x + bitShiftSum (usOf Ws0) (a.1 ∘ Fin.cast (husLen Ws0)))
          obtain ⟨hm, hd'⟩ := monic_add_shift_of_lt F_a.2.1 F_a.2.2 (hh_lt a.2)
          have hmul : (π j * (F_a.1 + h a.2)).natDegree = 2 * dD + 1 := by
            rw [Polynomial.natDegree_mul (hπm j).ne_zero hm.ne_zero, hπd j, hd']; omega
          have hax := axisD_monic_and_deg_of_odd_prod (hπm j) hm hmul
          exact ⟨hax.1, hax.2.1⟩
        have hcard_Da : (irredSuppK Da).card ≤ dD := by
          have hprod_dvd : (∏ P ∈ irredSuppK Da, P) ∣ Da := by
            refine Finset.prod_dvd_of_coprime ?_ (fun P hP => ((mem_irredSuppK_iff hDa_deg.1.ne_zero).mp hP).2.2)
            intro P hP Q hQ hPQ
            exact (irreducible_of_mem_irredSuppK hP).coprime_iff_not_dvd.mpr (fun hd =>
              hPQ (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hP) (monic_of_mem_irredSuppK hQ)
                (prime_of_mem_irredSuppK hP) (prime_of_mem_irredSuppK hQ) hd))
          have hdeg_le := Polynomial.natDegree_le_of_dvd hprod_dvd hDa_deg.1.ne_zero
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => monic_of_mem_irredSuppK hP), hDa_deg.2] at hdeg_le
          calc (irredSuppK Da).card = ∑ _P ∈ irredSuppK Da, 1 := by simp
            _ ≤ ∑ P ∈ irredSuppK Da, P.natDegree :=
                Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP))
            _ ≤ dD := hdeg_le
        set S_P := (irredSuppK Da).filter (fun P => j₀ < P.natDegree)
        have hcovW : (univ : Finset (degreeLT K mW)).filter (fun W => pairColl a b (eSplit.symm (W, Wrest)) x) ⊆
            S_P.biUnion (fun P => (univ : Finset (degreeLT K mW)).filter (fun W => P ∣ Db0 + axisDet (π j) (π l0_d) * W.1)) := by
          intro W hW
          obtain ⟨P, hPm, hPi, hPj0, hd1, hd2⟩ := (Finset.mem_filter.mp hW).2
          rw [hDa_indep W] at hd1; rw [hDb_lin W] at hd2
          exact Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr
            ⟨(mem_irredSuppK_iff hDa_deg.1.ne_zero).mpr ⟨hPm, hPi, hd1⟩, hPj0⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ W, hd2⟩⟩
        have hPcnt : ∀ P ∈ S_P,
            ((univ : Finset (degreeLT K mW)).filter (fun W => P ∣ Db0 + axisDet (π j) (π l0_d) * W.1)).card ≤
              qK K ^ (mW - j₀) := by
          intro P hP
          have hPmem := (Finset.mem_filter.mp hP).1
          have hPj0 := (Finset.mem_filter.mp hP).2
          have hPm := monic_of_mem_irredSuppK hPmem
          have hPi := irreducible_of_mem_irredSuppK hPmem
          have hnd_det : ¬ (P ∣ axisDet (π j) (π l0_d)) := by
            intro hdvd
            have hle := Polynomial.natDegree_le_of_dvd hdvd (hdet2_ne j l0_d hl0_ne_j)
            have hdet_deg := axisDet_natDegree_le (le_of_eq (hπd j)) (le_of_eq (hπd l0_d))
            omega
          obtain ⟨u, v, huv⟩ := (hPi.coprime_iff_not_dvd.mpr hnd_det).symm
          have hinv : P ∣ axisDet (π j) (π l0_d) * u - 1 := ⟨-v, by linear_combination huv⟩
          have hsub_W : (univ : Finset (degreeLT K mW)).filter (fun W => P ∣ Db0 + axisDet (π j) (π l0_d) * W.1) ⊆
              (univ : Finset (degreeLT K mW)).filter (fun W => P ∣ W.1 - u * Db0) := by
            intro W hW
            have hd := (Finset.mem_filter.mp hW).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ W, ?_⟩
            have heq : W.1 - u * Db0 =
                u * (Db0 + axisDet (π j) (π l0_d) * W.1) - (axisDet (π j) (π l0_d) * u - 1) * W.1 -
                  (2 : K[X]) * (u * Db0) := by ring
            rw [heq, two_eq_zero_polyK, zero_mul, sub_zero]
            exact dvd_sub (dvd_mul_of_dvd_right hd u) (dvd_mul_of_dvd_left hinv W.1)
          exact (Finset.card_le_card hsub_W).trans (card_degreeLTK_congr_le_qpow_sub hPm hPj0 hj0mW (u * Db0))
        have hsum_eq : (∑ W : degreeLT K mW, (if pairColl a b (eSplit.symm (W, Wrest)) x then (1 : ℝ) else 0)) =
            (((univ : Finset (degreeLT K mW)).filter (fun W => pairColl a b (eSplit.symm (W, Wrest)) x)).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum_eq]
        have hcardW : ((univ : Finset (degreeLT K mW)).filter (fun W => pairColl a b (eSplit.symm (W, Wrest)) x)).card ≤
            dD * qK K ^ (mW - j₀) := by
          calc _ ≤ ∑ P ∈ S_P, ((univ : Finset (degreeLT K mW)).filter (fun W => P ∣ Db0 + axisDet (π j) (π l0_d) * W.1)).card :=
                (Finset.card_le_card hcovW).trans Finset.card_biUnion_le
            _ ≤ ∑ _P ∈ S_P, qK K ^ (mW - j₀) := Finset.sum_le_sum hPcnt
            _ = S_P.card * qK K ^ (mW - j₀) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ dD * qK K ^ (mW - j₀) :=
                Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.filter_subset _ _)).trans hcard_Da)
        calc ((1 : ℝ) / (qK K : ℝ) ^ mW) *
              (((univ : Finset (degreeLT K mW)).filter (fun W => pairColl a b (eSplit.symm (W, Wrest)) x)).card : ℝ)
            ≤ ((1 : ℝ) / (qK K : ℝ) ^ mW) * ((dD * qK K ^ (mW - j₀) : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hcardW) (by positivity)
          _ = (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
              push_cast
              rw [zpow_neg, zpow_natCast]
              have hpm : (qK K : ℝ) ^ mW = (qK K : ℝ) ^ j₀ * (qK K : ℝ) ^ (mW - j₀) := by
                rw [← pow_add, Nat.add_sub_of_le hj0mW]
              rw [hpm]; field_simp [hqpos.ne']
      cases h1 : r₁.1 l₀ <;> cases h2 : r₂.1 l₀
      · exact absurd (h1.trans h2.symm) hl0
      · exact hsymm r₁ r₂ h1 h2
      · have heq_sym : ∀ Ws x, pairColl r₁ r₂ Ws x ↔ pairColl r₂ r₁ Ws x := fun Ws x => by
          unfold pairColl; exact ⟨fun ⟨P, a, b, c, d1, d2⟩ => ⟨P, a, b, c, d2, d1⟩,
            fun ⟨P, a, b, c, d1, d2⟩ => ⟨P, a, b, c, d2, d1⟩⟩
        simp_rw [heq_sym]
        exact hsymm r₂ r₁ h2 h1
      · exact absurd (h1.trans h2.symm) hl0
  let Pairs := (univ : Finset (((Fin j.1 → Bool) × Fin k) × ((Fin j.1 → Bool) × Fin k))).filter (fun p => p.1 ≠ p.2)
  have hpt : ∀ Ws x,
      (if hlen : (usOf Ws).length = j.1 then
        (if hasCrossCollK (π j) h j₀ (usOf Ws) hlen x then (1 : ℝ) else 0)
      else 0) ≤
      ∑ p ∈ Pairs, (if pairColl p.1 p.2 Ws x then (1 : ℝ) else 0) := by
    intro Ws x
    rw [dite_eq_left (husLen Ws)]
    by_cases hc : hasCrossCollK (π j) h j₀ (usOf Ws) (husLen Ws) x
    · rw [ite_eq_left hc]
      obtain ⟨r₁, r₂, hne, hP⟩ := hc
      have hmem : (r₁, r₂) ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      simpa [pairColl, hP] using Finset.single_le_sum
        (f := fun p : (((Fin j.1 → Bool) × Fin k) × ((Fin j.1 → Bool) × Fin k)) =>
          if pairColl p.1 p.2 Ws x then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hmem
    · rw [ite_eq_right hc]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  calc ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
        ∑ Ws : Fin j.1 → degreeLT K mW, (1 / (Fintype.card (degreeLT K n) : ℝ)) *
          ∑ x : degreeLT K n,
            (if hlen : (usOf Ws).length = j.1 then
              (if hasCrossCollK (π j) h j₀ (usOf Ws) hlen x then (1 : ℝ) else 0)
            else 0)
      ≤ ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
        ∑ Ws : Fin j.1 → degreeLT K mW, (1 / (Fintype.card (degreeLT K n) : ℝ)) *
          ∑ x : degreeLT K n, ∑ p ∈ Pairs, (if pairColl p.1 p.2 Ws x then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun Ws _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hpt Ws x)) (by positivity))) (by positivity)
    _ = ∑ p ∈ Pairs, ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
          ∑ Ws : Fin j.1 → degreeLT K mW, (1 / (Fintype.card (degreeLT K n) : ℝ)) *
            ∑ x : degreeLT K n, (if pairColl p.1 p.2 Ws x then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        have h1 : ∀ Ws : Fin j.1 → degreeLT K mW,
            (∑ x : degreeLT K n, ∑ p ∈ Pairs,
              ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
                ((1 / (Fintype.card (degreeLT K n) : ℝ)) * (if pairColl p.1 p.2 Ws x then (1 : ℝ) else 0))) =
            ∑ p ∈ Pairs, ∑ x : degreeLT K n,
              ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
                ((1 / (Fintype.card (degreeLT K n) : ℝ)) * (if pairColl p.1 p.2 Ws x then (1 : ℝ) else 0)) :=
          fun _ => Finset.sum_comm
        simp_rw [h1]
        exact Finset.sum_comm
    _ ≤ ∑ _p ∈ Pairs, ((dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ))) :=
        Finset.sum_le_sum (fun p hp => hpair_bd p.1 p.2 (Finset.mem_filter.mp hp).2)
    _ = (Pairs.card : ℝ) * ((dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((k * 2 ^ j.1 : ℕ) : ℝ) ^ 2) * (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hc : Pairs.card ≤ (k * 2 ^ j.1) ^ 2 := by
          calc Pairs.card ≤ (univ : Finset (((Fin j.1 → Bool) × Fin k) × ((Fin j.1 → Bool) × Fin k))).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
            _ = (k * 2 ^ j.1) ^ 2 := by
                rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
                  Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]; ring
        exact_mod_cast hc

end SuperPolyChar2.Part32d
