import SuperPolyChar2.Part32b2GenLamVdCEngine

namespace SuperPolyChar2.Part32b

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part29c1
open SuperPolyChar2.Part32a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## Section 3: Lemma 2.1 ($d$-Step CS), Lemma 2.2 ($B^{\mathrm{Rough}}$ Selector) & Multi-Axis Master Inequality -/

private theorem deltaOneR_mul {G : Type*} [Add G] (δ : G) (f g : G → ℝ) (x : G) :
    deltaOneR δ (fun y => f y * g y) x = deltaOneR δ f x * deltaOneR δ g x := by
  unfold deltaOneR; ring

private theorem deltaListR_mul {G : Type*} [Add G] (ds : List G) (f g : G → ℝ) (x : G) :
    deltaListR ds (fun y => f y * g y) x = deltaListR ds f x * deltaListR ds g x := by
  induction ds generalizing f g x with
  | nil => rfl
  | cons d ds ih =>
    simp only [deltaListR]
    have h1 : deltaOneR d (fun y => f y * g y) = fun y => deltaOneR d f y * deltaOneR d g y :=
      funext (fun y => deltaOneR_mul d f g y)
    rw [h1, ih]

private theorem deltaListR_abs_le_one {G : Type*} [Add G] (ds : List G) {f : G → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (x : G) : |deltaListR ds f x| ≤ 1 := by
  induction ds generalizing f x with
  | nil => exact hf x
  | cons d ds ih =>
    exact ih (fun y => by
      unfold deltaOneR; rw [abs_mul]
      exact (mul_le_mul (hf y) (hf (y + d)) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)) x

private theorem deltaListR_inv {G : Type*} [AddCommGroup G] (ds : List G) {Y : AddSubgroup G}
    {f : G → ℝ} (hinv : ∀ x y, y ∈ Y → f (x + y) = f x) (x y : G) (hy : y ∈ Y) :
    deltaListR ds f (x + y) = deltaListR ds f x := by
  induction ds generalizing f x with
  | nil => exact hinv x y hy
  | cons d ds ih =>
    refine ih (fun z w hw => ?_) x
    unfold deltaOneR
    rw [hinv z w hw, show z + w + d = (z + d) + w by abel, hinv (z + d) w hw]

/-- **Lemma 2.1 (General $d$-Step Cauchy–Schwarz Direction Elimination)**:
Over any finite abelian group `G`, subgroups `Y₀, ..., Y_{t-1}` and final subgroup `Ylast`,
with `g_l` invariant under `Y_l` and `|g_l| ≤ 1`, and `gLast` invariant under `Ylast`:
eliminating `g₀, ..., g_{t-1}` via `t` Cauchy–Schwarz steps yields the `2^t`-th power bound
in terms of the `Ylast`-fibre average of `deltaListR us M`! -/
theorem d_step_cs_direction_elim {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (steps : List (AddSubgroup G × (G → ℝ)))
    (habs : ∀ p ∈ steps, ∀ x, |p.2 x| ≤ 1)
    (hinv : ∀ p ∈ steps, ∀ x y, y ∈ p.1 → p.2 (x + y) = p.2 x)
    (Ylast : AddSubgroup G) (gLast M : G → ℝ)
    (hinvLast : ∀ x y, y ∈ Ylast → gLast (x + y) = gLast x) :
    let Ys := steps.map Prod.fst
    |(∑ x : G, M x * gLast x * (steps.map (fun p => p.2 x)).prod) / (Fintype.card G : ℝ)| ^
        (2 ^ steps.length) ≤
      (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
        ∑ us ∈ listProd Ys,
          (1 / (Fintype.card G : ℝ)) *
            ∑ x : G, |deltaListR us gLast x| *
              |(1 / (subgroupCard Ylast : ℝ)) *
                ∑ v ∈ Finset.univ.filter (· ∈ Ylast), deltaListR us M (x + v)| := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : Nonempty G := ⟨0⟩; exact_mod_cast Fintype.card_pos (α := G)
  have hYlast_pos : (0 : ℝ) < (subgroupCard Ylast : ℝ) := by exact_mod_cast subgroupCard_pos Ylast
  -- Prove the n-step CS induction by induction on `n = l.length`
  have hind : ∀ (n : ℕ) (l : List (AddSubgroup G × (G → ℝ))), l.length = n →
      (∀ p ∈ l, ∀ x, |p.2 x| ≤ 1) →
      (∀ p ∈ l, ∀ x y, y ∈ p.1 → p.2 (x + y) = p.2 x) →
      ∀ (F : G → ℝ),
      |(∑ x : G, F x * (l.map (fun p => p.2 x)).prod) / (Fintype.card G : ℝ)| ^ (2 ^ n) ≤
        ((l.map Prod.fst).map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ us ∈ listProd (l.map Prod.fst),
            |(∑ x : G, deltaListR us F x) / (Fintype.card G : ℝ)| := by
    intro n
    induction n with
    | zero =>
      intro l hlen _ _ F
      cases l with
      | nil => simp [listProd, deltaListR]
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro l hlen hl_abs hl_inv F
      cases l with
      | nil => simp at hlen
      | cons p l =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        have hp_abs := hl_abs p (List.mem_cons_self ..)
        have hp_inv := hl_inv p (List.mem_cons_self ..)
        have hl_abs' : ∀ q ∈ l, ∀ x, |q.2 x| ≤ 1 := fun q hq => hl_abs q (List.mem_cons_of_mem p hq)
        have hl_inv' : ∀ q ∈ l, ∀ x y, y ∈ q.1 → q.2 (x + y) = q.2 x := fun q hq => hl_inv q (List.mem_cons_of_mem p hq)
        have hrewrite : (∑ x : G, F x * ((p :: l).map (fun q => q.2 x)).prod) =
            ∑ x : G, p.2 x * (F x * (l.map (fun q => q.2 x)).prod) :=
          Finset.sum_congr rfl (fun x _ => by simp only [List.map_cons, List.prod_cons]; ring)
        have hstep := weightedSubgroupCS_step p.1 p.2 (fun x => F x * (l.map (fun q => q.2 x)).prod) hp_abs hp_inv
        rw [← hrewrite] at hstep
        have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
        rw [hpow, pow_mul]
        have hYpos : (0 : ℝ) < (subgroupCard p.1 : ℝ) := by exact_mod_cast subgroupCard_pos p.1
        have hne_p : (Finset.univ.filter (· ∈ p.1)).Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, p.1.zero_mem⟩⟩
        have hcard_p : ((Finset.univ.filter (· ∈ p.1)).card : ℝ) = (subgroupCard p.1 : ℝ) := rfl
        have hjen := avg_pow_two_pow_le (Finset.univ.filter (· ∈ p.1)) hne_p
          (fun δ => |(∑ x : G, deltaOneR δ (fun x => F x * (l.map (fun q => q.2 x)).prod) x) / (Fintype.card G : ℝ)|)
          (fun _ _ => abs_nonneg _) n
        rw [hcard_p] at hjen
        have hstep_pow : (|(∑ x : G, F x * ((p :: l).map (fun q => q.2 x)).prod) / (Fintype.card G : ℝ)| ^ 2) ^
            (2 ^ n) ≤
            (1 / (subgroupCard p.1 : ℝ)) *
              ∑ δ ∈ Finset.univ.filter (· ∈ p.1),
                |(∑ x : G, deltaOneR δ (fun x => F x * (l.map (fun q => q.2 x)).prod) x) /
                  (Fintype.card G : ℝ)| ^ (2 ^ n) := by
          calc _ ≤ ((1 / (subgroupCard p.1 : ℝ)) * ∑ δ ∈ Finset.univ.filter (· ∈ p.1),
                |(∑ x : G, deltaOneR δ (fun x => F x * (l.map (fun q => q.2 x)).prod) x) /
                  (Fintype.card G : ℝ)|) ^ (2 ^ n) :=
                pow_le_pow_left₀ (sq_nonneg _) hstep _
            _ = ((∑ δ ∈ Finset.univ.filter (· ∈ p.1),
                |(∑ x : G, deltaOneR δ (fun x => F x * (l.map (fun q => q.2 x)).prod) x) /
                  (Fintype.card G : ℝ)|) / (subgroupCard p.1 : ℝ)) ^ (2 ^ n) := by rw [one_div_mul_eq_div]
            _ ≤ _ := hjen.trans_eq (by rw [one_div_mul_eq_div])
        refine hstep_pow.trans ?_
        simp only [List.map_cons, List.prod_cons, sum_listProd_cons]
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun δ _ => ?_)
        have hprod_delta_list : ∀ (ls : List (AddSubgroup G × (G → ℝ))) (x : G),
            deltaOneR δ (fun y => (ls.map (fun q => q.2 y)).prod) x =
              ((ls.map (fun q => (q.1, deltaOneR δ q.2))).map (fun q => q.2 x)).prod := by
          intro ls; induction ls with
          | nil => intro x; simp [deltaOneR]
          | cons q ls' ihls => intro x; simp only [List.map_cons, List.prod_cons]; rw [deltaOneR_mul, ihls]
        have hprod_delta : ∀ x, deltaOneR δ (fun y => F y * (l.map (fun q => q.2 y)).prod) x =
            deltaOneR δ F x * ((l.map (fun q => (q.1, deltaOneR δ q.2))).map (fun q => q.2 x)).prod := by
          intro x; rw [deltaOneR_mul, hprod_delta_list]
        simp_rw [hprod_delta]
        have hl_abs_d : ∀ q ∈ l.map (fun q => (q.1, deltaOneR δ q.2)), ∀ x, |q.2 x| ≤ 1 := by
          intro q hq x; obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
          exact deltaListR_abs_le_one [δ] (hl_abs' q₀ hq₀) x
        have hl_inv_d : ∀ q ∈ l.map (fun q => (q.1, deltaOneR δ q.2)), ∀ x y, y ∈ q.1 → q.2 (x + y) = q.2 x := by
          intro q hq x y hy; obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
          exact deltaListR_inv [δ] (hl_inv' q₀ hq₀) x y hy
        have hih := ih (l.map (fun q => (q.1, deltaOneR δ q.2))) (by simp [hlen]) hl_abs_d hl_inv_d (deltaOneR δ F)
        have hfst_map : (l.map (fun q => (q.1, deltaOneR δ q.2))).map Prod.fst = l.map Prod.fst := by
          rw [List.map_map]; rfl
        rw [hfst_map] at hih
        exact hih
  have h1 := hind steps.length steps rfl habs hinv (fun x => M x * gLast x)
  have hprod_nn : 0 ≤ ((steps.map Prod.fst).map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
    List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
  refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun us _ => ?_)) hprod_nn)
  have hmul_eq : ∀ x, deltaListR us (fun y => M y * gLast y) x = deltaListR us M x * deltaListR us gLast x :=
    fun x => deltaListR_mul us M gLast x
  simp_rw [hmul_eq]
  -- Translate by v ∈ Ylast and average, pulling Ylast-invariant `deltaListR us gLast` outside
  have hinv_us : ∀ x v, v ∈ Ylast → deltaListR us gLast (x + v) = deltaListR us gLast x :=
    fun x v hv => deltaListR_inv us hinvLast x v hv
  have hshift_sum : ∀ v ∈ Finset.univ.filter (· ∈ Ylast),
      (∑ x : G, deltaListR us M x * deltaListR us gLast x) =
        ∑ x : G, deltaListR us gLast x * deltaListR us M (x + v) := by
    intro v hv
    have hvY : v ∈ Ylast := (Finset.mem_filter.mp hv).2
    refine (Fintype.sum_equiv (Equiv.addRight v) _ _ (fun x => ?_)).symm
    change deltaListR us gLast x * deltaListR us M (x + v) =
      deltaListR us M (x + v) * deltaListR us gLast (x + v)
    rw [hinv_us x v hvY, mul_comm]
  have havg_eq : (∑ x : G, deltaListR us M x * deltaListR us gLast x) =
      ∑ x : G, deltaListR us gLast x *
        ((1 / (subgroupCard Ylast : ℝ)) * ∑ v ∈ Finset.univ.filter (· ∈ Ylast), deltaListR us M (x + v)) := by
    have hcard_filt : ((Finset.univ.filter (· ∈ Ylast)).card : ℝ) = (subgroupCard Ylast : ℝ) := rfl
    calc (∑ x : G, deltaListR us M x * deltaListR us gLast x)
        = (1 / (subgroupCard Ylast : ℝ)) * ∑ v ∈ Finset.univ.filter (· ∈ Ylast),
            (∑ x : G, deltaListR us M x * deltaListR us gLast x) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_filt, ← mul_assoc, one_div_mul_cancel hYlast_pos.ne', one_mul]
      _ = (1 / (subgroupCard Ylast : ℝ)) * ∑ v ∈ Finset.univ.filter (· ∈ Ylast),
            (∑ x : G, deltaListR us gLast x * deltaListR us M (x + v)) := by
          congr 1; exact Finset.sum_congr rfl hshift_sum
      _ = ∑ x : G, (1 / (subgroupCard Ylast : ℝ)) *
            ∑ v ∈ Finset.univ.filter (· ∈ Ylast), deltaListR us gLast x * deltaListR us M (x + v) := by
          rw [Finset.sum_comm, Finset.mul_sum]
      _ = _ := Finset.sum_congr rfl (fun x _ => by rw [← Finset.mul_sum]; ring)
  rw [havg_eq, abs_div, abs_of_pos hGpos, div_eq_inv_mul, ← one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
  rw [abs_mul]

/-! ### Lemma 2.2: `I_Mid`-Free 3-Case Selector via Tiny-Cofactor Rough Event `B^Rough` -/

/-- Tiny-cofactor rough event `B^Rough(W*, y_min)(D)`:
there exists a monic divisor `A ∣ D` with `deg A ≤ W*` such that every irreducible divisor
of `D /ₘ A` has degree `≥ y_min`. -/
def isRoughEventK (Wstar y_min : ℕ) (D : K[X]) : Prop :=
  ∃ A : K[X], A.Monic ∧ A ∣ D ∧ A.natDegree ≤ Wstar ∧
    ∀ P ∈ irredSuppK (D /ₘ A), y_min ≤ P.natDegree

omit [Fintype K] [CharP K 2] in
/-- **Lemma 2.2 ($I_{\mathrm{Mid}}$-Free 3-Case Selector — incorporating Referee $+4$ slack fix)**:
If `Drem ∣ D` is monic squarefree with every prime `> L`, `deg Drem ≥ (mW + 1) / 2`,
`2 * D.natDegree + 6 * L < 3 * mW`, `L ≤ mW / 4`, `D.natDegree - (mW - L) ≤ Wstar`,
and `¬ isRoughEventK Wstar (mW / 2 - L) D`, then `Drem` has a monic squarefree divisor `Qstar`
with `(mW + 1) / 2 ≤ Qstar.natDegree ≤ mW - L` satisfying one of:
- **Case 2**: `(irredSuppK Qstar).card = 1`;
- **Case 4**: `(irredSuppK Qstar).card = 2`;
- **Case 3**: `Qstar.natDegree ≤ mW - mW / 4`. -/
theorem exists_three_case_target_of_not_rough {D Drem : K[X]} {mW L Wstar : ℕ}
    (hDm : D.Monic) (hDrem_m : Drem.Monic) (hDrem_sqf : Squarefree Drem) (hDrem_dvd : Drem ∣ D)
    (hL_gt : ∀ P ∈ irredSuppK Drem, L < P.natDegree)
    (hDrem_deg : (mW + 1) / 2 ≤ Drem.natDegree)
    (hdeg_slack : 2 * D.natDegree + 6 * L < 3 * mW)
    (hLmW : L ≤ mW / 4) (hmW4 : 4 ≤ mW)
    (hWstar : D.natDegree - (mW - L) ≤ Wstar)
    (hnotRough : ¬ isRoughEventK Wstar (mW / 2 - L) D) :
    ∃ Qstar : K[X], Qstar.Monic ∧ Squarefree Qstar ∧ Qstar ∣ Drem ∧
      (mW + 1) / 2 ≤ Qstar.natDegree ∧ Qstar.natDegree ≤ mW - L ∧
      ((irredSuppK Qstar).card = 1 ∨ (irredSuppK Qstar).card = 2 ∨ Qstar.natDegree ≤ mW - mW / 4) := by
  set S := irredSuppK Drem
  have hS_mon : ∀ P ∈ S, P.Monic := fun _ hP => monic_of_mem_irredSuppK hP
  have hS_pr : ∀ P ∈ S, Prime P := fun _ hP => prime_of_mem_irredSuppK hP
  have hDrem_eq : Drem = ∏ P ∈ S, P := eq_prod_irredSuppK_of_monic_sqf hDrem_m hDrem_sqf
  have hDrem_sum : Drem.natDegree = ∑ P ∈ S, P.natDegree := by
    conv_lhs => rw [hDrem_eq]; exact Polynomial.natDegree_prod_of_monic S _ hS_mon
  have hmkQ : ∀ T : Finset K[X], T ⊆ S →
      let Q := ∏ P ∈ T, P
      Q.Monic ∧ Squarefree Q ∧ Q ∣ Drem ∧ Q.natDegree = ∑ P ∈ T, P.natDegree ∧
      irredSuppK Q = T := by
    intro T hTS Q
    have hTm : ∀ P ∈ T, P.Monic := fun P hP => hS_mon P (hTS hP)
    have hTpr : ∀ P ∈ T, Prime P := fun P hP => hS_pr P (hTS hP)
    have hQm : Q.Monic := Polynomial.monic_prod_of_monic T id hTm
    have hQeq_supp : irredSuppK Q = T := irredSuppK_prod_monic_primes T (fun P hP => ⟨hTm P hP, hTpr P hP⟩)
    have hQdvd : Q ∣ Drem := by rw [hDrem_eq]; exact Finset.prod_dvd_prod_of_subset _ _ _ hTS
    have hQsqf : Squarefree Q := hDrem_sqf.squarefree_of_dvd hQdvd
    exact ⟨hQm, hQsqf, hQdvd, Polynomial.natDegree_prod_of_monic T id hTm, hQeq_supp⟩
  have hnot_big : ∀ T : Finset K[X], T ⊆ S →
      mW - L < (∑ P ∈ T, P.natDegree) →
      (∀ P ∈ T, mW / 2 - L ≤ P.natDegree) → False := by
    intro T hTS hdegT hminT
    obtain ⟨hQm, _, hQdvd, hQdeg, hQsupp⟩ := hmkQ T hTS
    set Q := ∏ P ∈ T, P
    have hQD : Q ∣ D := dvd_trans hQdvd hDrem_dvd
    set A := D /ₘ Q
    have hQA : Q * A = D := by
      have h1 := Polynomial.modByMonic_add_div D Q
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hQm).mpr hQD, zero_add] at h1; exact h1
    have hAm : A.Monic := by
      rw [Polynomial.Monic]
      have hlc := congrArg Polynomial.leadingCoeff hQA
      rw [Polynomial.leadingCoeff_mul, hQm.leadingCoeff, one_mul, hDm.leadingCoeff] at hlc
      exact hlc
    have hAD : A ∣ D := ⟨Q, by rw [mul_comm, hQA]⟩
    have hdivA : D /ₘ A = Q := by
      have h1 := Polynomial.modByMonic_add_div D A
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hAm).mpr hAD, zero_add] at h1
      exact mul_left_cancel₀ hAm.ne_zero (by rw [h1, mul_comm, hQA])
    have hAdeg : A.natDegree ≤ Wstar := by
      have hsum : Q.natDegree + A.natDegree = D.natDegree := by
        rw [← Polynomial.natDegree_mul hQm.ne_zero hAm.ne_zero, hQA]
      omega
    exact hnotRough ⟨A, hAm, hAD, hAdeg, fun P hP => by
      rw [hdivA, hQsupp] at hP; exact hminT P hP⟩
  have hSne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hDrem_sum; omega
  obtain ⟨P₁, hP1S, hP1max⟩ := Finset.exists_max_image S Polynomial.natDegree hSne
  have hP1_le : P₁.natDegree ≤ mW - L := by
    by_contra hgt; push Not at hgt
    exact hnot_big {P₁} (Finset.singleton_subset_iff.mpr hP1S)
      (by simpa using hgt) (fun P hP => by rw [Finset.mem_singleton.mp hP]; omega)
  by_cases hC2 : (mW + 1) / 2 ≤ P₁.natDegree
  · obtain ⟨hQm, hQsqf, hQdvd, hQdeg, hQsupp⟩ := hmkQ {P₁} (Finset.singleton_subset_iff.mpr hP1S)
    exact ⟨∏ P ∈ ({P₁} : Finset K[X]), P, hQm, hQsqf, hQdvd, by simpa [hQdeg] using hC2,
      by simpa [hQdeg] using hP1_le, Or.inl (by rw [hQsupp, Finset.card_singleton])⟩
  · push Not at hC2
    by_cases hC4 : ∃ P₂ ∈ S.erase P₁,
        (mW + 1) / 2 ≤ P₁.natDegree + P₂.natDegree ∧ P₁.natDegree + P₂.natDegree ≤ mW - L
    · obtain ⟨P₂, hP2e, hlo, hhi⟩ := hC4
      have hne12 : P₁ ≠ P₂ := (Finset.ne_of_mem_erase hP2e).symm
      have hsub : ({P₁, P₂} : Finset K[X]) ⊆ S := by
        intro P hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
        rcases hP with rfl | rfl
        · exact hP1S
        · exact Finset.mem_of_mem_erase hP2e
      obtain ⟨hQm, hQsqf, hQdvd, hQdeg, hQsupp⟩ := hmkQ {P₁, P₂} hsub
      rw [Finset.sum_pair hne12] at hQdeg
      exact ⟨∏ P ∈ ({P₁, P₂} : Finset K[X]), P, hQm, hQsqf, hQdvd, by omega, by omega,
        Or.inr (Or.inl (by rw [hQsupp, Finset.card_pair hne12]))⟩
    · push Not at hC4
      -- Subclaim A: `P₁.natDegree < mW / 2 - L` (uses referee's +4 slack fix!)
      have hP1_small : P₁.natDegree < mW / 2 - L := by
        by_contra hbig; push Not at hbig
        have hbig_rest : ∀ P ∈ S.erase P₁, mW / 2 - L + 2 ≤ P.natDegree := by
          intro P hPe
          have hPS := Finset.mem_of_mem_erase hPe
          have hPL := hL_gt P hPS
          have hgt_hi := hC4 P hPe (by omega)
          omega
        have hEr_ne : (S.erase P₁).Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hS1 : S = {P₁} := by
            ext P; simp only [Finset.mem_singleton]
            constructor
            · intro hP; by_contra hne
              have : P ∈ S.erase P₁ := Finset.mem_erase.mpr ⟨hne, hP⟩
              rw [hemp] at this; exact Finset.notMem_empty P this
            · rintro rfl; exact hP1S
          rw [hS1, Finset.sum_singleton] at hDrem_sum; omega
        by_cases hcard2 : 2 ≤ (S.erase P₁).card
        · obtain ⟨P₂, hP2e, P₃, hP3e, h23⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.erase P₁).card)
          have h12 : P₁ ≠ P₂ := (Finset.ne_of_mem_erase hP2e).symm
          have h13 : P₁ ≠ P₃ := (Finset.ne_of_mem_erase hP3e).symm
          have hsub3 : ({P₁, P₂, P₃} : Finset K[X]) ⊆ S := by
            intro P hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
            rcases hP with rfl | rfl | rfl
            · exact hP1S
            · exact Finset.mem_of_mem_erase hP2e
            · exact Finset.mem_of_mem_erase hP3e
          have hsum3 : P₁.natDegree + P₂.natDegree + P₃.natDegree ≤ D.natDegree := by
            have hle1 : (∑ P ∈ ({P₁, P₂, P₃} : Finset K[X]), P.natDegree) ≤ ∑ P ∈ S, P.natDegree :=
              Finset.sum_le_sum_of_subset hsub3
            have hle2 : Drem.natDegree ≤ D.natDegree := Polynomial.natDegree_le_of_dvd hDrem_dvd hDm.ne_zero
            rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hle1
            omega
          have h2 := hbig_rest P₂ hP2e
          have h3 := hbig_rest P₃ hP3e
          omega
        · have hcard1 : (S.erase P₁).card = 1 := by
            have := Finset.card_pos.mpr hEr_ne; omega
          obtain ⟨P₂, hEr_eq⟩ := Finset.card_eq_one.mp hcard1
          have hP2e : P₂ ∈ S.erase P₁ := by rw [hEr_eq]; exact Finset.mem_singleton_self P₂
          have h12 : P₁ ≠ P₂ := (Finset.ne_of_mem_erase hP2e).symm
          have hS2 : S = {P₁, P₂} := by
            ext P; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hP; by_cases h1 : P = P₁
              · exact Or.inl h1
              · have hm : P ∈ S.erase P₁ := Finset.mem_erase.mpr ⟨h1, hP⟩
                rw [hEr_eq, Finset.mem_singleton] at hm; exact Or.inr hm
            · rintro (rfl | rfl)
              · exact hP1S
              · exact Finset.mem_of_mem_erase hP2e
          have h2 := hbig_rest P₂ hP2e
          have hgt_hi := hC4 P₂ hP2e (by omega)
          exact hnot_big S (Finset.Subset.refl S) (by rw [hS2, Finset.sum_pair h12]; exact hgt_hi)
            (fun P hP => by
              rw [hS2] at hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
              rcases hP with rfl | rfl <;> omega)
      -- Subclaim B: every P ∈ S.erase P₁ has deg P ≤ mW / 4
      have hrest_quarter : ∀ P ∈ S.erase P₁, P.natDegree ≤ mW / 4 := by
        intro P hPe
        have hle1 : P.natDegree ≤ P₁.natDegree := hP1max P (Finset.mem_of_mem_erase hPe)
        have hlt_lo : P₁.natDegree + P.natDegree < (mW + 1) / 2 := by
          by_contra hge; push Not at hge
          have hgt := hC4 P hPe hge
          omega
        omega
      -- Case 3: greedily build T ⊆ S starting from {P₁} until sum ≥ (mW + 1) / 2
      have hgreedy : ∀ (R : Finset K[X]), R ⊆ S.erase P₁ →
          (mW + 1) / 2 ≤ P₁.natDegree + ∑ P ∈ R, P.natDegree →
          ∃ T ⊆ R, (mW + 1) / 2 ≤ P₁.natDegree + ∑ P ∈ T, P.natDegree ∧
            P₁.natDegree + ∑ P ∈ T, P.natDegree ≤ mW - mW / 4 := by
        intro R
        induction R using Finset.induction_on with
        | empty => intro _ hge; simp at hge; omega
        | insert a R ha ih =>
          intro hsub hge
          by_cases hR : (mW + 1) / 2 ≤ P₁.natDegree + ∑ P ∈ R, P.natDegree
          · obtain ⟨T, hTR, hlo, hhi⟩ := ih (Finset.Subset.trans (Finset.subset_insert a R) hsub) hR
            exact ⟨T, Finset.Subset.trans hTR (Finset.subset_insert a R), hlo, hhi⟩
          · push Not at hR
            have ha_le : a.natDegree ≤ mW / 4 := hrest_quarter a (hsub (Finset.mem_insert_self a R))
            refine ⟨insert a R, Finset.Subset.refl _, hge, ?_⟩
            rw [Finset.sum_insert ha]; omega
      have hEr_sum : P₁.natDegree + ∑ P ∈ S.erase P₁, P.natDegree = Drem.natDegree := by
        rw [hDrem_sum, Finset.add_sum_erase S _ hP1S]
      obtain ⟨T, hTsub, hTlo, hThi⟩ := hgreedy (S.erase P₁) (Finset.Subset.refl _) (by omega)
      have hP1nT : P₁ ∉ T := fun h => (Finset.notMem_erase P₁ S) (hTsub h)
      have hsubS : insert P₁ T ⊆ S := by
        intro P hP; rcases Finset.mem_insert.mp hP with rfl | hPT
        · exact hP1S
        · exact Finset.mem_of_mem_erase (hTsub hPT)
      obtain ⟨hQm, hQsqf, hQdvd, hQdeg, _⟩ := hmkQ (insert P₁ T) hsubS
      rw [Finset.sum_insert hP1nT] at hQdeg
      exact ⟨∏ P ∈ insert P₁ T, P, hQm, hQsqf, hQdvd, by omega, by omega, Or.inr (Or.inr (by omega))⟩

/-! ### Multi-Axis Telescoping & $d$-Fold Master Inequality -/

omit [Field K] [Fintype K] [CharP K 2] in
/-- Exact pointwise telescoping identity for `d` indicators `E : Fin d → ℝ`:
`1 = ∑ j : Fin d, (∏ l < j, E l) * (1 - E j) + ∏ j : Fin d, E j`. -/
theorem telescoping_prod_identity : ∀ (d : ℕ) (E : Fin d → ℝ),
    (1 : ℝ) =
      (∑ j : Fin d, (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩) * (1 - E j)) +
      ∏ j : Fin d, E j := by
  intro d
  induction d with
  | zero => intro E; simp
  | succ d ih =>
    intro E
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hih := ih (fun j : Fin d => E j.castSucc)
    have hsum_eq : (∑ j : Fin d, (∏ l : Fin j.castSucc.1, E ⟨l.1, Nat.lt_trans l.2 j.castSucc.2⟩) * (1 - E j.castSucc)) =
        ∑ j : Fin d, (∏ l : Fin j.1, E (Fin.castSucc ⟨l.1, Nat.lt_trans l.2 j.2⟩)) * (1 - E j.castSucc) := rfl
    have hlast_eq : (∏ l : Fin (Fin.last d).1, E ⟨l.1, Nat.lt_trans l.2 (Fin.last d).2⟩) =
        ∏ j : Fin d, E j.castSucc := rfl
    rw [hsum_eq, hlast_eq]
    linarith

omit [Field K] [Fintype K] [CharP K 2] in
/-- **Multi-Axis Telescoping Triangle Inequality**:
Splits any bounded average `|(∑ x ∈ S, M x) / S.card|` into `d` good telescoping terms
`T_j` plus the `d`-way bad-set intersection density `R_d`. -/
theorem multi_axis_telescoping_bound {α : Type*} (S : Finset α) (hSne : S.Nonempty)
    (d : ℕ) (M : α → ℝ) (hM : ∀ x ∈ S, |M x| ≤ 1)
    (E : Fin d → α → ℝ) (hE0 : ∀ j, ∀ x ∈ S, 0 ≤ E j x) :
    |(∑ x ∈ S, M x) / (S.card : ℝ)| ≤
      (∑ j : Fin d,
        |(∑ x ∈ S, M x * (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) / (S.card : ℝ)|) +
      (∑ x ∈ S, ∏ j : Fin d, E j x) / (S.card : ℝ) := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hSne
  have hsplit : (∑ x ∈ S, M x) =
      (∑ j : Fin d, ∑ x ∈ S, M x * (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) +
      ∑ x ∈ S, M x * ∏ j : Fin d, E j x := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have ht := telescoping_prod_identity d (fun j => E j x)
    calc M x = M x * 1 := (mul_one _).symm
      _ = M x * ((∑ j : Fin d, (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) +
            ∏ j : Fin d, E j x) := by rw [← ht]
      _ = _ := by rw [mul_add, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hsplit, add_div]
  have h1 : |((∑ j : Fin d, ∑ x ∈ S, M x * (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) / (S.card : ℝ)) +
      (∑ x ∈ S, M x * ∏ j : Fin d, E j x) / (S.card : ℝ)| ≤
      |(∑ j : Fin d, ∑ x ∈ S, M x * (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) / (S.card : ℝ)| +
      |(∑ x ∈ S, M x * ∏ j : Fin d, E j x) / (S.card : ℝ)| := abs_add_le _ _
  refine h1.trans (add_le_add ?_ ?_)
  · rw [Finset.sum_div]; exact Finset.abs_sum_le_sum_abs _ _
  · rw [abs_div, abs_of_pos hSpos]
    refine div_le_div_of_nonneg_right ?_ hSpos.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x hx => ?_))
    rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg (fun j _ => hE0 j x hx))]
    exact (mul_le_mul_of_nonneg_right (hM x hx) (Finset.prod_nonneg (fun j _ => hE0 j x hx))).trans_eq (one_mul _)

omit [Field K] [Fintype K] [CharP K 2] in
/-- **$d$-Fold Multi-Axis Induction Master Inequality**:
Combines good-fibre power-saving bounds `|T_j| ≤ C₂ / m^A` (`A ≥ d`) on all `d` directions
with a `d`-axis bad-set intersection density bound `≤ C₁ * (log m / m)^d` into the clean
arbitrary-polynomial Chowla bound `≤ (C₁ + d * C₂) * (log m / m)^d` for all `m ≥ 3`! -/
theorem multi_axis_poly_decay_master {α : Type*} (S : Finset α) (hSne : S.Nonempty)
    {d A m : ℕ} (hdA : d ≤ A) (hm3 : 3 ≤ m)
    (M : α → ℝ) (hM : ∀ x ∈ S, |M x| ≤ 1)
    (E : Fin d → α → ℝ) (hE0 : ∀ j, ∀ x ∈ S, 0 ≤ E j x)
    {C₁ C₂ : ℝ} (hC2 : 0 ≤ C₂)
    (hgood : ∀ j : Fin d,
      |(∑ x ∈ S, M x * (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) / (S.card : ℝ)| ≤
        C₂ / (m : ℝ) ^ A)
    (hbad : (∑ x ∈ S, ∏ j : Fin d, E j x) / (S.card : ℝ) ≤
      C₁ * (Real.log (m : ℝ) / (m : ℝ)) ^ d) :
    |(∑ x ∈ S, M x) / (S.card : ℝ)| ≤
      (C₁ + (d : ℝ) * C₂) * (Real.log (m : ℝ) / (m : ℝ)) ^ d := by
  have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
    rw [Real.le_log_iff_exp_le hm_pos]
    have hexp : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    linarith
  have hinv_le : 1 / (m : ℝ) ^ A ≤ (Real.log (m : ℝ) / (m : ℝ)) ^ d := by
    rw [div_pow, one_div]
    calc ((m : ℝ) ^ A)⁻¹
        ≤ ((m : ℝ) ^ d)⁻¹ := inv_anti₀ (pow_pos hm_pos d) (pow_le_pow_right₀ hm_ge1 hdA)
      _ = 1 / (m : ℝ) ^ d := (one_div _).symm
      _ ≤ Real.log (m : ℝ) ^ d / (m : ℝ) ^ d :=
          div_le_div_of_nonneg_right (one_le_pow₀ hlog_ge1) (pow_nonneg hm_pos.le d)
  have hsum_good : (∑ j : Fin d,
      |(∑ x ∈ S, M x * (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) / (S.card : ℝ)|) ≤
      ((d : ℝ) * C₂) * (Real.log (m : ℝ) / (m : ℝ)) ^ d := by
    calc _ ≤ ∑ _j : Fin d, (C₂ / (m : ℝ) ^ A) := Finset.sum_le_sum (fun j _ => hgood j)
      _ = (d : ℝ) * (C₂ * (1 / (m : ℝ) ^ A)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (d : ℝ) * (C₂ * (Real.log (m : ℝ) / (m : ℝ)) ^ d) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le hC2) (Nat.cast_nonneg d)
      _ = ((d : ℝ) * C₂) * (Real.log (m : ℝ) / (m : ℝ)) ^ d := by ring
  calc |(∑ x ∈ S, M x) / (S.card : ℝ)|
      ≤ (∑ j : Fin d,
          |(∑ x ∈ S, M x * (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) / (S.card : ℝ)|) +
        (∑ x ∈ S, ∏ j : Fin d, E j x) / (S.card : ℝ) :=
        multi_axis_telescoping_bound S hSne d M hM E hE0
    _ ≤ ((d : ℝ) * C₂) * (Real.log (m : ℝ) / (m : ℝ)) ^ d + C₁ * (Real.log (m : ℝ) / (m : ℝ)) ^ d :=
        add_le_add hsum_good hbad
    _ = (C₁ + (d : ℝ) * C₂) * (Real.log (m : ℝ) / (m : ℝ)) ^ d := by ring

end SuperPolyChar2.Part32b
