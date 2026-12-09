import Char2Chowla.Part27b2BSelbergAndRegime2Fq
import Char2Chowla.Part29c1GoodSetsAndPackingFq

/-!
# Frontier 4B — Part 33a: 1D Selberg Sieve in Arithmetic Progressions mod `Q` & AP Tail Densities

Over any characteristic-2 finite field `K` (including `K = ZMod 2`), establishes:
1. **Prime-Divisor Discarding** (`card_irred_dvd_le`): at most `N.natDegree / B` monic
   irreducibles of degree `B ≥ 1` divide a nonzero polynomial `N`.
2. **Exact AP Congruence Counting** (`card_degreeLTK_ap_dvd`, `card_degreeLTK_ap_dvd_le`,
   `card_monicDegK_ap_dvd`, `card_monicDegK_ap_dvd_le`): exact count `q^(N - deg D)` (when
   `deg D ≤ N`) and `≤ 1` (when `N < deg D`) of `a` with `D ∣ Q * a + C` for `IsCoprime Q D`.
3. **1D Selberg Sieve Core** (`selberg1_optimal_form_K`, `selberg1_J_lower_bound_K`,
   `selberg1_ap_irred_card_le`): elementary Brun–Titchmarsh upper bound
   `# {t ∈ degreeLT K N : Irreducible (Q * t + C) ∧ z < deg(Q * t + C)} ≤ 32 * q^N / (z + 1)`
   for any monic irreducible `Q` and `2 * z ≤ N`.
4. **AP Mod-`Q` Bad-Band, Smooth, and Squarefull Density Bounds** on both `Polynomial.degreeLT K m`
   and `MonicDegK K m`:
   - `density_apModQ_prime_band_le` (mid-band & `[aTop, m]` union bound),
   - `density_apModQ_high_prime_le` (`(m, d_max]` via 1D Selberg sieve on cofactors),
   - `density_apModQ_topBand_le` (combined `[aTop, d_max]`),
   - `density_apModQ_j0_smooth_tail_le` (`j₀`-smooth Rankin tail in AP mod `Q`),
   - `density_apModQ_sqfull_tail_le` (squarefull tail in AP mod `Q`).
-/

namespace SuperPolyChar2.Part33a

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2B
open Char2Chowla.Part29c1
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## Section 1: Prime-Divisor Discarding Lemma -/

omit [CharP K 2] in
/-- At most `N.natDegree / B` monic irreducibles of degree `B ≥ 1` divide a nonzero polynomial `N`. -/
theorem card_irred_dvd_le {N : K[X]} (hN : N ≠ 0) {B : ℕ} (hB : 1 ≤ B) :
    ((monicIrredFinsetK K B).filter (fun Q => Q ∣ N)).card ≤ N.natDegree / B := by
  set S := (monicIrredFinsetK K B).filter (fun Q => Q ∣ N)
  have hSmon : ∀ Q ∈ S, Q.Monic := fun Q hQ => (mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hQ).1).1
  have hSpr : ∀ Q ∈ S, Prime Q := fun Q hQ =>
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hQ).1).2.1
  have hSdeg : ∀ Q ∈ S, Q.natDegree = B := fun Q hQ => (mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hQ).1).2.2
  have hdvd : (∏ Q ∈ S, Q) ∣ N :=
    (prod_monic_primes_dvd_iff_K hSmon hSpr N).mpr (fun Q hQ => (Finset.mem_filter.mp hQ).2)
  have hle : (∏ Q ∈ S, Q).natDegree ≤ N.natDegree := Polynomial.natDegree_le_of_dvd hdvd hN
  rw [Polynomial.natDegree_prod_of_monic S _ hSmon,
    Finset.sum_congr rfl hSdeg, Finset.sum_const, smul_eq_mul] at hle
  exact (Nat.le_div_iff_mul_le (by omega : 0 < B)).mpr hle

/-! ## Section 2: Exact AP Congruence Counting over `degreeLT K N` and `MonicDegK K N` -/

omit [Fintype K] [CharP K 2] in
theorem modByMonic_mem_degreeLTK_33a {M : K[X]} (hMm : M.Monic) (p : K[X]) :
    p %ₘ M ∈ Polynomial.degreeLT K M.natDegree := by
  rw [Polynomial.mem_degreeLT]
  by_cases hM1 : M = 1
  · rw [hM1, Polynomial.modByMonic_one, Polynomial.degree_zero, Polynomial.natDegree_one]
    exact WithBot.bot_lt_coe 0
  · by_cases h0 : p %ₘ M = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree h0]
      exact WithBot.coe_lt_coe.mpr (Polynomial.natDegree_modByMonic_lt p hMm hM1)

omit [Fintype K] [CharP K 2] in
private theorem dvd_modByMonic_sub_33a (M p : K[X]) : M ∣ p %ₘ M - p :=
  ⟨-(p /ₘ M), by linear_combination Polynomial.modByMonic_add_div p M⟩

omit [Fintype K] [CharP K 2] in
theorem divByMonic_mem_degreeLTK_33a {N : ℕ} {D : K[X]} (hDm : D.Monic)
    {a : K[X]} (ha : a ∈ Polynomial.degreeLT K N) : a /ₘ D ∈ Polynomial.degreeLT K (N - D.natDegree) := by
  rw [Polynomial.mem_degreeLT]
  by_cases hq0 : a /ₘ D = 0
  · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  · have hm_lt : (a %ₘ D).degree < (D * (a /ₘ D)).degree := by
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hDm.ne_zero hq0), Polynomial.natDegree_mul hDm.ne_zero hq0]
      exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp (modByMonic_mem_degreeLTK_33a hDm a))
        (WithBot.coe_le_coe.mpr (Nat.le_add_right _ _))
    have hdeg_a : a.degree = (D * (a /ₘ D)).degree := by
      conv_lhs => rw [← Polynomial.modByMonic_add_div a D]
      exact Polynomial.degree_add_eq_right_of_degree_lt hm_lt
    have halt := Polynomial.mem_degreeLT.mp ha
    rw [hdeg_a, Polynomial.degree_eq_natDegree (mul_ne_zero hDm.ne_zero hq0), Polynomial.natDegree_mul hDm.ne_zero hq0] at halt
    have hnat : D.natDegree + (a /ₘ D).natDegree < N := WithBot.coe_lt_coe.mp halt
    rw [Polynomial.degree_eq_natDegree hq0]; exact_mod_cast (show (a /ₘ D).natDegree < N - D.natDegree by omega)

omit [CharP K 2] in
/-- Exact count of `a ∈ Polynomial.degreeLT K N` with `D ∣ Q * a + C`, when `D` is monic,
`IsCoprime Q D`, and `D.natDegree ≤ N`. -/
theorem card_degreeLTK_ap_dvd {N : ℕ} {Q D C : K[X]}
    (hDm : D.Monic) (hcop : IsCoprime Q D) (hDN : D.natDegree ≤ N) :
    letI : Fintype (Polynomial.degreeLT K N) := fintypeDegreeLTK K N
    ((Finset.univ : Finset (Polynomial.degreeLT K N)).filter (fun a => D ∣ Q * a.1 + C)).card =
      qK K ^ (N - D.natDegree) := by
  let _ : Fintype (Polynomial.degreeLT K N) := fintypeDegreeLTK K N
  let _ : Fintype (Polynomial.degreeLT K (N - D.natDegree)) := fintypeDegreeLTK K _
  have ⟨u, v, huv⟩ := hcop
  set r₀ : K[X] := (-(u * C)) %ₘ D
  have hr₀_mem : r₀ ∈ Polynomial.degreeLT K D.natDegree := modByMonic_mem_degreeLTK_33a hDm _
  have hr₀_sol : D ∣ Q * r₀ + C := by
    rw [show Q * r₀ + C = Q * (r₀ - (-(u * C))) - (u * Q - 1) * C by ring]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_modByMonic_sub_33a D _) Q) (dvd_mul_of_dvd_left ⟨-v, by linear_combination huv⟩ C)
  have hiff : ∀ a : K[X], D ∣ Q * a + C ↔ D ∣ a - r₀ := fun a =>
    ⟨fun hd => hcop.symm.dvd_of_dvd_mul_left (by rw [show Q * (a - r₀) = (Q * a + C) - (Q * r₀ + C) by ring]; exact dvd_sub hd hr₀_sol),
     fun hd => by rw [show Q * a + C = Q * (a - r₀) + (Q * r₀ + C) by ring]; exact dvd_add (dvd_mul_of_dvd_right hd Q) hr₀_sol⟩
  have hrem_eq : ∀ a : K[X], D ∣ a - r₀ → a %ₘ D = r₀ := fun a hd =>
    sub_eq_zero.mp (eq_zero_of_dvd_of_mem_degreeLTK hDm (sub_mem (modByMonic_mem_degreeLTK_33a hDm a) hr₀_mem)
      (by rw [show a %ₘ D - r₀ = (a %ₘ D - a) + (a - r₀) by ring]; exact dvd_add (dvd_modByMonic_sub_33a D a) hd))
  rw [← card_degreeLTK (K := K) (N - D.natDegree), ← Finset.card_univ]
  refine Finset.card_bij (fun a _ => ⟨a.1 /ₘ D, divByMonic_mem_degreeLTK_33a hDm a.2⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro a₁ ha₁ a₂ ha₂ heq
    have hdiv_eq : a₁.1 /ₘ D = a₂.1 /ₘ D := congrArg Subtype.val heq
    exact Subtype.ext (by rw [← Polynomial.modByMonic_add_div a₁.1 D, ← Polynomial.modByMonic_add_div a₂.1 D,
      hrem_eq a₁.1 ((hiff a₁.1).mp (Finset.mem_filter.mp ha₁).2),
      hrem_eq a₂.1 ((hiff a₂.1).mp (Finset.mem_filter.mp ha₂).2), hdiv_eq])
  · intro q _
    have ha_mem : r₀ + D * q.1 ∈ Polynomial.degreeLT K N := add_mem
      (Polynomial.mem_degreeLT.mpr (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hr₀_mem) (WithBot.coe_le_coe.mpr hDN)))
      (by rw [Polynomial.mem_degreeLT]; by_cases hq0 : q.1 = 0
          · rw [hq0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hqlt := natDegree_lt_of_mem_degreeLTK q.2 hq0
            rw [Polynomial.degree_eq_natDegree (mul_ne_zero hDm.ne_zero hq0), Polynomial.natDegree_mul hDm.ne_zero hq0]
            exact_mod_cast (show D.natDegree + q.1.natDegree < N by omega))
    refine ⟨⟨r₀ + D * q.1, ha_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr ⟨q.1, by ring⟩⟩, Subtype.ext ?_⟩
    have hrlt : r₀.degree < D.degree := by rw [Polynomial.degree_eq_natDegree hDm.ne_zero]; exact Polynomial.mem_degreeLT.mp hr₀_mem
    have hrem : (r₀ + D * q.1) %ₘ D = r₀ := by
      rw [Polynomial.add_modByMonic, (Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr (dvd_mul_right D q.1),
        add_zero, (Polynomial.modByMonic_eq_self_iff hDm).mpr hrlt]
    have hdiv := Polynomial.modByMonic_add_div (r₀ + D * q.1) D; rw [hrem] at hdiv
    exact mul_left_cancel₀ hDm.ne_zero (add_left_cancel hdiv)

omit [CharP K 2] in
/-- When `N < D.natDegree` and `IsCoprime Q D`, at most `1` element of `degreeLT K N` satisfies `D ∣ Q * a + C`. -/
theorem card_degreeLTK_ap_dvd_le_one {N : ℕ} {Q D C : K[X]}
    (hDm : D.Monic) (hcop : IsCoprime Q D) (hND : N ≤ D.natDegree) :
    letI : Fintype (Polynomial.degreeLT K N) := fintypeDegreeLTK K N
    ((Finset.univ : Finset (Polynomial.degreeLT K N)).filter (fun a => D ∣ Q * a.1 + C)).card ≤ 1 := by
  let _ : Fintype (Polynomial.degreeLT K N) := fintypeDegreeLTK K N
  refine Finset.card_le_one.mpr (fun a₁ ha₁ a₂ ha₂ => ?_)
  have hd1 := (Finset.mem_filter.mp ha₁).2
  have hd2 := (Finset.mem_filter.mp ha₂).2
  have hQdiff : D ∣ Q * (a₁.1 - a₂.1) := by
    rw [show Q * (a₁.1 - a₂.1) = (Q * a₁.1 + C) - (Q * a₂.1 + C) by ring]
    exact dvd_sub hd1 hd2
  have hdiff : D ∣ a₁.1 - a₂.1 := hcop.symm.dvd_of_dvd_mul_left hQdiff
  have hmem : a₁.1 - a₂.1 ∈ Polynomial.degreeLT K D.natDegree :=
    Polynomial.mem_degreeLT.mpr (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp (sub_mem a₁.2 a₂.2))
      (WithBot.coe_le_coe.mpr hND))
  exact Subtype.ext (sub_eq_zero.mp (eq_zero_of_dvd_of_mem_degreeLTK hDm hmem hdiff))

omit [CharP K 2] in
/-- Generic cardinality transfer between `MonicDegK K m` and `Polynomial.degreeLT K m` for any
predicate on `Q * a + C` (shifting `C ↦ C + Q * X^m`). -/
theorem card_monicDegK_ap_pred_eq {m : ℕ} (Q C : K[X]) (P : K[X] → Prop) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    ((Finset.univ : Finset (MonicDegK K m)).filter (fun a => P (Q * a.1 + C))).card =
      ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun t => P (Q * t.1 + (Q * Polynomial.X ^ m + C)))).card := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let e := degreeLTEquivMonicDegK K m
  refine Finset.card_bij (fun a _ => e.symm a) ?_ (fun _ _ _ _ h => e.symm.injective h) ?_
  · intro a ha; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hev : (e (e.symm a)).1 = a.1 := congrArg Subtype.val (e.apply_symm_apply a)
    have heq : Q * (e.symm a).1 + (Q * Polynomial.X ^ m + C) = Q * a.1 + C := by
      rw [← hev]; change Q * (e.symm a).1 + (Q * Polynomial.X ^ m + C) = Q * (Polynomial.X ^ m + (e.symm a).1) + C; ring
    rw [heq]; exact (Finset.mem_filter.mp ha).2
  · intro t ht; refine ⟨e t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply t⟩
    change P (Q * (Polynomial.X ^ m + t.1) + C)
    rw [show Q * (Polynomial.X ^ m + t.1) + C = Q * t.1 + (Q * Polynomial.X ^ m + C) by ring]
    exact (Finset.mem_filter.mp ht).2

omit [CharP K 2] in
/-- Exact AP congruence count on `MonicDegK K N`. -/
theorem card_monicDegK_ap_dvd {N : ℕ} {Q D C : K[X]}
    (hDm : D.Monic) (hcop : IsCoprime Q D) (hDN : D.natDegree ≤ N) :
    letI : Fintype (MonicDegK K N) := fintypeMonicDegK K N
    ((Finset.univ : Finset (MonicDegK K N)).filter (fun a => D ∣ Q * a.1 + C)).card =
      qK K ^ (N - D.natDegree) := by
  let _ : Fintype (MonicDegK K N) := fintypeMonicDegK K N
  rw [card_monicDegK_ap_pred_eq Q C (D ∣ ·), card_degreeLTK_ap_dvd hDm hcop hDN]

omit [CharP K 2] in
/-- At most `1` element of `MonicDegK K N` satisfies `D ∣ Q * a + C` when `N ≤ D.natDegree` and `IsCoprime Q D`. -/
theorem card_monicDegK_ap_dvd_le_one {N : ℕ} {Q D C : K[X]}
    (hDm : D.Monic) (hcop : IsCoprime Q D) (hND : N ≤ D.natDegree) :
    letI : Fintype (MonicDegK K N) := fintypeMonicDegK K N
    ((Finset.univ : Finset (MonicDegK K N)).filter (fun a => D ∣ Q * a.1 + C)).card ≤ 1 := by
  let _ : Fintype (MonicDegK K N) := fintypeMonicDegK K N
  rw [card_monicDegK_ap_pred_eq Q C (D ∣ ·)]; exact card_degreeLTK_ap_dvd_le_one hDm hcop hND

/-! ## Section 3: 1D Selberg Sieve in Arithmetic Progressions mod `Q` -/

noncomputable def sieve1PrimesK (K : Type*) [Field K] [Fintype K] (z : ℕ) (Q : K[X]) : Finset K[X] :=
  (smoothPrimesK K z).filter (fun P => ¬ (P ∣ Q))

noncomputable def sieve1SupportsK (K : Type*) [Field K] [Fintype K] (z : ℕ) (Q : K[X]) : Finset (Finset K[X]) :=
  (sieve1PrimesK K z Q).powerset.filter (fun S => (∑ P ∈ S, P.natDegree) ≤ z)

noncomputable def selberg1GK (S : Finset K[X]) : ℝ :=
  ∏ P ∈ S, (1 / (qK K : ℝ) ^ P.natDegree)

noncomputable def selberg1HK (S : Finset K[X]) : ℝ :=
  ∏ P ∈ S, ((qK K : ℝ) ^ P.natDegree - 1)

theorem selberg1GK_pos (S : Finset K[X]) : 0 < selberg1GK (K := K) S := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  exact Finset.prod_pos (fun _ _ => by positivity)

theorem selberg1HK_pos {z : ℕ} {Q : K[X]} {S : Finset K[X]}
    (hS : S ⊆ sieve1PrimesK K z Q) : 0 < selberg1HK (K := K) S := by
  unfold selberg1HK
  have h2q : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  refine Finset.prod_pos (fun P hP => ?_)
  have hd : 1 ≤ P.natDegree := Irreducible.natDegree_pos (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp (hS hP)).1).2.1
  have h2 : (2 : ℝ) ≤ (qK K : ℝ) ^ P.natDegree :=
    h2q.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith) hd)
  linarith

theorem selberg1GK_union_eq (S₁ S₂ : Finset K[X]) :
    selberg1GK (K := K) (S₁ ∪ S₂) =
      selberg1GK (K := K) S₁ * selberg1GK (K := K) S₂ *
        ∑ E ∈ (S₁ ∩ S₂).powerset, selberg1HK (K := K) E := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have h1 : selberg1GK (K := K) (S₁ ∪ S₂) * selberg1GK (K := K) (S₁ ∩ S₂) =
      selberg1GK (K := K) S₁ * selberg1GK (K := K) S₂ := Finset.prod_union_inter
  have hinv : (selberg1GK (K := K) (S₁ ∩ S₂))⁻¹ =
      ∑ E ∈ (S₁ ∩ S₂).powerset, selberg1HK (K := K) E := by
    unfold selberg1GK selberg1HK
    rw [← Finset.prod_one_add (S₁ ∩ S₂), ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun P _ => ?_)
    have hqp : (0 : ℝ) < (qK K : ℝ) ^ P.natDegree := by positivity
    field_simp [hqp.ne']; ring
  rw [← hinv, ← h1, mul_inv_cancel_right₀ (selberg1GK_pos (K := K) _).ne']

private theorem selberg1_mobius_inv_K (z : ℕ) (Q : K[X]) (y : Finset K[X] → ℝ) :
    let U := sieve1SupportsK K z Q
    let lam : Finset K[X] → ℝ := fun S =>
      (selberg1GK (K := K) S)⁻¹ * ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E
    ∀ E₀ ∈ U, (∑ S ∈ U.filter (fun S => E₀ ⊆ S), lam S * selberg1GK (K := K) S) = y E₀ := by
  intro U lam E₀ hE₀
  have hcancel : ∀ S, lam S * selberg1GK (K := K) S =
      ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E := fun S => by
    dsimp only [lam]
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (selberg1GK_pos (K := K) S).ne', one_mul]
  simp_rw [hcancel]
  have hswap : (∑ S ∈ U.filter (fun S => E₀ ⊆ S), ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E) =
      ∑ E ∈ U.filter (fun E => E₀ ⊆ E), y E * ∑ S ∈ U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) := by
    calc _ = ∑ S ∈ U, ∑ E ∈ U, if E₀ ⊆ S ∧ S ⊆ E then (-1 : ℝ) ^ (E.card - S.card) * y E else 0 := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun S _ => ?_)
          by_cases h : E₀ ⊆ S
          · rw [ite_eq_left h, Finset.sum_filter]; exact Finset.sum_congr rfl (fun E _ => by simp [h])
          · rw [ite_eq_right h]; symm; exact Finset.sum_eq_zero (fun E _ => by simp [h])
      _ = ∑ E ∈ U, ∑ S ∈ U, if E₀ ⊆ S ∧ S ⊆ E then (-1 : ℝ) ^ (E.card - S.card) * y E else 0 := Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun E _ => ?_)
          by_cases hE : E₀ ⊆ E
          · rw [ite_eq_left hE, Finset.mul_sum, Finset.sum_filter]; exact Finset.sum_congr rfl (fun S _ => by split_ifs <;> ring)
          · rw [ite_eq_right hE]; exact Finset.sum_eq_zero (fun S _ => by rw [ite_eq_right (fun ⟨h1, h2⟩ => hE (h1.trans h2))])
  rw [hswap]
  have hinner : ∀ E ∈ U.filter (fun E => E₀ ⊆ E),
      (∑ S ∈ U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E), (-1 : ℝ) ^ (E.card - S.card)) = if E = E₀ then 1 else 0 := by
    intro E hE; have hEU := (Finset.mem_filter.mp hE).1; have hE₀E := (Finset.mem_filter.mp hE).2
    have hdown : U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E) = (E \ E₀).powerset.image (fun T => E₀ ∪ T) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
      refine ⟨fun ⟨_, h1, h2⟩ => ⟨S \ E₀, Finset.sdiff_subset_sdiff h2 Subset.rfl, Finset.union_sdiff_of_subset h1⟩, ?_⟩
      rintro ⟨T, hT, rfl⟩; have hsubE : E₀ ∪ T ⊆ E := Finset.union_subset hE₀E (hT.trans Finset.sdiff_subset)
      have hmE := Finset.mem_filter.mp hEU
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsubE.trans (Finset.mem_powerset.mp hmE.1)),
        (Finset.sum_le_sum_of_subset_of_nonneg hsubE (fun _ _ _ => Nat.zero_le _)).trans hmE.2⟩, Finset.subset_union_left, hsubE⟩
    rw [hdown, Finset.sum_image]
    · have hrew2 : (∑ T ∈ (E \ E₀).powerset, (-1 : ℝ) ^ (E.card - (E₀ ∪ T).card)) = ∏ _x ∈ E \ E₀, ((1 : ℝ) + (-1 : ℝ)) := by
        have h1 : (∑ T ∈ (E \ E₀).powerset, (-1 : ℝ) ^ (E.card - (E₀ ∪ T).card)) = ∑ T ∈ (E \ E₀).powerset, (-1 : ℝ) ^ T.card := by
          refine Finset.sum_bij (fun T _ => (E \ E₀) \ T) (fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
            (fun T₁ hT₁ T₂ hT₂ heq => by rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT₁), ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT₂), heq])
            (fun T hT => ⟨(E \ E₀) \ T, Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩)
            (fun T hT => by
              have hd : Disjoint E₀ T := Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT h2)).2 h1)
              congr 1; rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hT),
                Finset.card_sdiff, Finset.inter_eq_left.mpr hE₀E]; have := Finset.card_le_card hE₀E; omega)
        rw [h1, Finset.prod_one_add (E \ E₀)]; exact Finset.sum_congr rfl (fun _ _ => by simp)
      rw [hrew2]; by_cases heq : E = E₀
      · subst heq; simp
      · rw [ite_eq_right heq]; obtain ⟨x, hx⟩ := Finset.sdiff_nonempty.mpr (fun h => heq (Finset.Subset.antisymm h hE₀E))
        exact Finset.prod_eq_zero hx (by norm_num)
    · intro T₁ hT₁ T₂ hT₂ heq
      have hd1 : Disjoint E₀ T₁ := Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₁ h2)).2 h1)
      have hd2 : Disjoint E₀ T₂ := Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₂ h2)).2 h1)
      dsimp only at heq; rw [← Finset.union_sdiff_cancel_left hd1, ← Finset.union_sdiff_cancel_left hd2, heq]
  rw [Finset.sum_congr rfl (fun E hE => by rw [hinner E hE]), Finset.sum_eq_single E₀]
  · simp
  · intro _ _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hE₀, Subset.rfl⟩) hnot

/-- Exact 1D Selberg sieve quadratic form optimization on `sieve1SupportsK K z Q`. -/
theorem selberg1_optimal_form_K (z : ℕ) (Q : K[X]) :
    let U := sieve1SupportsK K z Q
    let J₁ := ∑ E ∈ U, (selberg1HK (K := K) E)⁻¹
    0 < J₁ ∧ ∃ lam : Finset K[X] → ℝ, lam ∅ = 1 ∧
      (∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * selberg1GK (K := K) (S₁ ∪ S₂)) = J₁⁻¹ := by
  intro U J₁
  have hEmpty : (∅ : Finset K[X]) ∈ U := by simp [U, sieve1SupportsK]
  have hHpos : ∀ E ∈ U, 0 < selberg1HK (K := K) E := fun _ hE => selberg1HK_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1)
  have hJpos : 0 < J₁ := by
    have h1 := Finset.single_le_sum (fun E hE => inv_nonneg.mpr (hHpos E hE).le) hEmpty
    have h0 : (selberg1HK (K := K) ∅)⁻¹ = 1 := by simp [selberg1HK]
    linarith
  let y : Finset K[X] → ℝ := fun E => (-1 : ℝ) ^ E.card / (selberg1HK (K := K) E * J₁)
  let lam : Finset K[X] → ℝ := fun S =>
    (selberg1GK (K := K) S)⁻¹ * ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E
  refine ⟨hJpos, lam, ?_, ?_⟩
  · dsimp only [lam]
    rw [show selberg1GK (K := K) ∅ = 1 from rfl, inv_one, one_mul, show U.filter (fun E => ∅ ⊆ E) = U by ext E; simp]
    have hterm : ∀ E ∈ U, (-1 : ℝ) ^ (E.card - (∅ : Finset K[X]).card) * y E = (selberg1HK (K := K) E)⁻¹ / J₁ := fun E hE => by
      dsimp only [y]; simp only [Finset.card_empty, Nat.sub_zero]
      have hsq : (-1 : ℝ) ^ E.card * (-1 : ℝ) ^ E.card = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hHne := (hHpos E hE).ne'
      rw [mul_div_assoc', hsq]; field_simp [hHne, hJpos.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_self hJpos.ne']
  · have hdiag : (∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * selberg1GK (K := K) (S₁ ∪ S₂)) =
        ∑ E ∈ U, selberg1HK (K := K) E * (∑ S ∈ U.filter (fun S => E ⊆ S), lam S * selberg1GK (K := K) S) ^ 2 := by
      simp_rw [selberg1GK_union_eq]
      have hpt : ∀ S₁ ∈ U, ∀ S₂ ∈ U,
          lam S₁ * lam S₂ * (selberg1GK (K := K) S₁ * selberg1GK (K := K) S₂ * ∑ E ∈ (S₁ ∩ S₂).powerset, selberg1HK (K := K) E) =
          ∑ E ∈ U, if E ⊆ S₁ ∧ E ⊆ S₂ then selberg1HK (K := K) E * (lam S₁ * selberg1GK (K := K) S₁) * (lam S₂ * selberg1GK (K := K) S₂) else 0 := by
        intro S₁ hS₁ S₂ _; rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_filter]
        have hfeq : U.filter (fun E => E ⊆ S₁ ∧ E ⊆ S₂) = (S₁ ∩ S₂).powerset := by
          ext E; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
          refine ⟨fun ⟨_, h⟩ => h, fun h => ⟨?_, h⟩⟩
          have hm1 := Finset.mem_filter.mp hS₁
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (h.1.trans (Finset.mem_powerset.mp hm1.1)),
            (Finset.sum_le_sum_of_subset_of_nonneg h.1 (fun _ _ _ => Nat.zero_le _)).trans hm1.2⟩
        rw [hfeq]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      calc _ = ∑ S₁ ∈ U, ∑ S₂ ∈ U, ∑ E ∈ U, if E ⊆ S₁ ∧ E ⊆ S₂ then selberg1HK (K := K) E *
                (lam S₁ * selberg1GK (K := K) S₁) * (lam S₂ * selberg1GK (K := K) S₂) else 0 :=
            Finset.sum_congr rfl (fun S₁ hS₁ => Finset.sum_congr rfl (fun S₂ hS₂ => hpt S₁ hS₁ S₂ hS₂))
        _ = ∑ E ∈ U, ∑ S₁ ∈ U, ∑ S₂ ∈ U, if E ⊆ S₁ ∧ E ⊆ S₂ then selberg1HK (K := K) E *
                (lam S₁ * selberg1GK (K := K) S₁) * (lam S₂ * selberg1GK (K := K) S₂) else 0 := by
            rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
        _ = _ := Finset.sum_congr rfl (fun E _ => by
            rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl (fun S₁ _ => ?_)
            by_cases h1 : E ⊆ S₁
            · rw [ite_eq_left h1, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl (fun S₂ _ => ?_)
              by_cases h2 : E ⊆ S₂
              · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2]; ring
              · simp [h2]
            · simp [h1])
    have hterm2 : ∀ E ∈ U, selberg1HK (K := K) E * (y E) ^ 2 = (selberg1HK (K := K) E)⁻¹ / J₁ ^ 2 := fun E hE => by
      dsimp only [y]
      have hsq : ((-1 : ℝ) ^ E.card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [div_pow, hsq, mul_pow]; field_simp [(hHpos E hE).ne', hJpos.ne']
    rw [hdiag, Finset.sum_congr rfl (fun E hE => by rw [selberg1_mobius_inv_K (K := K) z Q y E hE]),
      Finset.sum_congr rfl hterm2, ← Finset.sum_div, sq, div_mul_eq_div_div, div_self hJpos.ne', one_div]

private theorem geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, r ^ j) ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq hr1.ne]
  have hrew : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
    have : r - 1 ≠ 0 := by linarith
    have : 1 - r ≠ 0 := by linarith
    field_simp; ring
  rw [hrew, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) (by linarith)

private theorem selberg1_Uall_lower_K (z : ℕ) :
    ((z + 1 : ℕ) : ℝ) / 2 ≤
      ∑ S ∈ sieve1SupportsK K z 1, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ)) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have h2q : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  set Uall := sieve1SupportsK K z 1
  set AllF : Finset K[X] := (Finset.range (z + 1)).biUnion (fun d =>
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    (Finset.univ : Finset (MonicDegK K d)).image Subtype.val)
  have hdisj : (Finset.range (z + 1) : Set ℕ).PairwiseDisjoint (fun d =>
      letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
      (Finset.univ : Finset (MonicDegK K d)).image Subtype.val) := by
    intro d₁ _ d₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro F h1 h2
    obtain ⟨F₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨F₂, _, h2'⟩ := Finset.mem_image.mp h2
    exact hne (F₁.2.2.symm.trans ((congrArg Polynomial.natDegree h2').symm.trans F₂.2.2))
  have hcover : AllF ⊆ (Uall ×ˢ AllF).image (fun p => (∏ P ∈ p.1, P) * p.2 ^ 2) := by
    intro F hF
    obtain ⟨d, hd, hFm'⟩ := Finset.mem_biUnion.mp hF; obtain ⟨Fm, _, rfl⟩ := Finset.mem_image.mp hFm'
    have hFd : Fm.1.natDegree ≤ z := by rw [Fm.2.2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    set S := (irredSuppK Fm.1).filter (fun P => Odd (multK Fm.1 P))
    set G := ∏ P ∈ irredSuppK Fm.1, P ^ (multK Fm.1 P / 2)
    have hFm_fac : Fm.1 = (∏ P ∈ S, P) * G ^ 2 := by
      rw [monic_eq_prod_irredSuppK Fm.2.1, ← Finset.prod_filter_mul_prod_filter_not (irredSuppK Fm.1) (fun P => Odd (multK Fm.1 P))]
      have hG2 : G ^ 2 = (∏ P ∈ S, P ^ (2 * (multK Fm.1 P / 2))) *
          (∏ P ∈ (irredSuppK Fm.1).filter (fun P => ¬ Odd (multK Fm.1 P)), P ^ (2 * (multK Fm.1 P / 2))) := by
        dsimp only [G]; rw [← Finset.prod_pow, ← Finset.prod_filter_mul_prod_filter_not (irredSuppK Fm.1) (fun P => Odd (multK Fm.1 P))]
        congr 1 <;> exact Finset.prod_congr rfl (fun _ _ => by rw [← pow_mul, mul_comm])
      rw [hG2, ← mul_assoc, ← Finset.prod_mul_distrib]; congr 1
      · exact Finset.prod_congr rfl (fun P hP => by
          rw [← pow_succ']; congr 1; rcases (Finset.mem_filter.mp hP).2 with ⟨k, hk⟩; omega)
      · exact Finset.prod_congr rfl (fun P hP => by
          congr 1; rcases Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hP).2 with ⟨k, hk⟩; omega)
    have hGm : G.Monic := Polynomial.monic_prod_of_monic _ _ (fun P hP => (monic_of_mem_irredSuppK hP).pow _)
    have hGd : G.natDegree ≤ z := by
      have hGdvd : G ^ 2 ∣ Fm.1 := ⟨∏ P ∈ S, P, by rw [hFm_fac]; ring⟩
      have hle := Polynomial.natDegree_le_of_dvd hGdvd Fm.2.1.ne_zero
      rw [hGm.natDegree_pow] at hle; omega
    have hSU : S ∈ Uall := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun P hP => ?_), ?_⟩
      · have hm1 := (Finset.mem_filter.mp hP).1; have hPr := prime_of_mem_irredSuppK hm1
        have hPF := (dvd_iff_multK_pos (monic_of_mem_irredSuppK hm1) hPr Fm.2.1.ne_zero).mpr (multK_pos_of_mem_irredSuppK hm1)
        exact Finset.mem_filter.mpr ⟨mem_smoothPrimesK_iff.mpr ⟨monic_of_mem_irredSuppK hm1,
          hPr.irreducible, (Polynomial.natDegree_le_of_dvd hPF Fm.2.1.ne_zero).trans hFd⟩,
          fun hd1 => hPr.not_isUnit (isUnit_of_dvd_one hd1)⟩
      · rw [← Polynomial.natDegree_prod_of_monic S _ (fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)]
        exact (Polynomial.natDegree_le_of_dvd ⟨G ^ 2, hFm_fac⟩ Fm.2.1.ne_zero).trans hFd
    let _ : Fintype (MonicDegK K G.natDegree) := fintypeMonicDegK K _
    exact Finset.mem_image.mpr ⟨(S, G), Finset.mem_product.mpr ⟨hSU, Finset.mem_biUnion.mpr ⟨G.natDegree,
      Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨⟨G, hGm, rfl⟩, Finset.mem_univ _, rfl⟩⟩⟩, hFm_fac.symm⟩
  have hlhs_eq : ((z + 1 : ℕ) : ℝ) = ∑ F ∈ AllF, (qK K : ℝ) ^ (-(F.natDegree : ℝ)) := by
    rw [Finset.sum_biUnion hdisj]
    have hterm : ∀ d ∈ Finset.range (z + 1),
        (∑ F ∈ (letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
          (Finset.univ : Finset (MonicDegK K d)).image Subtype.val), (qK K : ℝ) ^ (-(F.natDegree : ℝ))) = 1 := fun d _ => by
      let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h), Finset.sum_congr rfl (fun F _ => by rw [F.2.2]),
        Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, Real.rpow_neg hqpos.le,
        Real.rpow_natCast, Nat.cast_pow, mul_inv_cancel₀ (by positivity)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hGsum : (∑ G ∈ AllF, (qK K : ℝ) ^ (-(2 * G.natDegree : ℝ))) ≤ 2 := by
    rw [Finset.sum_biUnion hdisj]
    have hterm : ∀ g ∈ Finset.range (z + 1),
        (∑ G ∈ (letI : Fintype (MonicDegK K g) := fintypeMonicDegK K g
          (Finset.univ : Finset (MonicDegK K g)).image Subtype.val),
          (qK K : ℝ) ^ (-(2 * G.natDegree : ℝ))) = ((qK K : ℝ)⁻¹) ^ g := fun g _ => by
      let _ : Fintype (MonicDegK K g) := fintypeMonicDegK K g
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h), Finset.sum_congr rfl (fun G _ => by rw [G.2.2]),
        Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, Real.rpow_neg hqpos.le,
        show (2 * g : ℝ) = ((2 * g : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast, inv_pow,
        show (qK K : ℝ) ^ (2 * g) = (qK K : ℝ) ^ g * (qK K : ℝ) ^ g by rw [← pow_add, two_mul]]
      push_cast; field_simp [hqpos.ne']
    rw [Finset.sum_congr rfl hterm]
    have hinv_le : (qK K : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hqpos (by norm_num)]; linarith
    exact (geom_sum_le_inv_one_sub (by positivity) (by linarith) (z + 1)).trans
      (by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
  have hbound : ((z + 1 : ℕ) : ℝ) ≤ 2 * ∑ S ∈ Uall, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ)) := by
    rw [hlhs_eq]
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun F : K[X] => (qK K : ℝ) ^ (-(F.natDegree : ℝ)))
      hcover (fun _ _ _ => Real.rpow_nonneg hqpos.le _)).trans
      (Finset.sum_image_le_of_nonneg (g := fun p : Finset K[X] × K[X] => (∏ P ∈ p.1, P) * p.2 ^ 2)
        (f := fun F : K[X] => (qK K : ℝ) ^ (-(F.natDegree : ℝ))) (s := Uall ×ˢ AllF)
        (fun _ _ => Real.rpow_nonneg hqpos.le _))
    have hsplit : (∑ p ∈ Uall ×ˢ AllF, (qK K : ℝ) ^ (-(((∏ P ∈ p.1, P) * p.2 ^ 2).natDegree : ℝ))) =
        (∑ S ∈ Uall, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ))) *
        (∑ G ∈ AllF, (qK K : ℝ) ^ (-(2 * G.natDegree : ℝ))) := by
      rw [Finset.sum_product, Finset.sum_mul]; refine Finset.sum_congr rfl (fun S hS => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun G hG => ?_)
      have hSm : ∀ P ∈ S, P.Monic := fun P hP => (mem_smoothPrimesK_iff.mp
        (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hP)).1).1
      obtain ⟨g, _, hGm'⟩ := Finset.mem_biUnion.mp hG; obtain ⟨Gm, _, rfl⟩ := Finset.mem_image.mp hGm'
      rw [Polynomial.natDegree_mul (Polynomial.monic_prod_of_monic S _ hSm).ne_zero (Gm.2.1.pow 2).ne_zero,
        Polynomial.natDegree_prod_of_monic S _ hSm, Gm.2.1.natDegree_pow, ← Real.rpow_add hqpos]
      congr 1; push_cast; ring
    have hnnU : 0 ≤ ∑ S ∈ Uall, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ)) :=
      Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg hqpos.le _)
    linarith [(h1.trans_eq hsplit).trans (mul_le_mul_of_nonneg_left hGsum hnnU)]
  linarith

/-- Elementary Mertens-type lower bound on the 1D Selberg denominator `J₁(z, Q)`. -/
theorem selberg1_J_lower_bound_K (z : ℕ) {Q : K[X]} (hQ : Q ≠ 0) :
    ((z + 1 : ℕ) : ℝ) /
      (2 * ∏ P ∈ irredSuppK Q, (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ)))) ≤
      ∑ E ∈ sieve1SupportsK K z Q, (selberg1HK (K := K) E)⁻¹ := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  set W := ∑ S ∈ sieve1SupportsK K z Q, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ))
  set Pbad := irredSuppK Q
  set Fbad := ∏ P ∈ Pbad, (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ)))
  have hFbad_pos : 0 < Fbad := Finset.prod_pos (fun _ _ => by positivity)
  have hUall_le : (∑ S ∈ sieve1SupportsK K z 1, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ))) ≤ W * Fbad := by
    have hFexp : Fbad = ∑ T ∈ Pbad.powerset, (qK K : ℝ) ^ (-((∑ P ∈ T, P.natDegree : ℕ) : ℝ)) := by
      unfold Fbad; rw [Finset.prod_one_add]; refine Finset.sum_congr rfl (fun T _ => ?_)
      simp_rw [zpow_neg, zpow_natCast]; rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, Real.rpow_neg hqpos.le, Real.rpow_natCast]
    rw [hFexp, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    let φ : Finset K[X] → Finset K[X] × Finset K[X] := fun S => (S.filter (fun P => ¬ (P ∣ Q)), S.filter (fun P => P ∣ Q))
    let g : Finset K[X] × Finset K[X] → ℝ := fun p =>
      (qK K : ℝ) ^ (-((∑ P ∈ p.1, P.natDegree : ℕ) : ℝ)) * (qK K : ℝ) ^ (-((∑ P ∈ p.2, P.natDegree : ℕ) : ℝ))
    have hmaps : ∀ S ∈ sieve1SupportsK K z 1, φ S ∈ sieve1SupportsK K z Q ×ˢ Pbad.powerset := fun S hS => by
      have hm := Finset.mem_filter.mp hS; have hS1 := Finset.mem_powerset.mp hm.1
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun P hP => by
          have hf := Finset.mem_filter.mp hP; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hS1 hf.1)).1, hf.2⟩),
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans hm.2⟩,
        Finset.mem_powerset.mpr (fun P hP => by
          have hf := Finset.mem_filter.mp hP; have hs := mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp (hS1 hf.1)).1
          exact (mem_irredSuppK_iff hQ).mpr ⟨hs.1, hs.2.1, hf.2⟩)⟩
    have hinj : ∀ S₁ ∈ sieve1SupportsK K z 1, ∀ S₂ ∈ sieve1SupportsK K z 1, φ S₁ = φ S₂ → S₁ = S₂ := fun S₁ _ S₂ _ heq => by
      obtain ⟨hfst, hsnd⟩ := Prod.mk.inj heq; ext P; constructor <;> intro hP <;> by_cases hd : P ∣ Q
      · exact (Finset.mem_filter.mp (hsnd ▸ Finset.mem_filter.mpr ⟨hP, hd⟩)).1
      · exact (Finset.mem_filter.mp (hfst ▸ Finset.mem_filter.mpr ⟨hP, hd⟩)).1
      · exact (Finset.mem_filter.mp (hsnd.symm ▸ Finset.mem_filter.mpr ⟨hP, hd⟩)).1
      · exact (Finset.mem_filter.mp (hfst.symm ▸ Finset.mem_filter.mpr ⟨hP, hd⟩)).1
    calc _ = ∑ S ∈ sieve1SupportsK K z 1, g (φ S) := Finset.sum_congr rfl (fun S _ => by
          dsimp only [g, φ]; rw [← Real.rpow_add hqpos]; congr 1
          have haddR : ((∑ P ∈ S.filter (fun P => P ∣ Q), P.natDegree : ℕ) : ℝ) +
              ((∑ P ∈ S.filter (fun P => ¬ P ∣ Q), P.natDegree : ℕ) : ℝ) = ((∑ P ∈ S, P.natDegree : ℕ) : ℝ) := by
            exact_mod_cast Finset.sum_filter_add_sum_filter_not S (fun P => P ∣ Q) Polynomial.natDegree
          linarith)
      _ ≤ ∑ p ∈ sieve1SupportsK K z Q ×ˢ Pbad.powerset, g p := by
          rw [← Finset.sum_image (fun a₁ ha₁ a₂ ha₂ h => hinj a₁ ha₁ a₂ ha₂ h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            (fun _ _ _ => mul_nonneg (Real.rpow_nonneg hqpos.le _) (Real.rpow_nonneg hqpos.le _))
  have hW_ge : ((z + 1 : ℕ) : ℝ) / (2 * Fbad) ≤ W := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Fbad)]
    linarith [(selberg1_Uall_lower_K (K := K) z).trans hUall_le]
  have hW_le_J : W ≤ ∑ E ∈ sieve1SupportsK K z Q, (selberg1HK (K := K) E)⁻¹ := by
    refine Finset.sum_le_sum (fun E hE => ?_)
    have hEsub : E ⊆ sieve1PrimesK K z Q := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
    have hqge2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
    have hrew : (qK K : ℝ) ^ (-((∑ P ∈ E, P.natDegree : ℕ) : ℝ)) = ∏ P ∈ E, ((qK K : ℝ) ^ P.natDegree)⁻¹ := by
      rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, Real.rpow_neg hqpos.le, Real.rpow_natCast]
    rw [hrew]; unfold selberg1HK; rw [← Finset.prod_inv_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P hP => ?_)
    have hd : 1 ≤ P.natDegree := Irreducible.natDegree_pos (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp (hEsub hP)).1).2.1
    have h2 : (2 : ℝ) ≤ (qK K : ℝ) ^ P.natDegree :=
      hqge2.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith) hd)
    exact inv_anti₀ (by linarith) (by linarith)
  exact hW_ge.trans hW_le_J

/-- **1D Selberg Sieve (Brun–Titchmarsh in APs mod `Q`)**: for any monic irreducible `Q`,
arbitrary shift `C`, and `2 * z ≤ N`, at most `32 * q^N / (z + 1)` polynomials `t ∈ degreeLT K N`
make `Q * t + C` irreducible of degree `> z`. -/
theorem selberg1_ap_irred_card_le {N z : ℕ} (hzN : 2 * z ≤ N)
    {Q : K[X]} (hQm : Q.Monic) (hQirr : Irreducible Q) (C : K[X]) :
    letI : Fintype (Polynomial.degreeLT K N) := fintypeDegreeLTK K N
    (((Finset.univ : Finset (Polynomial.degreeLT K N)).filter
        (fun t => Irreducible (Q * t.1 + C) ∧ z < (Q * t.1 + C).natDegree)).card : ℝ) ≤
      32 * (qK K : ℝ) ^ N / ((z + 1 : ℕ) : ℝ) := by
  let _ : Fintype (Polynomial.degreeLT K N) := fintypeDegreeLTK K N
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  set U := sieve1SupportsK K z Q
  set J₁ := ∑ E ∈ U, (selberg1HK (K := K) E)⁻¹
  obtain ⟨hJpos, lam, hlam0, hquad⟩ := selberg1_optimal_form_K (K := K) z Q
  set Tgood := (Finset.univ : Finset (Polynomial.degreeLT K N)).filter
    (fun t => Irreducible (Q * t.1 + C) ∧ z < (Q * t.1 + C).natDegree)
  have hpt_ge : ∀ t ∈ Tgood, (1 : ℝ) ≤
      (∑ S ∈ U, if (∏ P ∈ S, P) ∣ Q * t.1 + C then lam S else 0) ^ 2 := fun t ht => by
    obtain ⟨hIrr, hdeg⟩ := (Finset.mem_filter.mp ht).2
    have honly : ∀ S ∈ U, ((∏ P ∈ S, P) ∣ Q * t.1 + C) → S = ∅ := by
      intro S hS hdvd; by_contra hne
      obtain ⟨P, hPS⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hPs := mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hPS)).1
      have hPpr := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPs.2.1
      rcases hIrr.dvd_iff.mp (dvd_trans (Finset.dvd_prod_of_mem id hPS) hdvd) with hu | ⟨u, hu⟩
      · exact hPpr.not_isUnit hu
      · have hdu := congrArg Polynomial.natDegree hu
        rw [Polynomial.natDegree_mul hIrr.ne_zero u.ne_zero, Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero] at hdu
        dsimp only [id] at hdu; omega
    have hsum1 : (∑ S ∈ U, if (∏ P ∈ S, P) ∣ Q * t.1 + C then lam S else 0) = 1 := by
      rw [Finset.sum_eq_single ∅]
      · simp [hlam0]
      · intro S hS hne; rw [ite_eq_right (fun hd => hne (honly S hS hd))]
      · intro hnot; exact absurd (by simp [U, sieve1SupportsK]) hnot
    rw [hsum1]; norm_num
  have hU_mem : ∀ S ∈ U, ∀ P ∈ S, P.Monic ∧ Prime P ∧ ¬ (P ∣ Q) := fun S hS P hP => by
    have hf := Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hP)
    have hs := mem_smoothPrimesK_iff.mp hf.1
    exact ⟨hs.1, UniqueFactorizationMonoid.irreducible_iff_prime.mp hs.2.1, hf.2⟩
  have hcard_le : (Tgood.card : ℝ) ≤ (qK K : ℝ) ^ N * J₁⁻¹ := by
    calc (Tgood.card : ℝ) = ∑ _t ∈ Tgood, (1 : ℝ) := by simp
      _ ≤ ∑ t : Polynomial.degreeLT K N, (∑ S ∈ U, if (∏ P ∈ S, P) ∣ Q * t.1 + C then lam S else 0) ^ 2 :=
          (Finset.sum_le_sum hpt_ge).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))
      _ = ∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ *
            (((Finset.univ : Finset (Polynomial.degreeLT K N)).filter
              (fun t => (∏ P ∈ S₁ ∪ S₂, P) ∣ Q * t.1 + C)).card : ℝ) := by
          have hsq : ∀ t : Polynomial.degreeLT K N,
              (∑ S ∈ U, if (∏ P ∈ S, P) ∣ Q * t.1 + C then lam S else 0) ^ 2 =
              ∑ S₁ ∈ U, ∑ S₂ ∈ U, if (∏ P ∈ S₁ ∪ S₂, P) ∣ Q * t.1 + C then lam S₁ * lam S₂ else 0 := fun t => by
            rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_); rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun S₂ hS₂ => ?_)
            have hiff : ((∏ P ∈ S₁, P) ∣ Q * t.1 + C ∧ (∏ P ∈ S₂, P) ∣ Q * t.1 + C) ↔
                (∏ P ∈ S₁ ∪ S₂, P) ∣ Q * t.1 + C := by
              rw [prod_monic_primes_dvd_iff_K (fun P h => (hU_mem S₁ hS₁ P h).1) (fun P h => (hU_mem S₁ hS₁ P h).2.1),
                prod_monic_primes_dvd_iff_K (fun P h => (hU_mem S₂ hS₂ P h).1) (fun P h => (hU_mem S₂ hS₂ P h).2.1),
                prod_monic_primes_dvd_iff_K (fun P h => (Finset.mem_union.mp h).elim (fun h1 => (hU_mem S₁ hS₁ P h1).1) (fun h2 => (hU_mem S₂ hS₂ P h2).1))
                  (fun P h => (Finset.mem_union.mp h).elim (fun h1 => (hU_mem S₁ hS₁ P h1).2.1) (fun h2 => (hU_mem S₂ hS₂ P h2).2.1))]
              exact ⟨fun ⟨h1, h2⟩ P hP => (Finset.mem_union.mp hP).elim (h1 P) (h2 P),
                fun h => ⟨fun P hP => h P (Finset.mem_union_left _ hP), fun P hP => h P (Finset.mem_union_right _ hP)⟩⟩
            by_cases h1 : (∏ P ∈ S₁, P) ∣ Q * t.1 + C
            · by_cases h2 : (∏ P ∈ S₂, P) ∣ Q * t.1 + C
              · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
              · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_eq_right (fun hu => h2 (hiff.mpr hu).2)]
            · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun hu => h1 (hiff.mpr hu).1)]
          simp_rw [hsq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun S₁ _ => ?_)
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun S₂ _ => by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm])
      _ = (qK K : ℝ) ^ N * ∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * selberg1GK (K := K) (S₁ ∪ S₂) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S₂ hS₂ => ?_)
          have hunion : ∀ P ∈ S₁ ∪ S₂, P.Monic ∧ Prime P ∧ ¬ (P ∣ Q) := fun P hP =>
            (Finset.mem_union.mp hP).elim (hU_mem S₁ hS₁ P) (hU_mem S₂ hS₂ P)
          have hDmon : (∏ P ∈ S₁ ∪ S₂, P).Monic := Polynomial.monic_prod_of_monic _ _ (fun P h => (hunion P h).1)
          have hDdeg : (∏ P ∈ S₁ ∪ S₂, P).natDegree = ∑ P ∈ S₁ ∪ S₂, P.natDegree :=
            Polynomial.natDegree_prod_of_monic _ _ (fun P h => (hunion P h).1)
          have hDle : (∏ P ∈ S₁ ∪ S₂, P).natDegree ≤ N := by
            rw [hDdeg]; have h1 := (Finset.mem_filter.mp hS₁).2; have h2 := (Finset.mem_filter.mp hS₂).2
            have hui := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := Polynomial.natDegree); omega
          have hcop : IsCoprime Q (∏ P ∈ S₁ ∪ S₂, P) := IsCoprime.prod_right (fun P hP =>
            ((hunion P hP).2.1.irreducible.coprime_iff_not_dvd.mpr (hunion P hP).2.2).symm)
          rw [card_degreeLTK_ap_dvd hDmon hcop hDle]; push_cast; unfold selberg1GK
          rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow_eq_pow_sum, ← hDdeg]
          have hqpow : (qK K : ℝ) ^ N = (qK K : ℝ) ^ (N - (∏ P ∈ S₁ ∪ S₂, P).natDegree) *
              (qK K : ℝ) ^ (∏ P ∈ S₁ ∪ S₂, P).natDegree := by rw [← pow_add, Nat.sub_add_cancel hDle]
          rw [hqpow]; field_simp [hqpos.ne']
      _ = (qK K : ℝ) ^ N * J₁⁻¹ := by rw [hquad]
  have hFbad_le2 : (∏ P ∈ irredSuppK Q, (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ)))) ≤ 2 := by
    have hsupp_eq : irredSuppK Q = {Q} := by
      simpa using irredSuppK_prod_monic_primes {Q} (fun P hP => by
        rw [Finset.mem_singleton.mp hP]; exact ⟨hQm, UniqueFactorizationMonoid.irreducible_iff_prime.mp hQirr⟩)
    rw [hsupp_eq, Finset.prod_singleton, zpow_neg, zpow_natCast]
    have : ((qK K : ℝ) ^ Q.natDegree)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    linarith
  have hJlo := selberg1_J_lower_bound_K (K := K) z hQm.ne_zero
  have hFpos : (0 : ℝ) < 2 * ∏ P ∈ irredSuppK Q, (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ))) :=
    mul_pos (by norm_num) (Finset.prod_pos (fun _ _ => by positivity))
  have hJlo2 : ((z + 1 : ℕ) : ℝ) / 32 ≤ J₁ :=
    (div_le_div_of_nonneg_left (by positivity) hFpos (by linarith)).trans hJlo
  have hJinv : J₁⁻¹ ≤ 32 / ((z + 1 : ℕ) : ℝ) := by
    rw [inv_le_iff_one_le_mul₀ hJpos, div_mul_eq_mul_div, one_le_div (by positivity : (0 : ℝ) < ((z + 1 : ℕ) : ℝ))]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 32)] at hJlo2; linarith
  calc (Tgood.card : ℝ) ≤ (qK K : ℝ) ^ N * J₁⁻¹ := hcard_le
    _ ≤ (qK K : ℝ) ^ N * (32 / ((z + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hJinv (by positivity)
    _ = 32 * (qK K : ℝ) ^ N / ((z + 1 : ℕ) : ℝ) := by ring

/-! ## Section 4: AP Mod-`Q` Bad-Band, Smooth, and Squarefull Density Bounds -/

/-- Prime union bound for divisors `P ∣ Q * a + C` with `aBand ≤ P.natDegree ≤ bBand ≤ m`
over `a ∈ degreeLT K m`. -/
theorem density_apModQ_prime_band_le {m aBand bBand : ℕ} (ha : 1 ≤ aBand) (hb : bBand ≤ m)
    {Q C : K[X]} (hQm : Q.Monic) (hQirr : Irreducible Q) (hnd : ¬ (Q ∣ C)) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun a => ∃ P ∈ irredSuppK (Q * a.1 + C), aBand ≤ P.natDegree ∧ P.natDegree ≤ bBand)).card : ℝ) /
      (qK K : ℝ) ^ m ≤
      ((bBand + 1 - aBand : ℕ) : ℝ) / (aBand : ℝ) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  set BadA := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => ∃ P ∈ irredSuppK (Q * a.1 + C), aBand ≤ P.natDegree ∧ P.natDegree ≤ bBand)
  set Primes := (Finset.Icc aBand bBand).biUnion (fun k => (monicIrredFinsetK K k).filter (fun P => P ≠ Q))
  have hcov : BadA ⊆ Primes.biUnion (fun P =>
      (Finset.univ : Finset (Polynomial.degreeLT K m)).filter (fun a => P ∣ Q * a.1 + C)) := by
    intro a ha
    obtain ⟨P, hPmem, hPa, hPb⟩ := (Finset.mem_filter.mp ha).2
    have hQaC0 : Q * a.1 + C ≠ 0 := by intro h0; rw [h0] at hPmem; simp [irredSuppK] at hPmem
    obtain ⟨hPm, hPirr, hPdvd⟩ := (mem_irredSuppK_iff hQaC0).mp hPmem
    have hPneQ : P ≠ Q := by
      intro hPQ; rw [hPQ] at hPdvd; exact hnd ((dvd_add_right (dvd_mul_right Q a.1)).mp hPdvd)
    exact Finset.mem_biUnion.mpr ⟨P, Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr ⟨hPa, hPb⟩,
      Finset.mem_filter.mpr ⟨mem_monicIrredFinsetK_iff.mpr ⟨hPm, hPirr, rfl⟩, hPneQ⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, hPdvd⟩⟩
  have hcard_P : ∀ P ∈ Primes,
      (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter (fun a => P ∣ Q * a.1 + C)).card : ℝ) /
        (qK K : ℝ) ^ m = (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := fun P hP => by
    obtain ⟨k, hk, hPf⟩ := Finset.mem_biUnion.mp hP; obtain ⟨hPmk, hPneQ⟩ := Finset.mem_filter.mp hPf
    obtain ⟨hPm, hPirr, _⟩ := mem_monicIrredFinsetK_iff.mp hPmk
    have hcop : IsCoprime Q P := hQirr.coprime_iff_not_dvd.mpr (fun hd => hPneQ (monic_prime_dvd_prime_eq hQm hPm
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hQirr) (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr) hd).symm)
    have hPle : P.natDegree ≤ m := by have := (Finset.mem_Icc.mp hk).2; omega
    rw [card_degreeLTK_ap_dvd hPm hcop hPle]; push_cast
    rw [zpow_neg, zpow_natCast, show (qK K : ℝ) ^ m = (qK K : ℝ) ^ (m - P.natDegree) * (qK K : ℝ) ^ P.natDegree by rw [← pow_add, Nat.sub_add_cancel hPle]]
    field_simp [hqpos.ne']
  calc (BadA.card : ℝ) / (qK K : ℝ) ^ m
      ≤ (∑ P ∈ Primes, (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter (fun a => P ∣ Q * a.1 + C)).card : ℝ)) / (qK K : ℝ) ^ m :=
          div_le_div_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le) (by positivity)
    _ = ∑ P ∈ Primes, (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by rw [Finset.sum_div]; exact Finset.sum_congr rfl hcard_P
    _ = ∑ k ∈ Finset.Icc aBand bBand, ∑ P ∈ (monicIrredFinsetK K k).filter (fun P => P ≠ Q), (qK K : ℝ) ^ (-(P.natDegree : ℤ)) :=
          Finset.sum_biUnion (fun _ _ _ _ hne => by
            rw [Function.onFun, Finset.disjoint_left]; intro P h1 h2
            exact hne ((mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp h1).1).2.2.symm.trans
              (mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp h2).1).2.2))
    _ ≤ ∑ k ∈ Finset.Icc aBand bBand, (1 : ℝ) / (aBand : ℝ) := Finset.sum_le_sum (fun k hk => by
          have hka := (Finset.mem_Icc.mp hk).1
          have hterm : (∑ P ∈ (monicIrredFinsetK K k).filter (fun P => P ≠ Q), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) ≤
              (Iq K k : ℝ) * (qK K : ℝ) ^ (-(k : ℤ)) := by
            rw [Finset.sum_congr rfl (fun P hP => by rw [(mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hP).1).2.2]),
              Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
          have hup : (k : ℝ) * (Iq K k : ℝ) ≤ (qK K : ℝ) ^ k := by exact_mod_cast Iq_upper_bound (K := K) (by omega : 1 ≤ k)
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hapos : (0 : ℝ) < (aBand : ℝ) := by exact_mod_cast (by omega : 0 < aBand)
          refine hterm.trans ?_; rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          calc (Iq K k : ℝ) ≤ (qK K : ℝ) ^ k / (k : ℝ) := (le_div_iff₀ hkpos).mpr (by linarith)
            _ ≤ (qK K : ℝ) ^ k / (aBand : ℝ) := div_le_div_of_nonneg_left (by positivity) hapos (by exact_mod_cast hka)
            _ = 1 / (aBand : ℝ) * (qK K : ℝ) ^ k := by ring)
    _ = ((bBand + 1 - aBand : ℕ) : ℝ) / (aBand : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring

/-- **1D Selberg Sieve High-Prime AP Density Bound**: for `m < P.natDegree` dividing `Q * a + C`
with `(Q * a + C).natDegree ≤ d_max` and `2 * (d_max - m) ≤ m`, the density over `degreeLT K m`
is at most `128 * (d_max - m) / m`. -/
theorem density_apModQ_high_prime_le {m d_max : ℕ} (hm : 2 ≤ m) (hd : 2 * (d_max - m) ≤ m)
    {Q C : K[X]} (hQm : Q.Monic) (hQirr : Irreducible Q) (hnd : ¬ (Q ∣ C)) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun a => Q * a.1 + C ≠ 0 ∧ (Q * a.1 + C).natDegree ≤ d_max ∧
          ∃ P ∈ irredSuppK (Q * a.1 + C), m < P.natDegree)).card : ℝ) /
      (qK K : ℝ) ^ m ≤
      128 * ((d_max - m : ℕ) : ℝ) / (m : ℝ) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set BadA := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => Q * a.1 + C ≠ 0 ∧ (Q * a.1 + C).natDegree ≤ d_max ∧
      ∃ P ∈ irredSuppK (Q * a.1 + C), m < P.natDegree)
  by_cases hdm : d_max ≤ m
  · have hemp : BadA = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
      obtain ⟨hne, hle, P, hPm, hPgt⟩ := (Finset.mem_filter.mp ha).2
      have hPd := Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff hne).mp hPm).2.2 hne
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
  · push Not at hdm
    set Kdiff := d_max - m
    set CofSet : Finset K[X] := (Finset.range Kdiff).biUnion (fun u =>
      letI : Fintype (MonicDegK K u) := fintypeMonicDegK K u
      ((Finset.univ : Finset (MonicDegK K u)).image Subtype.val).filter (fun A => ¬ (Q ∣ A)))
    have hcov : BadA ⊆ CofSet.biUnion (fun A =>
        (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun a => A ∣ Q * a.1 + C ∧ Irreducible ((Q * a.1 + C) /ₘ A) ∧ m < ((Q * a.1 + C) /ₘ A).natDegree)) := by
      intro a ha
      obtain ⟨hne, hle, P, hPm, hPgt⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨hPmon, hPirr, hPdvd⟩ := (mem_irredSuppK_iff hne).mp hPm
      set B := (Q * a.1 + C) /ₘ P
      have hPB : P * B = Q * a.1 + C := by
        have h := Polynomial.modByMonic_add_div (Q * a.1 + C) P
        rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hPmon).mpr hPdvd, zero_add] at h
      have hBne : B ≠ 0 := fun h0 => hne (by rw [← hPB, h0, mul_zero])
      set c := B.leadingCoeff
      have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hBne
      set A := Polynomial.C c⁻¹ * B
      have hAm : A.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hc]
      have hAdeg : A.natDegree < Kdiff := by
        have hsum := congrArg Polynomial.natDegree hPB
        rw [Polynomial.natDegree_mul hPmon.ne_zero hBne] at hsum
        rw [Polynomial.natDegree_C_mul (inv_ne_zero hc)]; omega
      have hQndA : ¬ (Q ∣ A) := fun hQA => by
        have hQB : Q ∣ B := by
          have : B = Polynomial.C c * A := by
            dsimp only [A]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
          rw [this]; exact dvd_mul_of_dvd_right hQA _
        have hQsum : Q ∣ Q * a.1 + C := by rw [← hPB]; exact dvd_mul_of_dvd_right hQB P
        exact hnd ((dvd_add_right (dvd_mul_right Q a.1)).mp hQsum)
      have hAdvd_eq : A * (Polynomial.C c * P) = Q * a.1 + C := by
        rw [← hPB]; dsimp only [A]
        calc Polynomial.C c⁻¹ * B * (Polynomial.C c * P)
            = (Polynomial.C c⁻¹ * Polynomial.C c) * (P * B) := by ring
          _ = P * B := by rw [← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      have hAdvd : A ∣ Q * a.1 + C := ⟨Polynomial.C c * P, hAdvd_eq.symm⟩
      have hquo : (Q * a.1 + C) /ₘ A = Polynomial.C c * P := by
        have h := Polynomial.modByMonic_add_div (Q * a.1 + C) A
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hAm).mpr hAdvd, zero_add] at h
        exact mul_left_cancel₀ hAm.ne_zero (h.trans hAdvd_eq.symm)
      have hqIrr : Irreducible ((Q * a.1 + C) /ₘ A) := by
        rw [hquo]
        have huC : IsUnit (Polynomial.C c) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
        exact (Associated.irreducible_iff (⟨huC.unit, by rw [IsUnit.unit_spec, mul_comm]⟩ : Associated P (Polynomial.C c * P))).mp hPirr
      have hqdeg : m < ((Q * a.1 + C) /ₘ A).natDegree := by
        rw [hquo, Polynomial.natDegree_C_mul hc]; exact hPgt
      let _ : Fintype (MonicDegK K A.natDegree) := fintypeMonicDegK K A.natDegree
      exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_biUnion.mpr ⟨A.natDegree, Finset.mem_range.mpr hAdeg,
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨A, hAm, rfl⟩, Finset.mem_univ _, rfl⟩, hQndA⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, hAdvd, hqIrr, hqdeg⟩⟩
    have hper_A : ∀ u < Kdiff, ∀ A : K[X], A.Monic → A.natDegree = u → ¬ (Q ∣ A) →
        (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
            (fun a => A ∣ Q * a.1 + C ∧ Irreducible ((Q * a.1 + C) /ₘ A) ∧
              m < ((Q * a.1 + C) /ₘ A).natDegree)).card : ℝ) ≤
          128 * (qK K : ℝ) ^ (m - u) / (m : ℝ) := fun u hu A hAm hAu hQndA => by
      have hcop : IsCoprime Q A := hQirr.coprime_iff_not_dvd.mpr hQndA
      have hu_le : u ≤ m := by omega
      have ⟨u0, v0, huv0⟩ := hcop
      set r₀ : K[X] := (-(u0 * C)) %ₘ A
      have hr₀_mem : r₀ ∈ Polynomial.degreeLT K u := hAu ▸ modByMonic_mem_degreeLTK_33a hAm _
      have hr₀_sol : A ∣ Q * r₀ + C := by
        have h1 : A ∣ r₀ - (-(u0 * C)) := dvd_modByMonic_sub_33a A _
        have h2 : A ∣ u0 * Q - 1 := ⟨-v0, by linear_combination huv0⟩
        rw [show Q * r₀ + C = Q * (r₀ - (-(u0 * C))) - (u0 * Q - 1) * C by ring]
        exact dvd_sub (dvd_mul_of_dvd_right h1 Q) (dvd_mul_of_dvd_left h2 C)
      set C' : K[X] := (Q * r₀ + C) /ₘ A
      have hAC' : A * C' = Q * r₀ + C := by
        have h := Polynomial.modByMonic_add_div (Q * r₀ + C) A
        rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hAm).mpr hr₀_sol, zero_add] at h
      let _ : Fintype (Polynomial.degreeLT K (m - u)) := fintypeDegreeLTK K (m - u)
      set z := (m - u) / 2
      have hrem : ∀ a : Polynomial.degreeLT K m, A ∣ Q * a.1 + C → a.1 %ₘ A = r₀ := fun a hAd => by
        have hd_ar : A ∣ a.1 - r₀ := hcop.symm.dvd_of_dvd_mul_left (by
          rw [show Q * (a.1 - r₀) = (Q * a.1 + C) - (Q * r₀ + C) by ring]; exact dvd_sub hAd hr₀_sol)
        have hsub : A ∣ a.1 %ₘ A - r₀ := by
          rw [show a.1 %ₘ A - r₀ = (a.1 %ₘ A - a.1) + (a.1 - r₀) by ring]
          exact dvd_add (dvd_modByMonic_sub_33a A a.1) hd_ar
        exact sub_eq_zero.mp (eq_zero_of_dvd_of_mem_degreeLTK hAm
          (sub_mem (modByMonic_mem_degreeLTK_33a hAm a.1) (hAu.symm ▸ hr₀_mem)) hsub)
      have hinj : ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun a => A ∣ Q * a.1 + C ∧ Irreducible ((Q * a.1 + C) /ₘ A) ∧
            m < ((Q * a.1 + C) /ₘ A).natDegree)).card ≤
          ((Finset.univ : Finset (Polynomial.degreeLT K (m - u))).filter
            (fun t => Irreducible (Q * t.1 + C') ∧ z < (Q * t.1 + C').natDegree)).card := by
        refine Finset.card_le_card_of_injOn (fun a => ⟨a.1 /ₘ A, hAu ▸ divByMonic_mem_degreeLTK_33a hAm a.2⟩) ?_ ?_
        · intro a ha
          obtain ⟨hAd, hIrr, hdeg⟩ := (Finset.mem_filter.mp ha).2
          have hquo_eq : (Q * a.1 + C) /ₘ A = Q * (a.1 /ₘ A) + C' := by
            have h1 := Polynomial.modByMonic_add_div (Q * a.1 + C) A
            rw [(Polynomial.modByMonic_eq_zero_iff_dvd hAm).mpr hAd, zero_add] at h1
            have hsplit := Polynomial.modByMonic_add_div a.1 A; rw [hrem a hAd] at hsplit
            exact mul_left_cancel₀ hAm.ne_zero (h1.trans (by
              calc Q * a.1 + C = Q * (r₀ + A * (a.1 /ₘ A)) + C := by rw [hsplit]
                _ = A * C' + A * (Q * (a.1 /ₘ A)) := by rw [hAC']; ring
                _ = _ := by ring))
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hquo_eq ▸ hIrr, by rw [← hquo_eq]; dsimp only [z]; omega⟩)
        · intro a₁ ha₁ a₂ ha₂ heq
          have hdiv_eq : a₁.1 /ₘ A = a₂.1 /ₘ A := congrArg Subtype.val heq
          exact Subtype.ext (by rw [← Polynomial.modByMonic_add_div a₁.1 A, ← Polynomial.modByMonic_add_div a₂.1 A,
            hrem a₁ (Finset.mem_filter.mp ha₁).2.1, hrem a₂ (Finset.mem_filter.mp ha₂).2.1, hdiv_eq])
      have hsel := selberg1_ap_irred_card_le (K := K) (N := m - u) (z := z) (by dsimp only [z]; omega) hQm hQirr C'
      have hz_ge : (m : ℝ) ≤ 4 * ((z + 1 : ℕ) : ℝ) := by
        have : m ≤ 4 * (z + 1) := by dsimp only [z]; omega
        exact_mod_cast this
      calc (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter _).card : ℝ)
          ≤ 32 * (qK K : ℝ) ^ (m - u) / ((z + 1 : ℕ) : ℝ) := (Nat.cast_le.mpr hinj).trans hsel
        _ ≤ 128 * (qK K : ℝ) ^ (m - u) / (m : ℝ) := by
            rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < ((z + 1 : ℕ) : ℝ)) hmpos]
            nlinarith [pow_nonneg hqpos.le (m - u)]
    have hnat : BadA.card ≤ ∑ A ∈ CofSet,
        ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun a => A ∣ Q * a.1 + C ∧ Irreducible ((Q * a.1 + C) /ₘ A) ∧ m < ((Q * a.1 + C) /ₘ A).natDegree)).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hdisj : (Finset.range Kdiff : Set ℕ).PairwiseDisjoint (fun u =>
        letI : Fintype (MonicDegK K u) := fintypeMonicDegK K u
        ((Finset.univ : Finset (MonicDegK K u)).image Subtype.val).filter (fun A => ¬ (Q ∣ A))) := by
      intro u₁ _ u₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro A h1 h2
      obtain ⟨M₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).1
      obtain ⟨M₂, _, h2'⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
      exact hne (M₁.2.2.symm.trans ((congrArg Polynomial.natDegree h2').symm.trans M₂.2.2))
    calc (BadA.card : ℝ) / (qK K : ℝ) ^ m
        ≤ (∑ A ∈ CofSet, (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter _).card : ℝ)) / (qK K : ℝ) ^ m :=
          div_le_div_of_nonneg_right (by exact_mod_cast hnat) (by positivity)
      _ = (∑ u ∈ Finset.range Kdiff,
            ∑ A ∈ (letI : Fintype (MonicDegK K u) := fintypeMonicDegK K u
              ((Finset.univ : Finset (MonicDegK K u)).image Subtype.val).filter (fun A => ¬ (Q ∣ A))),
              (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter _).card : ℝ)) / (qK K : ℝ) ^ m := by
          rw [Finset.sum_biUnion hdisj]
      _ ≤ (∑ u ∈ Finset.range Kdiff, 128 * (qK K : ℝ) ^ m / (m : ℝ)) / (qK K : ℝ) ^ m := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun u hu => ?_)) (by positivity)
          have hult : u < Kdiff := Finset.mem_range.mp hu
          let _ : Fintype (MonicDegK K u) := fintypeMonicDegK K u
          set Su := ((Finset.univ : Finset (MonicDegK K u)).image Subtype.val).filter (fun A => ¬ (Q ∣ A))
          have hSucard : (Su.card : ℝ) ≤ (qK K : ℝ) ^ u := by
            have h1 : Su.card ≤ ((Finset.univ : Finset (MonicDegK K u)).image Subtype.val).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            have h2 : ((Finset.univ : Finset (MonicDegK K u)).image Subtype.val).card = qK K ^ u := by
              rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, card_monicDegK]
            exact_mod_cast h1.trans_eq h2
          calc ∑ A ∈ Su, (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter _).card : ℝ)
              ≤ ∑ _A ∈ Su, 128 * (qK K : ℝ) ^ (m - u) / (m : ℝ) := Finset.sum_le_sum (fun A hA => by
                obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hA).1
                exact hper_A u hult M.1 M.2.1 M.2.2 (Finset.mem_filter.mp hA).2)
            _ = (Su.card : ℝ) * (128 * (qK K : ℝ) ^ (m - u) / (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (qK K : ℝ) ^ u * (128 * (qK K : ℝ) ^ (m - u) / (m : ℝ)) :=
                mul_le_mul_of_nonneg_right hSucard (by positivity)
            _ = 128 * (qK K : ℝ) ^ m / (m : ℝ) := by
                have hpow : (qK K : ℝ) ^ u * (qK K : ℝ) ^ (m - u) = (qK K : ℝ) ^ m := by
                  rw [← pow_add, Nat.add_sub_of_le (by omega)]
                calc (qK K : ℝ) ^ u * (128 * (qK K : ℝ) ^ (m - u) / (m : ℝ))
                    = 128 * ((qK K : ℝ) ^ u * (qK K : ℝ) ^ (m - u)) / (m : ℝ) := by ring
                  _ = _ := by rw [hpow]
      _ = 128 * ((d_max - m : ℕ) : ℝ) / (m : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp only [Kdiff]; field_simp [hqpos.ne']

/-- Combined AP mod-`Q` top-band density bound over `[aTop, d_max]`. -/
theorem density_apModQ_topBand_le {m aTop d_max : ℕ} (hm : 2 ≤ m)
    (ha : 1 ≤ aTop) (_ham : aTop ≤ m) (hd : 2 * (d_max - m) ≤ m)
    {Q C : K[X]} (hQm : Q.Monic) (hQirr : Irreducible Q) (hnd : ¬ (Q ∣ C)) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun a => Q * a.1 + C ≠ 0 ∧ (Q * a.1 + C).natDegree ≤ d_max ∧
          ∃ P ∈ irredSuppK (Q * a.1 + C), aTop ≤ P.natDegree ∧ P.natDegree ≤ d_max)).card : ℝ) /
      (qK K : ℝ) ^ m ≤
      ((m + 1 - aTop : ℕ) : ℝ) / (aTop : ℝ) + 128 * ((d_max - m : ℕ) : ℝ) / (m : ℝ) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  set S := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => Q * a.1 + C ≠ 0 ∧ (Q * a.1 + C).natDegree ≤ d_max ∧
      ∃ P ∈ irredSuppK (Q * a.1 + C), aTop ≤ P.natDegree ∧ P.natDegree ≤ d_max)
  set S1 := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => ∃ P ∈ irredSuppK (Q * a.1 + C), aTop ≤ P.natDegree ∧ P.natDegree ≤ m)
  set S2 := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => Q * a.1 + C ≠ 0 ∧ (Q * a.1 + C).natDegree ≤ d_max ∧
      ∃ P ∈ irredSuppK (Q * a.1 + C), m < P.natDegree)
  have hsub : S ⊆ S1 ∪ S2 := by
    intro a ha; obtain ⟨hne, hle, P, hPm, hPa, _⟩ := (Finset.mem_filter.mp ha).2
    by_cases hPm_le : P.natDegree ≤ m
    · exact Finset.mem_union_left S2 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, P, hPm, hPa, hPm_le⟩)
    · exact Finset.mem_union_right S1 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne, hle, P, hPm, by omega⟩)
  have hcard : (S.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S1 S2)
  have h1 := density_apModQ_prime_band_le (m := m) ha le_rfl hQm hQirr hnd
  have h2 := density_apModQ_high_prime_le (m := m) (d_max := d_max) hm hd hQm hQirr hnd
  calc (S.card : ℝ) / (qK K : ℝ) ^ m
      ≤ ((S1.card : ℝ) + (S2.card : ℝ)) / (qK K : ℝ) ^ m := div_le_div_of_nonneg_right hcard (by positivity)
    _ = (S1.card : ℝ) / (qK K : ℝ) ^ m + (S2.card : ℝ) / (qK K : ℝ) ^ m := add_div _ _ _
    _ ≤ _ := add_le_add h1 h2

omit [Fintype K] [CharP K 2] in
/-- Greedy subset extraction of a divisor with degree in `(D₀, D₀ + j₀]`. -/
private theorem exists_mid_subset_deg_K {S : Finset K[X]} {D₀ j₀ : ℕ}
    (hgt : D₀ < ∑ P ∈ S, P.natDegree) (hle : ∀ P ∈ S, P.natDegree ≤ j₀) :
    ∃ T ⊆ S, D₀ < (∑ P ∈ T, P.natDegree) ∧ (∑ P ∈ T, P.natDegree) ≤ D₀ + j₀ := by
  induction S using Finset.induction_on with
  | empty => simp at hgt
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hgt
    by_cases hs : D₀ < ∑ P ∈ s, P.natDegree
    · obtain ⟨T, hTs, h1, h2⟩ := ih hs (fun P hP => hle P (Finset.mem_insert_of_mem hP))
      exact ⟨T, hTs.trans (Finset.subset_insert a s), h1, h2⟩
    · refine ⟨insert a s, Subset.rfl, by rw [Finset.sum_insert ha]; exact hgt, ?_⟩
      rw [Finset.sum_insert ha]
      have := hle a (Finset.mem_insert_self a s); omega

/-- **AP Mod-`Q` `j₀`-Smooth Rankin Tail Bound** on `degreeLT K m`. -/
theorem density_apModQ_j0_smooth_tail_le {m j₀ D₀ : ℕ} (hDm : D₀ + j₀ ≤ m)
    {α : ℝ} (hα0 : 0 < α) {Q C : K[X]} (hQm : Q.Monic) (hQirr : Irreducible Q) (hnd : ¬ (Q ∣ C)) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun a => Q * a.1 + C ≠ 0 ∧ D₀ < (j0SmoothSqfK j₀ (Q * a.1 + C)).natDegree)).card : ℝ) /
      (qK K : ℝ) ^ m ≤
      (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K))
  set U := (smoothPrimesK K j₀).filter (fun P => P ≠ Q)
  have hUpr : ∀ P ∈ U, Prime P := fun _ hP =>
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp hP).1).2.1
  have hUmon : ∀ P ∈ U, P.Monic := fun _ hP => (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp hP).1).1
  set BadA := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => Q * a.1 + C ≠ 0 ∧ D₀ < (j0SmoothSqfK j₀ (Q * a.1 + C)).natDegree)
  set GoodS := U.powerset.filter (fun S => D₀ < (∑ P ∈ S, P.natDegree) ∧ (∑ P ∈ S, P.natDegree) ≤ m)
  have hcover : BadA ⊆ GoodS.biUnion (fun S =>
      (Finset.univ : Finset (Polynomial.degreeLT K m)).filter (fun a => (∏ P ∈ S, P) ∣ Q * a.1 + C)) := by
    intro a ha; obtain ⟨hne, hgt⟩ := (Finset.mem_filter.mp ha).2
    set Sfull := (irredSuppK (sqfreePartK (Q * a.1 + C))).filter (fun P => P.natDegree ≤ j₀)
    have hSf_mon : ∀ P ∈ Sfull, P.Monic := fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
    have hSf_deg : (j0SmoothSqfK j₀ (Q * a.1 + C)).natDegree = ∑ P ∈ Sfull, P.natDegree :=
      Polynomial.natDegree_prod_of_monic Sfull _ hSf_mon
    rw [hSf_deg] at hgt
    obtain ⟨T, hTS, hTgt, hTle⟩ := exists_mid_subset_deg_K hgt (fun _ hP => (Finset.mem_filter.mp hP).2)
    have hTU : T ⊆ U := fun P hP => by
      have hm := Finset.mem_filter.mp (hTS hP)
      have hPsf := (mem_irredSuppK_sqfreePartK.mp hm.1).1
      obtain ⟨hPm, hPirr, hPdvd⟩ := (mem_irredSuppK_iff hne).mp hPsf
      have hPneQ : P ≠ Q := by intro hPQ; rw [hPQ] at hPdvd; exact hnd ((dvd_add_right (dvd_mul_right Q a.1)).mp hPdvd)
      exact Finset.mem_filter.mpr ⟨mem_smoothPrimesK_iff.mpr ⟨hPm, hPirr, hm.2⟩, hPneQ⟩
    have hTdvd : (∏ P ∈ T, P) ∣ Q * a.1 + C := by
      rw [prod_monic_primes_dvd_iff_K (fun P hP => hUmon P (hTU hP)) (fun P hP => hUpr P (hTU hP))]
      intro P hP
      have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp (hTS hP)).1).1
      exact ((mem_irredSuppK_iff hne).mp hPsf).2.2
    exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTU, hTgt, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, hTdvd⟩⟩
  have hcard_le : (BadA.card : ℝ) / (qK K : ℝ) ^ m ≤
      ∑ S ∈ GoodS, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ)) := by
    have h1R : (BadA.card : ℝ) ≤ ∑ S ∈ GoodS,
        (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter (fun a => (∏ P ∈ S, P) ∣ Q * a.1 + C)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m)]
    refine h1R.trans ?_; rw [Finset.sum_mul]; refine Finset.sum_le_sum (fun S hS => ?_)
    have hSU := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1; have hle_m := (Finset.mem_filter.mp hS).2.2
    have hDdeg : (∏ P ∈ S, P).natDegree = ∑ P ∈ S, P.natDegree := Polynomial.natDegree_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))
    have hcop : IsCoprime Q (∏ P ∈ S, P) := IsCoprime.prod_right (fun P hP => hQirr.coprime_iff_not_dvd.mpr (fun hd =>
      (Finset.mem_filter.mp (hSU hP)).2 (monic_prime_dvd_prime_eq hQm (hUmon P (hSU hP))
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hQirr) (hUpr P (hSU hP)) hd).symm))
    rw [card_degreeLTK_ap_dvd (Polynomial.monic_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))) hcop (hDdeg ▸ hle_m)]; push_cast
    rw [hDdeg, ← Real.rpow_natCast (qK K : ℝ) m, ← Real.rpow_add hqpos, ← Real.rpow_natCast (qK K : ℝ)]
    exact le_of_eq (congrArg _ (by rw [Nat.cast_sub hle_m, Nat.cast_sum]; ring))
  have hrankin : (∑ S ∈ GoodS, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ))) ≤
      (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * ∑ S ∈ U.powerset, ∏ P ∈ S, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun S hS => ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
    have hprod : (∏ P ∈ S, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) = (qK K : ℝ) ^ ((α - 1) * ((∑ P ∈ S, P.natDegree : ℕ) : ℝ)) := by
      rw [Nat.cast_sum, Finset.mul_sum]; simp_rw [Real.rpow_def_of_pos hqpos]; rw [← Real.exp_sum, ← Finset.mul_sum]
    rw [hprod, ← Real.rpow_add hqpos]
    have hgtR : (D₀ : ℝ) ≤ ((∑ P ∈ S, P.natDegree : ℕ) : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_filter.mp hS).2.1
    exact Real.rpow_le_rpow_of_exponent_le hqge1 (by nlinarith)
  have heuler : (∑ S ∈ U.powerset, ∏ P ∈ S, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) ≤
      Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) := by
    rw [← Finset.prod_one_add U]
    have hpart : smoothPrimesK K j₀ = (Finset.Icc 1 j₀).biUnion (fun k => monicIrredFinsetK K k) := by
      ext P; simp only [mem_smoothPrimesK_iff, Finset.mem_biUnion, Finset.mem_Icc, mem_monicIrredFinsetK_iff]
      exact ⟨fun ⟨hm, hIrr, hle⟩ => ⟨P.natDegree, ⟨Irreducible.natDegree_pos hIrr, hle⟩, hm, hIrr, rfl⟩,
        fun ⟨_, ⟨_, hkj⟩, hm, hIrr, hdeg⟩ => ⟨hm, hIrr, hdeg ▸ hkj⟩⟩
    calc ∏ P ∈ U, (1 + (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)))
        ≤ Real.exp (∑ P ∈ U, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) := by
          rw [Real.exp_sum]; exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P _ => by linarith [Real.add_one_le_exp ((qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)))])
      _ ≤ Real.exp (∑ P ∈ smoothPrimesK K j₀, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) :=
          Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
      _ ≤ Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_; rw [hpart, Finset.sum_biUnion (fun _ _ _ _ hij => by
            rw [Function.onFun, Finset.disjoint_left]; intro P hi hj
            exact hij ((mem_monicIrredFinsetK_iff.mp hi).2.2.symm.trans (mem_monicIrredFinsetK_iff.mp hj).2.2))]
          calc ∑ k ∈ Finset.Icc 1 j₀, ∑ P ∈ monicIrredFinsetK K k, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))
              ≤ ∑ _k ∈ Finset.Icc 1 j₀, (qK K : ℝ) ^ (α * (j₀ : ℝ)) := Finset.sum_le_sum (fun k hk => by
                have hk1 := (Finset.mem_Icc.mp hk).1; have hkj := (Finset.mem_Icc.mp hk).2
                rw [Finset.sum_congr rfl (fun P hP => by rw [(mem_monicIrredFinsetK_iff.mp hP).2.2]), Finset.sum_const, nsmul_eq_mul]
                have hIq : (Iq K k : ℝ) ≤ (qK K : ℝ) ^ (k : ℝ) := by
                  have hup : (k : ℝ) * (Iq K k : ℝ) ≤ (qK K : ℝ) ^ k := by exact_mod_cast Iq_upper_bound (K := K) hk1
                  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
                  rw [Real.rpow_natCast]; nlinarith [show (0 : ℝ) ≤ (Iq K k : ℝ) by positivity]
                calc (Iq K k : ℝ) * (qK K : ℝ) ^ ((α - 1) * (k : ℝ))
                    ≤ (qK K : ℝ) ^ (k : ℝ) * (qK K : ℝ) ^ ((α - 1) * (k : ℝ)) := mul_le_mul_of_nonneg_right hIq (by positivity)
                  _ = (qK K : ℝ) ^ (α * (k : ℝ)) := by rw [← Real.rpow_add hqpos]; congr 1; ring
                  _ ≤ (qK K : ℝ) ^ (α * (j₀ : ℝ)) := Real.rpow_le_rpow_of_exponent_le hqge1 (mul_le_mul_of_nonneg_left (by exact_mod_cast hkj) hα0.le))
            _ = (j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ)) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  exact hcard_le.trans (hrankin.trans (mul_le_mul_of_nonneg_left heuler (by positivity)))

omit [Fintype K] [CharP K 2] in
private theorem sqfullPartK_eq_sq_mul_cube_33a (M : K[X]) :
    ∃ A B : K[X], A.Monic ∧ B.Monic ∧ sqfullPartK M = A ^ 2 * B ^ 3 := by
  set S := (irredSuppK M).filter (fun P => 2 ≤ multK M P)
  set B := ∏ P ∈ S.filter (fun P => Odd (multK M P)), P
  set A := ∏ P ∈ S, P ^ ((if Odd (multK M P) then multK M P - 3 else multK M P) / 2)
  have hSmon : ∀ P ∈ S, P.Monic := fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
  refine ⟨A, B, Polynomial.monic_prod_of_monic _ _ (fun P hP => (hSmon P hP).pow _),
    Polynomial.monic_prod_of_monic _ _ (fun P hP => hSmon P (Finset.mem_filter.mp hP).1), ?_⟩
  unfold sqfullPartK
  have hB3 : B ^ 3 = ∏ P ∈ S, P ^ (if Odd (multK M P) then 3 else 0) := by
    dsimp only [B]; rw [← Finset.prod_pow, ← Finset.prod_filter_mul_prod_filter_not S (fun P => Odd (multK M P))]
    have h1 : (∏ P ∈ S.filter (fun P => Odd (multK M P)), P ^ (if Odd (multK M P) then 3 else 0)) =
        ∏ P ∈ S.filter (fun P => Odd (multK M P)), P ^ 3 :=
      Finset.prod_congr rfl (fun P hP => by rw [ite_eq_left (Finset.mem_filter.mp hP).2])
    have h2 : (∏ P ∈ S.filter (fun P => ¬ Odd (multK M P)), P ^ (if Odd (multK M P) then 3 else 0)) = 1 :=
      Finset.prod_eq_one (fun P hP => by rw [ite_eq_right (Finset.mem_filter.mp hP).2, pow_zero])
    rw [h1, h2, mul_one]
  rw [hB3]; dsimp only [A]; rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun P hP => ?_)
  have hge2 : 2 ≤ multK M P := (Finset.mem_filter.mp hP).2
  rw [← pow_mul, ← pow_add]; congr 1
  by_cases hodd : Odd (multK M P)
  · rw [ite_eq_left hodd, ite_eq_left hodd]; rcases hodd with ⟨k, hk⟩; omega
  · rw [ite_eq_right hodd, ite_eq_right hodd]; rcases Nat.not_odd_iff_even.mp hodd with ⟨k, hk⟩; omega

omit [Fintype K] [CharP K 2] in
private theorem sqfullPartK_dvd_self_33a {F : K[X]} (hF : F ≠ 0) : sqfullPartK F ∣ F := by
  set c := F.leadingCoeff; have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF
  have hM : (Polynomial.C c⁻¹ * F).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hc]
  have h2 : sqfullPartK F ∣ Polynomial.C c⁻¹ * F := by
    rw [← sqfullPartK_C_mul (inv_ne_zero hc)]
    exact ⟨sqfreePartK (Polynomial.C c⁻¹ * F), (monic_eq_sqfreePartK_mul_sqfullPartK hM).trans (mul_comm _ _)⟩
  obtain ⟨t, ht⟩ := h2
  exact ⟨Polynomial.C c * t, by
    calc F = Polynomial.C c * (Polynomial.C c⁻¹ * F) := by
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
      _ = sqfullPartK F * (Polynomial.C c * t) := by rw [ht]; ring⟩

/-- **AP Mod-`Q` Squarefull Tail Bound** on `degreeLT K m`: handles both `h ≤ m` (exact density `q^(-h)`)
and `m < h ≤ d_max` (at most `1` solution per squarefull modulus `H`). -/
theorem density_apModQ_sqfull_tail_le {m d_max hstar : ℕ}
    {Q C : K[X]} (_hQm : Q.Monic) (hQirr : Irreducible Q) (hnd : ¬ (Q ∣ C)) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun a => Q * a.1 + C ≠ 0 ∧ (Q * a.1 + C).natDegree ≤ d_max ∧
          hstar < (sqfullPartK (Q * a.1 + C)).natDegree)).card : ℝ) /
      (qK K : ℝ) ^ m ≤
      (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 *
        ((qK K : ℝ) ^ (-(hstar : ℝ) / 2) + (qK K : ℝ) ^ ((d_max : ℝ) / 2 - (m : ℝ))) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := lt_of_lt_of_le (by norm_num) (qK_cast_ge_two (K := K))
  set r : ℝ := (qK K : ℝ) ^ (-(1 / 2 : ℝ))
  have hrpos : 0 < r := Real.rpow_pos_of_pos hqpos _
  have hrlt1 : r < 1 := by
    dsimp only [r]; rw [Real.rpow_neg hqpos.le]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hqgt1 (by norm_num))
  set Cs : ℝ := (1 - r)⁻¹
  have hCspos : 0 < Cs := inv_pos.mpr (by linarith)
  have hsqf_h_cnt : ∀ h : ℕ,
      (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun a => Q * a.1 + C ≠ 0 ∧ (sqfullPartK (Q * a.1 + C)).natDegree = h)).card : ℝ) / (qK K : ℝ) ^ m ≤
      Cs * (if h ≤ m then r ^ h else (qK K : ℝ) ^ ((h : ℝ) / 2 - (m : ℝ))) := fun h => by
    set T := (Finset.range (h / 3 + 1)).filter (fun b => 2 ∣ h - 3 * b)
    set Hset : Finset K[X] := (T.biUnion (fun b =>
      letI : Fintype (MonicDegK K ((h - 3 * b) / 2)) := fintypeMonicDegK K _
      letI : Fintype (MonicDegK K b) := fintypeMonicDegK K _
      ((Finset.univ : Finset (MonicDegK K ((h - 3 * b) / 2))) ×ˢ
       (Finset.univ : Finset (MonicDegK K b))).image (fun p => p.1.1 ^ 2 * p.2.1 ^ 3))).filter
      (fun H => H.Monic ∧ H.natDegree = h ∧ ¬ (Q ∣ H))
    have hcov_h : (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun a => Q * a.1 + C ≠ 0 ∧ (sqfullPartK (Q * a.1 + C)).natDegree = h) ⊆
        Hset.biUnion (fun H => (Finset.univ : Finset (Polynomial.degreeLT K m)).filter (fun a => H ∣ Q * a.1 + C)) := by
      intro a ha; obtain ⟨hne, hdeg⟩ := (Finset.mem_filter.mp ha).2
      set H := sqfullPartK (Q * a.1 + C)
      have hHdvd : H ∣ Q * a.1 + C := sqfullPartK_dvd_self_33a hne
      have hQndH : ¬ (Q ∣ H) := fun hQH => hnd ((dvd_add_right (dvd_mul_right Q a.1)).mp (dvd_trans hQH hHdvd))
      obtain ⟨A, B, hAm, hBm, hAB⟩ := sqfullPartK_eq_sq_mul_cube_33a (Q * a.1 + C)
      have hdeg_AB : 2 * A.natDegree + 3 * B.natDegree = h := by
        rw [← hdeg]; dsimp only [H]
        rw [hAB, Polynomial.natDegree_mul (hAm.pow 2).ne_zero (hBm.pow 3).ne_zero, hAm.natDegree_pow, hBm.natDegree_pow]
      let _ : Fintype (MonicDegK K ((h - 3 * B.natDegree) / 2)) := fintypeMonicDegK K _
      let _ : Fintype (MonicDegK K B.natDegree) := fintypeMonicDegK K _
      exact Finset.mem_biUnion.mpr ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨B.natDegree,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨A.natDegree, by omega⟩⟩,
        Finset.mem_image.mpr ⟨(⟨A, hAm, by omega⟩, ⟨B, hBm, rfl⟩), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hAB.symm⟩⟩,
        sqfullPartK_monic _, hdeg, hQndH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hHdvd⟩⟩
    have hHset_card : (Hset.card : ℝ) ≤ Cs * (qK K : ℝ) ^ ((h : ℝ) / 2) := by
      have hnat : Hset.card ≤ ∑ b ∈ T, qK K ^ ((h - 3 * b) / 2) * qK K ^ b :=
        ((Finset.card_le_card (Finset.filter_subset _ _)).trans Finset.card_biUnion_le).trans
          (Finset.sum_le_sum (fun b _ => Finset.card_image_le.trans (by simp [card_monicDegK])))
      have hR : (Hset.card : ℝ) ≤ ∑ b ∈ T, (qK K : ℝ) ^ ((h : ℝ) / 2) * r ^ b := by
        refine (by exact_mod_cast hnat : (Hset.card : ℝ) ≤ ∑ b ∈ T, (qK K : ℝ) ^ ((h - 3 * b) / 2) * (qK K : ℝ) ^ b).trans_eq
          (Finset.sum_congr rfl (fun b hb => ?_))
        have h2d := (Finset.mem_filter.mp hb).2; have hb3 : 3 * b ≤ h := by have := Finset.mem_range.mp (Finset.mem_filter.mp hb).1; omega
        dsimp only [r]
        rw [← Real.rpow_natCast (qK K : ℝ) ((h - 3 * b) / 2), ← Real.rpow_natCast (qK K : ℝ) b,
          ← Real.rpow_natCast ((qK K : ℝ) ^ _) b, ← Real.rpow_mul hqpos.le, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
        congr 1; rcases h2d with ⟨a, ha⟩
        have haR : ((h - 3 * b) / 2 : ℕ) = a := by omega
        have hsumR : (2 : ℝ) * (a : ℝ) + 3 * (b : ℝ) = (h : ℝ) := by exact_mod_cast (by omega : 2 * a + 3 * b = h)
        rw [haR]; linarith
      have hsum_b : (∑ b ∈ T, r ^ b) ≤ Cs :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
          (geom_sum_le_inv_one_sub hrpos.le hrlt1 _)
      calc (Hset.card : ℝ) ≤ (qK K : ℝ) ^ ((h : ℝ) / 2) * ∑ b ∈ T, r ^ b := by rw [Finset.mul_sum]; exact hR
        _ ≤ Cs * (qK K : ℝ) ^ ((h : ℝ) / 2) := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hsum_b (by positivity)
    have hnat_bi : ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun a => Q * a.1 + C ≠ 0 ∧ (sqfullPartK (Q * a.1 + C)).natDegree = h)).card ≤
        ∑ H ∈ Hset, ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter (fun a => H ∣ Q * a.1 + C)).card :=
      (Finset.card_le_card hcov_h).trans Finset.card_biUnion_le
    by_cases hhm : h ≤ m
    · rw [ite_eq_left hhm]
      have hper : ∀ H ∈ Hset, (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter (fun a => H ∣ Q * a.1 + C)).card : ℝ) /
          (qK K : ℝ) ^ m = (qK K : ℝ) ^ (-(h : ℝ)) := fun H hH => by
        obtain ⟨hHm, hHdeg, hQndH⟩ := (Finset.mem_filter.mp hH).2
        rw [card_degreeLTK_ap_dvd hHm (hQirr.coprime_iff_not_dvd.mpr hQndH) (hHdeg.symm ▸ hhm), hHdeg]
        push_cast; rw [Real.rpow_neg hqpos.le, Real.rpow_natCast,
          show (qK K : ℝ) ^ m = (qK K : ℝ) ^ (m - h) * (qK K : ℝ) ^ h by rw [← pow_add, Nat.sub_add_cancel hhm]]
        field_simp [hqpos.ne']
      calc _ ≤ (∑ H ∈ Hset, (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter (fun a => H ∣ Q * a.1 + C)).card : ℝ)) /
              (qK K : ℝ) ^ m := div_le_div_of_nonneg_right (by exact_mod_cast hnat_bi) (by positivity)
        _ = (Hset.card : ℝ) * (qK K : ℝ) ^ (-(h : ℝ)) := by
            rw [Finset.sum_div, Finset.sum_congr rfl hper, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Cs * (qK K : ℝ) ^ ((h : ℝ) / 2)) * (qK K : ℝ) ^ (-(h : ℝ)) := mul_le_mul_of_nonneg_right hHset_card (by positivity)
        _ = Cs * r ^ h := by
            rw [mul_assoc, ← Real.rpow_add hqpos]; congr 1
            dsimp only [r]; rw [← Real.rpow_natCast ((qK K : ℝ) ^ _) h, ← Real.rpow_mul hqpos.le]; congr 1; ring
    · rw [ite_eq_right hhm]
      have hper : ∀ H ∈ Hset, (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter (fun a => H ∣ Q * a.1 + C)).card : ℝ) ≤ 1 := fun H hH => by
        obtain ⟨hHm, hHdeg, hQndH⟩ := (Finset.mem_filter.mp hH).2
        exact_mod_cast card_degreeLTK_ap_dvd_le_one hHm (hQirr.coprime_iff_not_dvd.mpr hQndH) (by omega)
      calc _ ≤ (Hset.card : ℝ) / (qK K : ℝ) ^ m :=
            div_le_div_of_nonneg_right ((by exact_mod_cast hnat_bi : _ ≤ ∑ H ∈ Hset, _).trans ((Finset.sum_le_sum hper).trans_eq (by simp))) (by positivity)
        _ ≤ (Cs * (qK K : ℝ) ^ ((h : ℝ) / 2)) / (qK K : ℝ) ^ m := div_le_div_of_nonneg_right hHset_card (by positivity)
        _ = Cs * (qK K : ℝ) ^ ((h : ℝ) / 2 - (m : ℝ)) := by rw [mul_div_assoc, ← Real.rpow_natCast (qK K : ℝ) m, ← Real.rpow_sub hqpos]
  set Bad := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => Q * a.1 + C ≠ 0 ∧ (Q * a.1 + C).natDegree ≤ d_max ∧ hstar < (sqfullPartK (Q * a.1 + C)).natDegree)
  have hpart : Bad.card ≤ ∑ h ∈ Finset.Icc (hstar + 1) d_max,
      ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun a => Q * a.1 + C ≠ 0 ∧ (sqfullPartK (Q * a.1 + C)).natDegree = h)).card :=
    (Finset.card_le_card (fun a ha => by
      obtain ⟨hne, hle, hgt⟩ := (Finset.mem_filter.mp ha).2
      exact Finset.mem_biUnion.mpr ⟨(sqfullPartK (Q * a.1 + C)).natDegree,
        Finset.mem_Icc.mpr ⟨hgt, (Polynomial.natDegree_le_of_dvd (sqfullPartK_dvd_self_33a hne) hne).trans hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne, rfl⟩⟩)).trans Finset.card_biUnion_le
  have hsum1 : (∑ h ∈ (Finset.Icc (hstar + 1) d_max).filter (· ≤ m), r ^ h) ≤ Cs * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) := by
    set N := max d_max m
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc (hstar + 1) N)
      (fun h hh => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).2.trans (le_max_left d_max m)⟩)
      (fun _ _ _ => by positivity)).trans ?_
    by_cases hle : hstar + 1 ≤ N
    · have hshift : (∑ h ∈ Finset.Icc (hstar + 1) N, r ^ h) = r ^ (hstar + 1) * ∑ j ∈ Finset.range (N - hstar), r ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun h _ => h - (hstar + 1)) (fun h hh => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hh; omega))
          (fun h₁ h1 h₂ h2 heq => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
          (fun j hj => ⟨j + (hstar + 1), Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
          (fun h hh => by rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hh).1])
      have hrh : r ^ hstar = (qK K : ℝ) ^ (-(hstar : ℝ) / 2) := by
        dsimp only [r]; rw [← Real.rpow_natCast ((qK K : ℝ) ^ _) hstar, ← Real.rpow_mul hqpos.le]; congr 1; ring
      rw [hshift]
      calc r ^ (hstar + 1) * ∑ j ∈ Finset.range (N - hstar), r ^ j
          ≤ r ^ (hstar + 1) * Cs := mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hrpos.le hrlt1 _) (by positivity)
        _ ≤ Cs * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) := by
            rw [← hrh, mul_comm, pow_succ]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg hrpos.le hstar) hrlt1.le) hCspos.le
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  have hsum2 : (∑ h ∈ (Finset.Icc (hstar + 1) d_max).filter (fun h => ¬ h ≤ m),
      (qK K : ℝ) ^ ((h : ℝ) / 2 - (m : ℝ))) ≤ Cs * (qK K : ℝ) ^ ((d_max : ℝ) / 2 - (m : ℝ)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (d_max + 1)) (fun h hh => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).2; omega))
      (fun _ _ _ => by positivity)).trans ?_
    have hrev : (∑ h ∈ Finset.range (d_max + 1), (qK K : ℝ) ^ ((h : ℝ) / 2 - (m : ℝ))) =
        (qK K : ℝ) ^ ((d_max : ℝ) / 2 - (m : ℝ)) * ∑ j ∈ Finset.range (d_max + 1), r ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun h _ => d_max - h) (fun h hh => Finset.mem_range.mpr (by have := Finset.mem_range.mp hh; omega))
        (fun h₁ h1 h₂ h2 heq => by have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2; omega)
        (fun j hj => ⟨d_max - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by have := Finset.mem_range.mp hj; omega⟩)
        (fun h hh => by
          have hle : h ≤ d_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
          dsimp only [r]; rw [← Real.rpow_natCast ((qK K : ℝ) ^ _) (d_max - h), ← Real.rpow_mul hqpos.le, ← Real.rpow_add hqpos]
          congr 1; rw [Nat.cast_sub hle]; ring)
    rw [hrev, mul_comm]; exact mul_le_mul_of_nonneg_right (geom_sum_le_inv_one_sub hrpos.le hrlt1 _) (by positivity)
  have hsplit_sum : (∑ h ∈ Finset.Icc (hstar + 1) d_max, if h ≤ m then r ^ h else (qK K : ℝ) ^ ((h : ℝ) / 2 - (m : ℝ))) =
      (∑ h ∈ (Finset.Icc (hstar + 1) d_max).filter (· ≤ m), r ^ h) +
      (∑ h ∈ (Finset.Icc (hstar + 1) d_max).filter (fun h => ¬ h ≤ m), (qK K : ℝ) ^ ((h : ℝ) / 2 - (m : ℝ))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (hstar + 1) d_max) (· ≤ m)]
    congr 1
    · exact Finset.sum_congr rfl (fun h hh => by rw [ite_eq_left (Finset.mem_filter.mp hh).2])
    · exact Finset.sum_congr rfl (fun h hh => by rw [ite_eq_right (Finset.mem_filter.mp hh).2])
  calc (Bad.card : ℝ) / (qK K : ℝ) ^ m
      ≤ (∑ h ∈ Finset.Icc (hstar + 1) d_max, (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun a => Q * a.1 + C ≠ 0 ∧ (sqfullPartK (Q * a.1 + C)).natDegree = h)).card : ℝ)) / (qK K : ℝ) ^ m :=
          div_le_div_of_nonneg_right (by exact_mod_cast hpart) (by positivity)
    _ ≤ Cs * (∑ h ∈ Finset.Icc (hstar + 1) d_max, if h ≤ m then r ^ h else (qK K : ℝ) ^ ((h : ℝ) / 2 - (m : ℝ))) := by
          rw [Finset.sum_div, Finset.mul_sum]; exact Finset.sum_le_sum (fun h _ => hsqf_h_cnt h)
    _ ≤ Cs ^ 2 * ((qK K : ℝ) ^ (-(hstar : ℝ) / 2) + (qK K : ℝ) ^ ((d_max : ℝ) / 2 - (m : ℝ))) := by
          rw [hsplit_sum]; nlinarith [add_le_add hsum1 hsum2]

end GeneralChar2Field

end SuperPolyChar2.Part33a
