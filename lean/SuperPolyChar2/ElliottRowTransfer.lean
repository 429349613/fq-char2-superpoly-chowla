import SuperPolyChar2.ExtensionThreshold
import SuperPolyChar2.Part46j2SmallTypeI

/-! Uniform Walsh bounds for noncolliding prime rows over characteristic two. -/

namespace Elliott.RowTransfer

open Polynomial Filter Finset
open Char2Chowla.Part1 Char2Chowla.Part27a1 Char2Chowla.Part25d1
open SuperPolyChar2 Part32d Part39a Part41i Part41n Part41n6 Part42b Part44b Part46j2
open scoped Classical

universe u

attribute [local instance] fintypeDegreeLTK

variable {K : Type u} [Field K] [Fintype K] [CharP K 2]

/-- Uniformity over additive characters is preserved when deleting a residue
class, at cost at most two. The average always uses the full monic space. -/
def Controlled (m : ℕ) (f : K[X] → ℝ) (R : ℝ) : Prop :=
  ∀ γ : K[X] →+ ZMod 2,
    |wAvg (fun x : degreeLT K m =>
      let A := (monicOfDegLT m x).1
      f A * (signZ2 (γ A) : ℝ))| ≤ R

private theorem mean_bound {Y : Type*} [Fintype Y] [Nonempty Y] {f : Y → ℝ} {R : ℝ}
    (hf : ∀ y, |f y| ≤ R) : |wAvg f| ≤ R := by
  have hy : 0 < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [wAvg, abs_div, abs_of_pos hy, div_le_iff₀ hy]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ => hf i)).trans_eq (by simp [mul_comm]))

private theorem mean_swap {Y Z : Type*} [Fintype Y] [Fintype Z] (f : Y → Z → ℝ) :
    wAvg (fun y => wAvg (f y)) = wAvg (fun z => wAvg (fun y => f y z)) := by
  simp only [wAvg, ←Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm]

omit [Fintype K] in
private theorem primeSign_eq (P u A : K[X]) :
    primeSign P u A = (signZ2 (phaseForm P u A) : ℝ) := by
  change walshSign (phaseForm P u A) = _
  unfold walshSign signZ2
  split_ifs <;> norm_num

theorem Controlled.restrict {m : ℕ} {f : K[X] → ℝ} {R : ℝ}
    (H : Controlled m f R) {P : K[X]} (hp : P.Monic) (hd : 0 < P.natDegree) (z : K[X]) :
    Controlled m (fun A => if P ∣ A + z then f A else 0) R := by
  intro γ
  let G (x : degreeLT K m) (u : degreeLT K P.natDegree) : ℝ :=
    let A := (monicOfDegLT m x).1
    primeSign P u.1 (A + z) * (f A * (signZ2 (γ A) : ℝ))
  have eval (x : degreeLT K m) :
      (if P ∣ (monicOfDegLT m x).1 + z then f (monicOfDegLT m x).1 else 0) *
          (signZ2 (γ (monicOfDegLT m x).1) : ℝ) = wAvg (G x) := by
    dsimp only [G]
    rw [wAvg, ←Finset.sum_mul, mul_div_right_comm, ←wAvg, residue_orthogonality hp rfl hd]
    split_ifs <;> simp
  simp only [eval, mean_swap G]
  apply mean_bound
  intro u
  have twist (x : degreeLT K m) : G x u =
      primeSign P u.1 z * (f (monicOfDegLT m x).1 *
        (signZ2 ((phaseForm P u.1 + γ) (monicOfDegLT m x).1) : ℝ)) := by
    dsimp only [G]
    rw [primeSign_add, primeSign_eq P u.1 (monicOfDegLT m x).1,
      AddMonoidHom.add_apply, signZ2_add, Int.cast_mul]
    ring
  simp_rw [twist]
  rw [wAvg, ←mul_sum, mul_div_assoc, abs_mul,
    show |primeSign P u.1 z| = 1 by unfold primeSign walshSign; split_ifs <;> norm_num, one_mul]
  exact H (phaseForm P u.1 + γ)

theorem Controlled.avoid {m : ℕ} {f : K[X] → ℝ} {R : ℝ}
    (H : Controlled m f R) {P : K[X]} (hp : P.Monic) (hd : 0 < P.natDegree) (z : K[X]) :
    Controlled m (fun A => (if P ∣ A + z then (0:ℝ) else -1) * f A) (2*R) := by
  intro γ
  have diff (A : K[X]) :
      (if P ∣ A + z then (0:ℝ) else -1) * f A * (signZ2 (γ A) : ℝ) =
      (if P ∣ A + z then f A else 0) * (signZ2 (γ A) : ℝ) - f A * (signZ2 (γ A) : ℝ) := by
    split_ifs <;> simp
  simp only [diff, wAvg, Finset.sum_sub_distrib, sub_div]
  rw [two_mul]
  exact (abs_sub ..).trans (add_le_add (H.restrict hp hd z γ) (H γ))

/-- A normalized row carries a signed mask. In the exceptional case P divides h,
the mask deletes precisely the residue where P occurs at least twice. -/
private theorem lift_row {m : ℕ} (hm : 0 < m) {P h : K[X]}
    (hp : P.Monic) (hi : Irreducible P) (hh : h.natDegree < m + P.natDegree) :
    ∃ (c z : K[X]) (mask : K[X] → ℝ),
      c.Monic ∧ c.natDegree ≤ P.natDegree ∧ z.natDegree < m + 2*c.natDegree ∧
      P*z = c^2*h ∧
      (∀ A, (muK (P*A+h) : ℝ) = mask A * (muK (c^2*A+z) : ℝ)) ∧
      (∀ (f : K[X] → ℝ) (R : ℝ), 0 ≤ R → Controlled m f R →
        Controlled m (fun A => mask A * f A) (2*R)) := by
  by_cases divides : P ∣ h
  · obtain ⟨z, rfl⟩ := divides
    refine ⟨1, z, fun A => if P ∣ A+z then 0 else -1,
      monic_one, by simp, ?_, by simp, ?_, ?_⟩
    · simp only [natDegree_one, mul_zero, add_zero]
      by_cases hz : z = 0
      · simpa [hz] using hm
      rw [natDegree_mul hp.ne_zero hz] at hh
      omega
    · intro A
      rw [←mul_add, one_pow, one_mul]
      dsimp only
      split_ifs with hd
      · have ns : ¬Squarefree (P * (A+z)) := by
          intro sqf
          exact hi.not_isUnit ((squarefree_mul_iff.mp sqf).1 (dvd_refl P) hd)
        rw [muK_of_not_squarefree ns, Int.cast_zero, zero_mul]
      · rw [muK_mul_coprime (hi.coprime_iff_not_dvd.mpr hd), muK_irreducible hi,
          Int.cast_mul, Int.cast_neg, Int.cast_one]
    · exact fun _ _ _ H => H.avoid hp hi.natDegree_pos z
  · refine ⟨P, P*h, fun _ => -1, hp, le_rfl, ?_, by ring, ?_, ?_⟩
    · exact natDegree_mul_le.trans_lt (by omega)
    · intro A
      have cop : IsCoprime P (P*A+h) :=
        hi.coprime_iff_not_dvd.mpr (fun hd => divides ((dvd_add_right (dvd_mul_right P A)).mp hd))
      rw [show P^2*A+P*h = P*(P*A+h) by ring, muK_mul_coprime cop, muK_irreducible hi]
      simp
    · intro f R hR H γ
      simp only [neg_mul, one_mul, wAvg, Finset.sum_neg_distrib, neg_div, abs_neg]
      exact (H γ).trans (show R ≤ 2*R by linarith)

omit [Fintype K] in
private theorem no_collision {t : ℕ} {P h c z : Fin t → K[X]}
    (hc : ∀ i, (c i).Monic) (hz : ∀ i, P i * z i = c i ^ 2 * h i)
    (hd : ∀ i j, i ≠ j → P j * h i ≠ P i * h j) :
    ∀ i j, i ≠ j → Part37f.rowCore c z i j ≠ 0 := by
  intro i j hij he
  have hcore := CharTwo.add_eq_zero.mp (show c j ^ 2 * z i + c i ^ 2 * z j = 0 from he)
  apply hd i j hij
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (hc i).ne_zero) (pow_ne_zero 2 (hc j).ne_zero))
  calc
    c i ^ 2 * c j ^ 2 * (P j * h i) = P i * P j * (c j ^ 2 * z i) := by
      rw [show P i * P j * (c j ^ 2 * z i) = P j * c j ^ 2 * (P i * z i) by ring, hz]
      ring
    _ = P i * P j * (c i ^ 2 * z j) := by rw [hcore]
    _ = c i ^ 2 * c j ^ 2 * (P i * h j) := by
      rw [show P i * P j * (c i ^ 2 * z j) = P i * c i ^ 2 * (P j * z j) by ring, hz]
      ring

private theorem apply_masks {m t : ℕ} {f : K[X] → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (H : Controlled m f R) (mask : Fin t → K[X] → ℝ)
    (step : ∀ i (g : K[X] → ℝ) (B : ℝ), 0 ≤ B → Controlled m g B →
      Controlled m (fun A => mask i A * g A) (2*B)) (S : Finset (Fin t)) :
    Controlled m (fun A => (∏ i ∈ S, mask i A) * f A) (2^S.card * R) := by
  induction S using Finset.induction_on with
  | empty => simpa using H
  | @insert i S hi ih =>
      simpa only [prod_insert hi, card_insert_of_notMem hi, pow_succ', mul_assoc] using
        step i _ _ (by positivity : 0 ≤ (2:ℝ)^S.card * R) ih

/-- The actual product of t Möbius factors on shifted prime multiples.
The threshold depends only on t. No coprimality between P i and h i is assumed. -/
theorem prime_rows_walsh (t : ℕ) (ht : 1 ≤ t) :
    ∀ᶠ m : ℕ in atTop, ∀ (K : Type u) [Field K] [Fintype K] [CharP K 2],
    ∀ P h : Fin t → K[X], (∀ i, (P i).Monic) → (∀ i, Irreducible (P i)) →
    (∀ i, (P i).natDegree ≤ unitWidth t m) →
    (∀ i, (h i).natDegree < m + (P i).natDegree) →
    (∀ i j, i ≠ j → P j * h i ≠ P i * h j) →
    Controlled m (fun A => ∏ i, (muK (P i * A + h i) : ℝ))
      (2^t * (qK K : ℝ)^(-(rate t / 2) * (m : ℝ))) := by
  filter_upwards [ExtensionThreshold.uniform_dilated_walsh.{u} t ht, eventually_ge_atTop 1]
    with m H hm K _ _ _ P h hp hi hb hh hd
  choose c z mask hc hcdeg hz he hmul step using
    fun i => lift_row (show 0 < m from hm) (hp i) (hi i) (hh i)
  have raw : Controlled m (fun A => ∏ i, (muK (c i ^ 2 * A + z i) : ℝ))
      ((qK K : ℝ)^(-(rate t / 2) * (m : ℝ))) := by
    intro γ
    simpa only [wAvg, dilWalsh, Part34.dilCorrIntegrandK, Int.cast_prod] using
      H K c z γ hc (fun i => (hcdeg i).trans (hb i)) hz (no_collision hc he hd)
  simp_rw [hmul, Finset.prod_mul_distrib]
  simpa only [card_univ, Fintype.card_fin] using apply_masks (by positivity) raw mask step univ


/-- In particular, the two rows at any common nonzero shift cannot collide.
The bound also applies if one or both primes divide the shift. -/
theorem pair_walsh :
    ∀ᶠ m : ℕ in atTop, ∀ (K : Type u) [Field K] [Fintype K] [CharP K 2],
    ∀ P Q h : K[X], P.Monic → Q.Monic → Irreducible P → Irreducible Q → P ≠ Q →
      P.natDegree ≤ m/9000 → Q.natDegree = P.natDegree →
      h ≠ 0 → h.natDegree < m + P.natDegree →
    ∀ γ : K[X] →+ ZMod 2,
      |wAvg (fun x : degreeLT K m =>
        let A := (monicOfDegLT m x).1
        (muK (P*A+h) : ℝ) * (muK (Q*A+h) : ℝ) * (signZ2 (γ A) : ℝ))| ≤
        4 * (qK K : ℝ)^(-((1:ℝ)/36864000) * (m : ℝ)) := by
  filter_upwards [prime_rows_walsh.{u} 2 (by decide)] with m H K _ _ _ P Q h hp hq ip iq ne db eq nz dh γ
  have hd : ∀ i j : Fin 2, i ≠ j → ![P,Q] j * h ≠ ![P,Q] i * h := by
    intro i j hij he
    have heq := mul_right_cancel₀ nz he
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact ne heq.symm
    · exact ne heq
    · exact hij rfl
  have B := H K ![P,Q] (fun _ => h) (by intro i; fin_cases i; exact hp; exact hq)
    (by intro i; fin_cases i; exact ip; exact iq)
    (by intro i; fin_cases i; exact db; exact eq.trans_le db)
    (by intro i; fin_cases i; exact dh; exact (show h.natDegree < m + Q.natDegree by rwa [eq])) hd γ
  have er : rate 2 / 2 = (1:ℝ) / 36864000 := by norm_num [rate]
  simp only [Fin.prod_univ_two, er, show (2:ℝ)^2 = 4 by norm_num] at B
  exact B


end Elliott.RowTransfer
