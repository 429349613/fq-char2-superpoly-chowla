import SuperPolyChar2.Part62CRT
import SuperPolyChar2.Part62Cells
import SuperPolyChar2.Part62InvForced

/-!
# Complete rows of inverse frequencies

The monic endpoint sign is constant within a row. The loss from
the number of nonzero frequencies is charged only after summing the
whole inverse phase over the free polynomial.
-/

namespace SuperPolyChar2.Part62
open Polynomial Finset Filter Part46f Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section

theorem phase_row_zero {N l : ℕ} (h : l ≤ N) (u : ℕ) (D E g Y L : Pol) :
    phaseRow N l u D E g Y L = 0 := by
  simp [phaseRow, nonzeroPhase_empty h]

theorem phase_row_expand (N l u : ℕ) (D E g Y L : Pol) :
    phaseRow N l u D E g Y L =
      ∑ W ∈ (lowBox (l-N)).erase 0, phaseSign N l W *
        ∑ x ∈ monics K u, if L ∣ x ∧ IsCoprime x (Y*D) then
          invSign (Y*D) (W*crtNum D E g Y) x else 0 := by
  unfold phaseRow nonzeroPhase
  symm
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : L ∣ x ∧ IsCoprime x (Y*D)
  · simp only [ite_eq_left h]
  · simp [h]

private theorem phase_row_trivial {M : Pol} (hm : M.Monic) (hp : 0 < M.natDegree)
    (C L : Pol) (u : ℕ) :
    |∑ x ∈ monics K u, if L ∣ x ∧ IsCoprime x M then invSign M C x else 0| ≤
      (2:ℝ)^u := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  have card : (∑ _x ∈ monics K u, (1:ℝ)) = (2:ℝ)^u := by
    simp only [sum_const, nsmul_eq_mul, mul_one, monics,
      card_image_of_injective _ Subtype.val_injective, card_univ, card_monicDegK,
      qK, K, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  rw [← card]
  apply sum_le_sum
  intro x _
  split
  · exact (Part54CStripRectangleSupport.phase_sign hm hp _).le
  · simp

/-- The small nonzero frequency can increase the common-divisor
degree by at most its own degree, without a coprimality requirement. -/
theorem phase_row_gcd {D E g Y W : Pol} {d : ℕ}
    (hd : D.natDegree = d) (he : E.natDegree = d) (hne : D ≠ E)
    (hg : g.Monic) (hy : Y.Monic) (hey : IsCoprime E (g*Y))
    (hj : g ∣ shift*(D+E)) (hw : W ≠ 0) :
    (gcd (W*crtNum D E g Y) (Y*D)).natDegree ≤ W.natDegree+2+d := by
  let T := crtNum D E g Y
  let G := gcd (W*T) (Y*D)
  have hdiv : G ∣ W * gcd G T := dvd_mul_gcd_of_dvd_mul (gcd_dvd_left _ _)
  have hdiv' : gcd G T ∣ gcd T (Y*D) :=
    dvd_gcd (gcd_dvd_right G T) ((gcd_dvd_left G T).trans (gcd_dvd_right _ _))
  have hJ : G ∣ W * (shift*(D+E)) :=
    hdiv.trans (mul_dvd_mul_left W (hdiv'.trans (crtNum_gcd hg hy hey hj)))
  have hn : shift ≠ 0 := by
    intro eq
    have hs := crt_shift_degree
    rw [eq, natDegree_zero] at hs
    omega
  have hs : D+E ≠ 0 := by rw [← CharTwo.sub_eq_add]; exact sub_ne_zero.mpr hne
  have deg := natDegree_le_of_dvd hJ (mul_ne_zero hw (mul_ne_zero hn hs))
  rw [natDegree_mul hw (mul_ne_zero hn hs), natDegree_mul hn hs, crt_shift_degree] at deg
  have sumdeg := natDegree_add_le D E
  change G.natDegree ≤ _
  omega

private theorem phase_row_count (s : ℕ) :
    (((lowBox s).erase 0).card : ℝ) ≤ (2:ℝ)^s := by
  have h : (lowBox s).card = 2^s := by
    simp only [lowBox, card_image_of_injective _ Subtype.val_injective, card_univ]
    calc
      _ = @Fintype.card _ (fintypeDegreeLTK K s) :=
        congrArg (@Fintype.card _) (Subsingleton.elim _ _)
      _ = 2^s := by rw [card_degreeLTK]; rfl
  have h' := (card_le_card (erase_subset 0 (lowBox s))).trans_eq h
  exact_mod_cast h'

theorem phase_row_bound :
    ∀ᶠ n : ℕ in atTop, ∀ (N l u d : ℕ) (D E g Y L : Pol),
    100000*d ≤ n → D.Monic → D.natDegree = d → E.natDegree = d → D ≠ E →
    g.Monic → Y.Monic → L.Monic → IsCoprime E (g*Y) → g ∣ shift*(D+E) →
    48*n ≤ 100*(Y*D).natDegree → 100*(Y*D).natDegree ≤ 52*n →
    u ≤ 52*n/100 → 1000*(l-N) ≤ n →
    |phaseRow N l u D E g Y L| ≤ (2:ℝ)^(l-N) *
      (if n < 20*Part59.rho (Y*D) then (2:ℝ)^u else (2:ℝ)^(n/3)) := by
  filter_upwards [inverse_forced_bound, eventually_ge_atTop 1000] with n hInv hn
  intro N l u d D E g Y L hd0 hD hd he hne hg hy hL hey hj hlo hhi hu hlim
  let bound := if n < 20*Part59.rho (Y*D) then (2:ℝ)^u else (2:ℝ)^(n/3)
  have pos : 0 ≤ bound := by unfold bound; split <;> positivity
  rw [phase_row_expand]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _W ∈ (lowBox (l-N)).erase 0, bound := by
      apply sum_le_sum
      intro W hW
      have sign : |phaseSign N l W| = 1 := by unfold phaseSign; split <;> norm_num
      rw [abs_mul, sign, one_mul]
      unfold bound
      split
      · exact phase_row_trivial (hy.mul hD) (by omega) _ _ _
      · obtain ⟨hw,hwdeg⟩ := crt_mem_frequency.mp hW
        have deg := phase_row_gcd hd he hne hg hy hey hj hw
        exact hInv (Y*D) _ L u (hy.mul hD) hL hlo hhi (by omega) (by omega) hu
    _ = (((lowBox (l-N)).erase 0).card : ℝ) * bound := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (2:ℝ)^(l-N) * bound := mul_le_mul_of_nonneg_right (phase_row_count _) pos

end
end SuperPolyChar2.Part62
