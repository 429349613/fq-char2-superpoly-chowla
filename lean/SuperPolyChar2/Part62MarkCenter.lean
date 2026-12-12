import SuperPolyChar2.Part62MarkRows
import SuperPolyChar2.Part62Schedule
import SuperPolyChar2.Part62Moments

/-!
# From the signed contrast and the unmarked count to the central rough sum

Translation by the binary shift exchanges the tested polynomial and the
polynomial carrying the divisor weight. The selected part uses the signed
contrast after truncation. The complementary part uses the original
nonnegative rough weights throughout.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter UniqueFactorizationMonoid Part36b1b
open Part46a Part46f Part46g Part46h Part46h1 Part49a Part49b
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section

private theorem mark_translate {n : ℕ} (hn : 2 < n) (φ : Pol → ℝ) :
    (∑ F ∈ monics K n, φ (F+shift)) = ∑ F ∈ monics K n, φ F := by
  have closed (F : Pol) (hF : F ∈ monics K n) : F+shift ∈ monics K n := by
    obtain ⟨hm, hd⟩ := mem_monic_layer.mp hF
    have h : shift.natDegree < F.natDegree := by
      rw [hd]
      exact (natDegree_add_le ((X : Pol)^2) X).trans_lt (by simp; exact hn)
    exact mem_monic_layer.mpr ⟨hm.add_of_left (degree_lt_degree h),
      (natDegree_add_eq_left_of_natDegree_lt h).trans hd⟩
  have inv (F : Pol) : F+shift+shift = F := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  exact sum_bij' (fun F _ => F+shift) (fun F _ => F+shift) closed closed
    (fun F _ => inv F) (fun F _ => inv F) (fun _ _ => rfl)

private def markSelected (f : Pol → ℤ) (n j : ℕ) (w : Pol → ℝ) : ℝ :=
  ∑ F ∈ monics K n, if bare n F then 0 else (f F : ℝ) * layerSum j w (F+shift)

private theorem mark_selected_product (f : Pol → ℤ) {n j : ℕ} (hn : 2 < n) (hj : j ≤ n)
    (w : Pol → ℝ) :
    markSelected f n j w =
      ∑ B ∈ monics K j, ∑ C ∈ monics K (n-j),
        w B * w C * (if bare n (B*C+shift) then (0 : ℝ) else (f (B*C+shift) : ℝ)) := by
  let φ (G : Pol) := if bare n (G+shift) then (0 : ℝ) else (f (G+shift) : ℝ)
  calc
    _ = ∑ G ∈ monics K n, layerSum j w G * φ G := by
      unfold markSelected
      rw [← mark_translate hn
        (fun F => if bare n F then 0 else (f F : ℝ) * layerSum j w (F+shift))]
      apply sum_congr rfl
      intro G _
      unfold φ
      rw [add_assoc G shift shift, CharTwo.add_self_eq_zero, add_zero]
      split <;> ring
    _ = _ := by
      have h := markLong_sum (e := j) (k := n-j) (by omega : j+(n-j)=n) w w φ
      simpa only [markLong, layerSum, sum_filter] using h

private theorem mark_selected_error {f : Pol → ℤ} (hf : SignFn f) {n : ℕ}
    (hn : 2 < n) (j : ℕ) (w v : Pol → ℝ) :
    |markSelected f n j w - markSelected f n j v| ≤
      ∑ G ∈ monics K n, |layerSum j w G - layerSum j v G| := by
  unfold markSelected
  rw [← sum_sub_distrib, ← mark_translate hn (fun G => |layerSum j w G - layerSum j v G|)]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro F _
  split_ifs
  · rw [sub_zero, abs_zero]; exact abs_nonneg _
  · rw [← mul_sub, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (sign_abs hf F)

private theorem mark_discarded {f : Pol → ℤ} (hf : SignFn f) {n j : ℕ}
    (hn : 2 < n) (hj : j ≤ n) :
    |shiftSum f n j (rwgt (screen n)) (rwgt (screen n)) -
      markSelected f n j (rwgt (screen n))| ≤
      ∑ B ∈ monics K j, ∑ A ∈ monics K (n-j),
        if bare n (B*A+shift) then rwgt (screen n) B * rwgt (screen n) A else 0 := by
  rw [shiftSum, mark_selected_product f hn hj, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro B _
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro A _
  have nonneg (F : Pol) : 0 ≤ rwgt (screen n) F := by unfold rwgt; split <;> norm_num
  split_ifs
  · rw [mul_zero, sub_zero, abs_mul, abs_of_nonneg (mul_nonneg (nonneg B) (nonneg A))]
    exact mul_le_of_le_one_right (mul_nonneg (nonneg B) (nonneg A)) (sign_abs hf _)
  · simp

private theorem mark_low (ht : ThirdBound) :
    ∀ᶠ n : ℕ in atTop, ∀ f : Pol → ℤ, SignFn f →
      |shiftSum f n (low n) (rwgt (screen n)) (rwgt (screen n))| ≤
        (2 : ℝ)^n / (n : ℝ)^5 := by
  filter_upwards [range_data, ht 5] with n hr h
  intro f hf
  have hw (a : Pol) : |rwgt (screen n) a| ≤ 1 := by unfold rwgt; split <;> norm_num
  have est := h f hf (low n) (hr.mid.le.trans hr.small) hr.thirdLow
    (rwgt (screen n)) (rwgt (screen n))
    (fun a ha => (hw a).trans (one_le_divs (mem_monic_layer.mp ha).1)) (fun a _ => hw a)
  have eq : shiftSum f n (low n) (rwgt (screen n)) (rwgt (screen n)) =
      bilinearSum f shift n (low n) (rwgt (screen n)) (rwgt (screen n)) := by
    unfold shiftSum bilinearSum
    apply sum_congr rfl
    intro B _
    apply sum_congr rfl
    intro A _
    rw [mul_comm (rwgt (screen n) B) (rwgt (screen n) A)]
  rwa [eq]

private theorem mark_combine_center {M H m h a b R P : ℝ} (hH : |H| ≤ R)
    (hm : |M-m| ≤ P) (hh : |H-h| ≤ P) (ha : |a-m| ≤ R) (hb : |b-h| ≤ R)
    (diff : |a-b| ≤ R) : |M| ≤ 2*P+4*R := by
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hH, abs_le.mp hm, abs_le.mp hh, abs_le.mp ha,
    abs_le.mp hb, abs_le.mp diff]

private theorem mark_center_allowance {n : ℕ} (hn : 2 < n) (hl : 1 ≤ lg n) :
    4 * ((2 : ℝ)^n / (n : ℝ)^5) ≤ 2^n * (lg n : ℝ)^11 / (n : ℝ)^3 := by
  have np : (2 : ℝ) < n := by exact_mod_cast hn
  have lg1 : (1 : ℝ) ≤ lg n := by exact_mod_cast hl
  have n2 : (4 : ℝ) ≤ (n : ℝ)^2 := by nlinarith
  calc
    _ ≤ (n : ℝ)^2 * ((2 : ℝ)^n / (n : ℝ)^5) :=
      mul_le_mul_of_nonneg_right n2 (by positivity)
    _ = (2 : ℝ)^n / (n : ℝ)^3 := by
      have h : 0 < (n : ℝ) := by linarith
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ lg1)) (by positivity)

/-- Combine the two marked layers after replacing the truncated weights
only on their signed contribution. The positive counts are applied to the
untruncated layers and the shorter rough layer is handled by Type II. -/
theorem center_of_bounds (ht : ThirdBound) (hb : BareBound)
    (hm : ∀ᶠ n : ℕ in atTop, ∀ f : Pol → ℤ, SignFn f → ∀ m : ℕ, Center n m →
      |∑ F ∈ monics K n, if bare n F then (0:ℝ) else (f F:ℝ) * contrast n m (F+shift)| ≤
        (2:ℝ)^n / (n:ℝ)^5)
    (he : ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j ≤ n →
      (∑ G ∈ monics K n, |layerSum j (approx n) G - layerSum j (rwgt (screen n)) G|) ≤
        (2:ℝ)^n / (n:ℝ)^5) : CenterBound := by
  obtain ⟨C, hC, count⟩ := hb
  refine ⟨2*C+1, by positivity, ?_⟩
  filter_upwards [range_data, count, hm, he, mark_low ht] with n hr pos mid err hlo
  intro f hf m center
  have nn : 2 < n := by have := hr.big; omega
  have ll : low n ≤ m := by
    have := hr.trip
    have := hr.third_le
    have := center.1
    unfold low
    omega
  have le := center.2
  have mn : m ≤ n := by omega
  have ln : low n ≤ n := ll.trans mn
  have m₁ := (mark_discarded hf nn mn).trans (pos m ll le)
  have h₁ := (mark_discarded hf nn ln).trans (pos (low n) le_rfl (ll.trans le))
  have m₂ := (mark_selected_error hf nn m (approx n) (rwgt (screen n))).trans (err m mn)
  have h₂ := (mark_selected_error hf nn (low n) (approx n) (rwgt (screen n))).trans
    (err (low n) ln)
  have diff : |markSelected f n m (approx n) - markSelected f n (low n) (approx n)| ≤
      (2 : ℝ)^n / (n : ℝ)^5 := by
    have eq : markSelected f n m (approx n) - markSelected f n (low n) (approx n) =
        ∑ F ∈ monics K n, if bare n F then (0:ℝ) else
          (f F:ℝ) * contrast n m (F+shift) := by
      unfold markSelected contrast
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun F _ => by split <;> simp [mul_sub]
    rw [eq]
    exact mid f hf m center
  have paid := mark_center_allowance nn (by have := hr.logBig; omega)
  apply (mark_combine_center (hlo f hf) m₁ h₁ m₂ h₂ diff).trans
  exact (add_le_add le_rfl paid).trans_eq (by ring)

end
end SuperPolyChar2.Part62
