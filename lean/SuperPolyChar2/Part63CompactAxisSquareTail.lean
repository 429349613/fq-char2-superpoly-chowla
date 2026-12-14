import SuperPolyChar2.Part63DivisorMoments
import SuperPolyChar2.Part63CompactAxisSquare

/-!
# Long-axis moments and removal of the large square part

The full shifted product remains in the argument.  The M and E masks
need not be independent; in particular the latter can depend on F=Y/M.
All estimates use the unrestricted original (D,A) boxes, before any
change to axis or row coordinates.
-/

namespace SuperPolyChar2.Part63

open Polynomial Finset Char2Chowla.Part27a1 Part36b1b
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K]

/-- Real number of monic divisors. -/
def compactDivisorMass (f : K[X]) : ℝ := (monicDivisorsK f).card

theorem compactDivisorMass_nonneg (f : K[X]) : 0 ≤ compactDivisorMass f := by
  unfold compactDivisorMass
  positivity

theorem compactDivisorMass_one_le {f : K[X]} (hf : f ≠ 0) : 1 ≤ compactDivisorMass f := by
  have hpos : 0 < (monicDivisorsK f).card :=
    card_pos.mpr ⟨1,(mem_monicDivisorsK hf).mpr ⟨monic_one,one_dvd _⟩⟩
  unfold compactDivisorMass
  exact_mod_cast (show 1 ≤ (monicDivisorsK f).card from hpos)

theorem compactDivisorMass_mono {f g : K[X]} (hfg : f ∣ g) (hg : g ≠ 0) :
    compactDivisorMass f ≤ compactDivisorMass g := by
  have hf : f ≠ 0 := ne_zero_of_dvd_ne_zero hg hfg
  have hsub : monicDivisorsK f ⊆ monicDivisorsK g := by
    intro d hd
    obtain ⟨hm,hdvd⟩ := (mem_monicDivisorsK hf).mp hd
    exact (mem_monicDivisorsK hg).mpr ⟨hm,hdvd.trans hfg⟩
  exact Nat.cast_le.mpr (card_le_card hsub)

/-- The inner tags on a quotient are still honest divisors of Y,
including when M and Y/M have common factors. -/
theorem compact_quotient_divisors {Y M : K[X]} (hY : Y ≠ 0)
    (hM : M ∈ monicDivisorsK Y) : monicDivisorsK (Y /ₘ M) ⊆ monicDivisorsK Y := by
  obtain ⟨hm,⟨F,hF⟩⟩ := (mem_monicDivisorsK hY).mp hM
  rw [hF,mul_divByMonic_cancel_left _ hm]
  have h0 : M * F ≠ 0 := hF ▸ hY
  intro E hE
  obtain ⟨he,hdvd⟩ := (mem_monicDivisorsK (right_ne_zero_of_mul h0)).mp hE
  exact (mem_monicDivisorsK h0).mpr ⟨he,dvd_mul_of_dvd_right hdvd _⟩

/-- A pointwise majorant for the complete inner long-axis sum with
arbitrary coupled masks, including its M and E multiplicities. -/
theorem compact_axis_inner_weight_le {D A Y : K[X]} (hX : D*A ≠ 0) (hY : Y ≠ 0)
    (C : ℕ) (S : Finset K[X]) (T : K[X] → Finset K[X]) (w : K[X] → K[X] → ℂ)
    (hS : S ⊆ monicDivisorsK Y)
    (hT : ∀ M ∈ S, T M ⊆ monicDivisorsK (Y /ₘ M))
    (hw : ∀ M ∈ S, ∀ E ∈ T M, ‖w M E‖ ≤
      compactDivisorMass D ^ C * compactDivisorMass A ^ C *
        (compactDivisorMass M ^ C * compactDivisorMass E ^ C)) :
    ‖∑ M ∈ S, ∑ E ∈ T M, w M E‖ ≤
      (compactDivisorMass (D*A)*compactDivisorMass Y)^(2*C+2) := by
  let X := D*A
  let R := compactDivisorMass X * compactDivisorMass Y
  have hX1 : 1 ≤ compactDivisorMass X := compactDivisorMass_one_le hX
  have hY1 : 1 ≤ compactDivisorMass Y := compactDivisorMass_one_le hY
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hX1 hY1
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hYr : compactDivisorMass Y ≤ R :=
    le_mul_of_one_le_left (compactDivisorMass_nonneg _) hX1
  have hTY (M) (hM : M ∈ S) : T M ⊆ monicDivisorsK Y :=
    (hT M hM).trans (compact_quotient_divisors hY (hS hM))
  have hc (M) (hM : M ∈ S) (E) (hE : E ∈ T M) : ‖w M E‖ ≤ R^(2*C) := by
    have h : ∀ {f g : K[X]}, f ∣ g → g ≠ 0 →
        compactDivisorMass f ^ C ≤ compactDivisorMass g ^ C :=
      fun hfg hg => pow_le_pow_left₀ (compactDivisorMass_nonneg _)
        (compactDivisorMass_mono hfg hg) _
    refine (hw M hM E hE).trans ?_
    have hp := mul_le_mul
      (h (dvd_mul_right D A) hX) (h (dvd_mul_left A D) hX)
      (pow_nonneg (compactDivisorMass_nonneg _) _) (pow_nonneg (compactDivisorMass_nonneg _) _)
    have hq := mul_le_mul
      (h ((mem_monicDivisorsK hY).mp (hS hM)).2 hY)
      (h ((mem_monicDivisorsK hY).mp (hTY M hM hE)).2 hY)
      (pow_nonneg (compactDivisorMass_nonneg _) _) (pow_nonneg (compactDivisorMass_nonneg _) _)
    refine (mul_le_mul hp hq
      (mul_nonneg (pow_nonneg (compactDivisorMass_nonneg _) _)
        (pow_nonneg (compactDivisorMass_nonneg _) _))
      (mul_nonneg (pow_nonneg (compactDivisorMass_nonneg _) _)
        (pow_nonneg (compactDivisorMass_nonneg _) _))).trans_eq ?_
    unfold R X
    rw [two_mul,pow_add,mul_pow,mul_mul_mul_comm]
  have htag (M) (hM : M ∈ S) : ‖∑ E ∈ T M, w M E‖ ≤ R * R^(2*C) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (hc M hM)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card (hTY M hM))).trans hYr) (pow_nonneg hR0 _)
  refine (norm_sum_le _ _).trans ((sum_le_sum htag).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card hS)).trans hYr)
    (mul_nonneg hR0 (pow_nonneg hR0 _))).trans_eq ?_
  change R * (R * R^(2*C)) = R^(2*C+2)
  rw [pow_add,sq,← mul_assoc,mul_comm]

/-- A completely explicit polynomial degree for the second moment. -/
def compactAxisMassExponent (c : ℕ) : ℕ := 2^((c*2+1)*2)-1

variable [CharP K 2] {h : K[X]} {d a : ℕ}

/-- The unrestricted second moment; pointwise masks and coupled
inner sums may be retained inside w. -/
theorem compact_axis_weight_second_moment (c : ℕ)
    (hh : h.degree < ((d+a:ℕ) : WithBot ℕ))
    (w : MonicDegK K d → MonicDegK K a → ℂ)
    (hw : ∀ D A, ‖w D A‖ ≤
      (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    (∑ D, ∑ A, ‖w D A‖^2) ≤
      ((↑(d+a:ℕ):ℝ)+1)^compactAxisMassExponent c * (qK K:ℝ)^(d+a) := by
  refine le_trans ?_ (divisor_shifted_product_moment d a (c*2) hh)
  refine sum_le_sum fun D _ => sum_le_sum fun A _ => ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hw D A) 2

/-- The large-square estimate with its actual weights restored. -/
theorem compact_axis_bad_square_weighted (t c : ℕ)
    (hh : h.degree < ((d+a:ℕ) : WithBot ℕ))
    (w : MonicDegK K d → MonicDegK K a → ℂ)
    (hw : ∀ D A, ‖w D A‖ ≤
      (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    ‖∑ D ∈ compactAxisBadSquare K d t, ∑ A, w D A‖^2 * (qK K:ℝ)^t ≤
      ((↑(d+a:ℕ):ℝ)+1)^(compactAxisMassExponent c + 1) * ((qK K:ℝ)^(d+a))^2 := by
  have hdeg : (d:ℝ)+1 ≤ (↑(d+a:ℕ):ℝ)+1 := by push_cast; linarith
  refine (compact_axis_bad_square_cauchy d a t w).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hdeg (by positivity))
    (compact_axis_weight_second_moment c hh w hw)
      (by positivity) (by positivity)).trans_eq ?_
  rw [pow_succ',sq,mul_mul_mul_comm]

/-- A logarithmic-square cutoff dominates every fixed polynomial.
The degree threshold is explicit and independent of the moving shift. -/
theorem compact_axis_clog_square_absorb {q n p : ℕ} (hq : 2 ≤ q)
    (hn : 2^(2*p+1) ≤ n) :
    (n+1)^p ≤ q^(Nat.clog 2 n)^2 := by
  let u := Nat.clog 2 n
  have hu : 2*p+1 ≤ u :=
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.log_le_clog _ _)
  have hpow : n+1 ≤ 2^(u+1) := by
    have hn' : n ≤ 2^u := Nat.le_pow_clog (by decide : 1 < 2) n
    have hp : 0 < 2^u := by positivity
    rw [pow_succ]
    omega
  have he : (u+1)*p ≤ u^2 := calc
    _ ≤ (2*u)*p := Nat.mul_le_mul_right p (by omega)
    _ = u*(2*p) := by ring
    _ ≤ u*u := Nat.mul_le_mul_left u (by omega)
    _ = _ := (sq u).symm
  refine (Nat.pow_le_pow_left hpow _).trans ?_
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans
    (Nat.pow_le_pow_left hq _)

/-- Restored large-square tail: any prescribed power B after division
by q^(d+a). No shortness or squarefreeness of the labels is needed. -/
theorem compact_axis_bad_square_power (B c : ℕ)
    (hh : h.degree < ((d+a:ℕ) : WithBot ℕ))
    (hn : 2^(2*(compactAxisMassExponent c + 1 + B*2)+1) ≤ d+a)
    (w : MonicDegK K d → MonicDegK K a → ℂ)
    (hw : ∀ D A, ‖w D A‖ ≤
      (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    ‖∑ D ∈ compactAxisBadSquare K d ((Nat.clog 2 (d+a))^2), ∑ A, w D A‖ *
        (↑(d+a:ℕ):ℝ)^B ≤ (qK K:ℝ)^(d+a) := by
  let n := d+a
  let E := compactAxisMassExponent c + 1
  let t := (Nat.clog 2 n)^2
  let z := ‖∑ D ∈ compactAxisBadSquare K d t, ∑ A, w D A‖
  let Q := (qK K:ℝ)
  have hQ : 0 < Q := by
    unfold Q
    exact_mod_cast (show 0 < qK K from Fintype.card_pos)
  have hp : ((n:ℝ)+1)^E * ((n:ℝ)^B)^2 ≤ Q^t := by
    rw [← pow_mul]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) (le_add_of_nonneg_right zero_le_one) _) (by positivity)).trans ?_
    rw [← pow_add]
    unfold Q
    exact_mod_cast (show (n+1)^(E+B*2) ≤ qK K^t from
      compact_axis_clog_square_absorb (show 2 ≤ qK K from Fintype.one_lt_card) hn)
  have hw' : z^2 * Q^t ≤ ((n:ℝ)+1)^E * (Q^n)^2 :=
    compact_axis_bad_square_weighted t c hh w hw
  change z * (n:ℝ)^B ≤ Q^n
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  apply le_of_mul_le_mul_right _ (pow_pos hQ t)
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hw' (sq_nonneg _)).trans ?_
  rw [mul_comm _ ((Q^n)^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left hp (sq_nonneg _)

/-- Direct two-label version of the preceding bound. -/
theorem compact_axis_bad_square_labels (B C : ℕ)
    (hh : h.degree < ((d+a:ℕ) : WithBot ℕ))
    (hn : 2^(2*(compactAxisMassExponent (2*C+2) + 1 + B*2)+1) ≤ d+a)
    (S : MonicDegK K d → MonicDegK K a → Finset K[X])
    (T : MonicDegK K d → MonicDegK K a → K[X] → Finset K[X])
    (w : MonicDegK K d → MonicDegK K a → K[X] → K[X] → ℂ)
    (hS : ∀ D A, S D A ⊆ monicDivisorsK (D.val*A.val+h))
    (hT : ∀ D A, ∀ M ∈ S D A, T D A M ⊆ monicDivisorsK ((D.val*A.val+h) /ₘ M))
    (hw : ∀ D A, ∀ M ∈ S D A, ∀ E ∈ T D A M, ‖w D A M E‖ ≤
      compactDivisorMass D.val ^ C * compactDivisorMass A.val ^ C *
        (compactDivisorMass M ^ C * compactDivisorMass E ^ C)) :
    ‖∑ D ∈ compactAxisBadSquare K d ((Nat.clog 2 (d+a))^2), ∑ A,
      ∑ M ∈ S D A, ∑ E ∈ T D A M, w D A M E‖ *
        (↑(d+a:ℕ):ℝ)^B ≤ (qK K:ℝ)^(d+a) := by
  refine compact_axis_bad_square_power B (2*C+2) hh hn _ ?_
  intro D A
  have hX := D.property.1.mul A.property.1
  have hlt : h.degree < (D.val*A.val).degree := by
    rw [degree_eq_natDegree hX.ne_zero, D.property.1.natDegree_mul A.property.1,
      D.property.2,A.property.2]
    exact hh
  exact compact_axis_inner_weight_le hX.ne_zero (hX.add_of_left hlt).ne_zero
    C _ _ _ (hS D A) (hT D A) (hw D A)

/-- Size of the truncation exponent for the A-coefficient. -/
def compactAxisAlphaCut (B c C : ℕ) : ℕ := 2 * (2^((c+C+1)*2)-1) + B

/-- The second truncation in the long-axis argument. The threshold
is polynomial and the loss is uniform even in the moving target.
The sum may be restricted to any collection of D's, for example
those retained after removing the large square part. -/
theorem compact_axis_bad_alpha (B c C : ℕ)
    (hh : h.degree < ((d+a:ℕ) : WithBot ℕ)) (hn : 2 ≤ d+a)
    (R : Finset (MonicDegK K d)) (α : MonicDegK K a → ℂ)
    (hα : ∀ A, ‖α A‖ ≤ compactDivisorMass A.val ^ C)
    (w : MonicDegK K d → MonicDegK K a → ℂ)
    (hw : ∀ D A, ‖w D A‖ ≤
      (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    ‖∑ D ∈ R, ∑ A ∈ univ.filter (fun A => (↑(d+a:ℕ):ℝ)^compactAxisAlphaCut B c C < ‖α A‖),
      w D A‖ * (↑(d+a:ℕ):ℝ)^B ≤ (qK K:ℝ)^(d+a) := by
  let n := d+a
  let H := 2^((c+C+1)*2)-1
  let S := univ.filter (fun A => (n:ℝ)^compactAxisAlphaCut B c C < ‖α A‖)
  let T := fun (D : MonicDegK K d) (A : MonicDegK K a) =>
    compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h)
  have hi (D A) (hA : A ∈ S) : ‖w D A‖ * (n:ℝ)^(2*H+B) ≤ T D A^(c+C) := by
    have hX := D.property.1.mul A.property.1
    have hlt : h.degree < (D.val*A.val).degree := by
      rw [degree_eq_natDegree hX.ne_zero, D.property.1.natDegree_mul A.property.1,
        D.property.2,A.property.2]
      exact hh
    have ha : compactDivisorMass A.val ≤ T D A :=
      (compactDivisorMass_mono (dvd_mul_left A.val D.val) hX.ne_zero).trans
        (le_mul_of_one_le_right (compactDivisorMass_nonneg _)
          (compactDivisorMass_one_le (hX.add_of_left hlt).ne_zero))
    have hb : (n:ℝ)^(2*H+B) ≤ T D A ^ C :=
      ((mem_filter.mp hA).2.le.trans (hα A)).trans
        (pow_le_pow_left₀ (compactDivisorMass_nonneg _) ha _)
    rw [pow_add (T D A)]
    exact mul_le_mul (hw D A) hb (by positivity) ((norm_nonneg _).trans (hw D A))
  have ht (D A) : 0 ≤ T D A^(c+C) :=
    pow_nonneg (mul_nonneg (compactDivisorMass_nonneg _) (compactDivisorMass_nonneg _)) _
  have hw' : ‖∑ D ∈ R, ∑ A ∈ S, w D A‖ * (n:ℝ)^(2*H+B) ≤
      ((n:ℝ)+1)^H * (qK K:ℝ)^n := by
    refine le_trans ?_ (divisor_shifted_product_moment d a (c+C) hh)
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ R)
      (fun D _ _ => sum_nonneg fun A _ => ht D A))
    refine sum_le_sum fun D _ => ?_
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [sum_mul]
    exact (sum_le_sum (hi D)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun A _ _ => ht D A))
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hpoly : ((n:ℝ)+1)^H ≤ (n:ℝ)^(2*H) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  change ‖∑ D ∈ R, ∑ A ∈ S, w D A‖ * (n:ℝ)^B ≤ (qK K:ℝ)^n
  have hpos : (0:ℝ) < n := by linarith
  apply le_of_mul_le_mul_right _ (pow_pos hpos (2*H))
  rw [mul_assoc,mul_comm ((n:ℝ)^B),←pow_add,mul_comm ((qK K:ℝ)^n)]
  exact hw'.trans (mul_le_mul_of_nonneg_right hpoly (by positivity))

end
end SuperPolyChar2.Part63
