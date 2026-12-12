import SuperPolyChar2.Part53GeneralBoxNormalization
import SuperPolyChar2.Part53TwinNormalizationTransfer

/-! # Binary prime-shift transfer from a rational approximation

The two transforms in this file use the normalized Walsh convention. A rational
frequency is an actual Laurent word. The energy on all frequencies supported by
a denominator is evaluated on the ordinary monic residue classes, including
nonunits. Neither the root estimate nor a prime distribution theorem is assumed
in the finite Fourier identities.
-/
namespace SuperPolyChar2.ExtensionTransfer
open Polynomial Finset Char2Chowla.Part27a1
open Part53HayesBinary Part53ArithmeticBoxes Part53BoxParseval
open Part53ActualFrequencyBridge (ratBit upperBit)
open Part53MixedActualAssembly (primeProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
attribute [local instance] fintypeMonicDegK

variable {n : ℕ}

/-- Unnormalized second moment of the sums in the monic residue classes. -/
def congruenceMoment (D : B[X]) (H : Digits n → ℝ) : ℝ :=
  ∑ x, H x * ∑ y, if AdjoinRoot.mk D (monicOf y).val =
    AdjoinRoot.mk D (monicOf x).val then H y else 0

private theorem level_card (n : ℕ) : (Fintype.card (Digits n) : ℝ) = 2^n := by
  simp [Digits, ZMod.card]

private theorem mixed_parseval (f g : Digits n → ℝ) :
    (∑ a, transform f a * transform g a) = (∑ x, f x * g x) / (2:ℝ)^n := by
  have cp := parseval (fun x => f x - g x)
  have fp := parseval f
  have gp := parseval g
  simp only [transform_sub, sub_sq, sum_sub_distrib, sum_add_distrib,
    level_card] at cp fp gp
  simp only [mul_assoc, ← mul_sum, add_div, sub_div, mul_div_assoc] at cp
  linarith only [cp, fp, gp]

private theorem residue_iff (D : B[X]) (x y : Digits n) :
    AdjoinRoot.mk D (monicOf y).val = AdjoinRoot.mk D (monicOf x).val ↔
      boxMap D (Nat.zero_le n) y = boxMap D (Nat.zero_le n) x := by
  rw [← absoluteBox_eq_iff]
  exact ⟨fun e => Prod.ext e (Subsingleton.elim _ _), fun e => congrArg Prod.fst e⟩

private theorem avg_formula {D : B[X]} (hm : D.Monic) (hd : D.natDegree ≤ n)
    (H : Digits n → ℝ) (x : Digits n) :
    average (boxMap D (Nat.zero_le n)).ker H x =
    (∑ y, if AdjoinRoot.mk D (monicOf y).val = AdjoinRoot.mk D (monicOf x).val
      then H y else 0) / (2:ℝ)^(n-D.natDegree) := by
  let _ : DecidablePred (fun a : Digits n => a ∈ (boxMap D (Nat.zero_le n)).ker) :=
    fun a => Classical.propDecidable (a ∈ (boxMap D (Nat.zero_le n)).ker)
  let p := boxMap D (Nat.zero_le n)
  have nk : (Fintype.card p.ker : ℝ) = 2^(n-D.natDegree) := by
    let _ : Fintype (MonicDegK B n) := fintypeMonicDegK B n
    have c := Fintype.card_congr (fibreEquiv D (Nat.zero_le n) x)
    rw [Fintype.card_subtype (fun P : MonicDegK B n =>
      absoluteBox D (Nat.zero_le n) P=absoluteBox D (Nat.zero_le n) (monicOf x))] at c
    let z := absoluteBox D (Nat.zero_le n) (monicOf x)
    have b := Part53ArithmeticBoxCount.absolute_box_card hm (by simpa using hd :
      D.natDegree + 0 ≤ n) (Nat.zero_le n) z.1 z.2
    change Fintype.card p.ker = _ at c
    exact_mod_cast c.trans b
  unfold average
  rw [show (Fintype.card (boxMap D (Nat.zero_le n)).ker : ℝ) = _ from nk, ← sum_filter]
  congr 1
  refine sum_bij (fun v _ => x + (v : Digits n)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v _
    refine mem_filter.mpr ⟨mem_univ _, (residue_iff D x _).mpr ?_⟩
    change p (x+(v : Digits n))=p x
    rw [map_add, show p (v : Digits n) = 0 from v.property, add_zero]
  · exact fun _ _ _ _ e => Subtype.ext (add_left_cancel e)
  · intro y hy
    have e := (residue_iff D x y).mp (mem_filter.mp hy).2
    have h : y-x ∈ p.ker := by
      change p (y-x)=0
      rw [map_sub, show p y = p x from e, sub_self]
    exact ⟨⟨y-x,h⟩, mem_univ _, by change x + (y-x) = y; abel⟩

/-- All Walsh modes which factor through reduction modulo a monic polynomial. -/
def residueModes (n : ℕ) (D : B[X]) := retained (boxMap D (Nat.zero_le n)).ker

theorem rational_retained {D : B[X]} (hm : D.Monic) (a : B[X]) :
    (fun i : Fin n => ratBit D a i.val) ∈ residueModes n D := by
  have h := arithmetic_mode_retained hm (dvd_refl D) (Nat.zero_le n)
    (Nat.zero_le 0) a (0 : Digits 0)
  have z (i : Fin n) : upperBit (0 : Digits 0) i = 0 :=
    Part53ActualFrequencyBridge.upperBit_zero_below _ i (by simp)
  simp only [z, add_zero] at h
  exact h

/-- Orthogonality over unrestricted residues in normalized coordinates. -/
theorem residue_energy {D : B[X]} (hm : D.Monic) (hd : D.natDegree ≤ n)
    (H : Digits n → ℝ) :
    (∑ a ∈ residueModes n D, (transform H a)^2) =
      (2:ℝ)^D.natDegree * congruenceMoment D H / ((2:ℝ)^n)^2 := by
  let K := (boxMap D (Nat.zero_le n)).ker
  have e := mixed_parseval H (average K H)
  simp only [transform_average, mul_ite, mul_zero, ← sq, ← sum_filter] at e
  have hs : (univ.filter (fun a => a ∈ retained K)) = residueModes n D := by
    ext a
    simp [residueModes, K]
  rw [hs] at e
  rw [e]
  unfold K
  simp_rw [avg_formula hm hd, ← mul_div_assoc, ← sum_div]
  change congruenceMoment D H / 2^(n-D.natDegree) / 2^n = _
  have p : (2:ℝ)^(n-D.natDegree) * 2^D.natDegree = 2^n := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  field_simp
  linear_combination -congruenceMoment D H * p

/-- A majorant form of the Hayes approximation. In the binary prime case the
normalized error is 2^(5/4) N^(-1/4) and c D = 1/(n Φ(D)); only the existence
of a rational word is needed, not its uniqueness or its phase. -/
def RationalApproximation (A : Digits n → ℝ) (S : Finset B[X]) (e : ℝ)
    (c : B[X] → ℝ) : Prop :=
  ∀ v, |transform A v| ≤ e ∨ ∃ D ∈ S, ∃ a : B[X],
    v = (fun i : Fin n => ratBit D a i.val) ∧ |transform A v| ≤ e + c D

private theorem mode_bound {A : Digits n → ℝ} {S : Finset B[X]} {e : ℝ}
    {c : B[X] → ℝ} (mono : ∀ D ∈ S, Monic D)
    (ha : RationalApproximation A S e c) (v : Digits n) :
    (transform A v)^2 ≤ 2 * e^2 +
      2 * ∑ D ∈ S, if v ∈ residueModes n D then (c D)^2 else 0 := by
  let u (D : B[X]) : ℝ := if v ∈ residueModes n D then (c D)^2 else 0
  have pos (D : B[X]) (_ : D ∈ S) : 0 ≤ u D := by unfold u; split <;> positivity
  rcases ha v with h | ⟨D,hD,a,eq,h⟩
  · have hs := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h)).mpr h
    rw [sq_abs] at hs
    change _ ≤ 2 * e^2 + 2 * ∑ D ∈ S, u D
    linarith only [hs, sq_nonneg e, sum_nonneg pos]
  · have hs := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h)).mpr h
    rw [sq_abs] at hs
    have hD' : u D = (c D)^2 := ite_eq_left (eq.symm ▸ rational_retained (n:=n) (mono D hD) a)
    have hu := single_le_sum pos hD
    rw [hD'] at hu
    change _ ≤ 2 * e^2 + 2 * ∑ D ∈ S, u D
    linarith only [hs, hu, sq_nonneg (e - c D)]

/-- A finite mean square bound. Each denominator contributes exactly its
congruence moment, with no cardinality loss from distinct numerators. -/
theorem fourier_transfer {A : Digits n → ℝ} {S : Finset B[X]} {e : ℝ}
    {c : B[X] → ℝ} (H : Digits n → ℝ) (mono : ∀ D ∈ S, Monic D)
    (size : ∀ D ∈ S, D.natDegree ≤ n)
    (ha : RationalApproximation A S e c) :
    (∑ h, (correlation A H h)^2) / (2:ℝ)^n ≤
      2 * e^2 * ((∑ x, (H x)^2) / (2:ℝ)^n) +
      2 * ∑ D ∈ S, (c D)^2 * ((2:ℝ)^D.natDegree * congruenceMoment D H / ((2:ℝ)^n)^2) := by
  have p := parseval (correlation A H)
  have q := parseval H
  simp only [transform_correlation,level_card] at p q
  rw [← p, ← q]
  calc
    _ ≤ ∑ v, (2 * e^2 * (transform H v)^2 +
          2 * ∑ D ∈ S, (c D)^2 * (if v ∈ residueModes n D then (transform H v)^2 else 0)) := by
      apply sum_le_sum
      intro v _
      have h := mul_le_mul_of_nonneg_right (mode_bound mono ha v) (sq_nonneg (transform H v))
      rw [mul_pow]
      simpa only [add_mul, mul_assoc, sum_mul, ite_mul, mul_ite, mul_zero, zero_mul] using h
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
      congr 2
      apply sum_congr rfl
      intro D hD
      rw [← mul_sum, ← sum_filter, show (univ.filter (fun a => a ∈ residueModes n D)) =
        residueModes n D by ext; simp, residue_energy (mono D hD) (size D hD)]

open Char2Chowla.Part27b2A
open Part53TwinNormalizationTransfer (twins)

/-- The actual prime-shift sum on the full degree-n monic layer. -/
def shifted (W : B[X] → ℝ) (h : Digits n) : ℝ :=
  ∑ P ∈ monicIrredFinsetK B n, W (P + tail h)

/-- A polynomial weight centered at a multiple of the actual prime indicator. -/
def residual (n : ℕ) (W : B[X] → ℝ) (b : ℝ) (x : Digits n) : ℝ :=
  W (monicOf x).val - b * primeProfile n x

private theorem prime_reindex (v : B[X] → ℝ) :
    (∑ x : Digits n, primeProfile n x * v (monicOf x).val) =
    ∑ P ∈ monicIrredFinsetK B n, v P := by
  let S := univ.filter (fun x : Digits n => Irreducible (monicOf x).val)
  have eq : (∑ x : Digits n, primeProfile n x * v (monicOf x).val) =
      ∑ x ∈ S, v (monicOf x).val := by
    simp only [S, sum_filter, primeProfile, ite_mul, one_mul, zero_mul]
  rw [eq]
  refine sum_bij (fun x _ => (monicOf x).val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    exact mem_monicIrredFinsetK_iff.mpr ⟨(monicOf x).property.1,
      (mem_filter.mp hx).2, (monicOf x).property.2⟩
  · exact fun _ _ _ _ e => (monicEquiv n).injective (Subtype.ext e)
  · intro P hP
    obtain ⟨hm,hi,hd⟩ := mem_monicIrredFinsetK_iff.mp hP
    let Q : MonicDegK B n := ⟨P,hm,hd⟩
    let x := (monicEquiv n).symm Q
    have xp : (monicOf x).val = P := congrArg Subtype.val ((monicEquiv n).apply_symm_apply Q)
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, by rw [xp]; exact hi⟩, xp⟩

theorem correlation_residual (W : B[X] → ℝ) (b : ℝ) (h : Digits n) :
    correlation (primeProfile n) (residual n W b) h =
      (shifted W h - b * twins n h) / (2:ℝ)^n := by
  let v (P : B[X]) := W (P + tail h) - b * (if Irreducible (P + tail h) then 1 else 0)
  have e (x : Digits n) : residual n W b (x+h) = v (monicOf x).val := by
    unfold residual primeProfile v
    rw [monicOf_add]
  unfold correlation
  simp_rw [e]
  rw [prime_reindex, level_card]
  unfold v shifted twins Part53ActualU3Twins.twinShift
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter]
  simp

/-- Finite transfer with separate bounds on the physical second moment
and the unnormalized sums of squares in the residue classes. -/
theorem prime_shift_transfer {S : Finset B[X]} {e b U V : ℝ} {c : B[X] → ℝ}
    (W : B[X] → ℝ) (mono : ∀ D ∈ S, Monic D)
    (size : ∀ D ∈ S, D.natDegree ≤ n)
    (ha : RationalApproximation (primeProfile n) S e c)
    (energy : (∑ x, (residual n W b x)^2) / (2:ℝ)^n ≤ U)
    (moment : ∀ D ∈ S, congruenceMoment D (residual n W b) ≤ V) :
    (∑ h : Digits n, ((shifted W h - b * twins n h) / (2:ℝ)^n)^2) / (2:ℝ)^n ≤
      2 * e^2 * U + 2 * (∑ D ∈ S, (c D)^2 * (2:ℝ)^D.natDegree) * V / ((2:ℝ)^n)^2 := by
  have t := fourier_transfer (residual n W b) mono size ha
  simp_rw [correlation_residual] at t
  refine t.trans (add_le_add (mul_le_mul_of_nonneg_left energy (by positivity)) ?_)
  rw [mul_assoc, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [sum_mul, sum_div]
  apply sum_le_sum
  intro D hD
  rw [mul_assoc ((c D)^2), mul_div_assoc ((c D)^2)]
  gcongr
  exact moment D hD

section Residues
open scoped Ring
variable {R : Type*} [CommMonoidWithZero R] {X : Type*} [Fintype X]

/-- Multiplicative transform with zero extension away from the units. -/
def twisted (r : X → R) (H : X → ℝ) (χ : MulChar R ℂ) : ℂ :=
  ∑ x, (H x : ℂ) * χ (r x)

def nonunitMass (r : X → R) (H : X → ℝ) : ℝ :=
  ∑ x, if IsUnit (r x) then 0 else |H x|

private theorem principal_bound (r : X → R) (H : X → ℝ) (hz : ∑ x, H x = 0) :
    ‖twisted r H 1‖ ≤ nonunitMass r H := by
  let g (x : X) : ℂ := if IsUnit (r x) then 0 else H x
  have v : twisted r H 1 + ∑ x, g x = 0 := by
    unfold twisted
    rw [← sum_add_distrib]
    have z : ∑ x, (H x : ℂ) = 0 := by exact_mod_cast hz
    refine Eq.trans ?_ z
    apply sum_congr rfl
    intro x _
    by_cases hu : IsUnit (r x)
    · simp [g,hu,MulChar.one_apply hu]
    · simp [g,hu,MulChar.map_nonunit _ hu]
  rw [eq_neg_of_add_eq_zero_left v, norm_neg]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  unfold nonunitMass
  apply sum_congr rfl
  intro x _
  simp [g,apply_ite (fun z : ℂ => ‖z‖)]

private theorem nonunit_bound (r : X → R) (H : X → ℝ) {E : ℝ}
    (bad : nonunitMass r H ≤ E) :
    (∑ x, if IsUnit (r x) then 0 else H x * ∑ y, (if r y = r x then H y else 0))
        ≤ E^2 := by
  let w (x : X) : ℝ := if IsUnit (r x) then 0 else |H x|
  have nn (x : X) : 0 ≤ w x := by unfold w; split <;> positivity
  have h : ∑ x, w x ≤ E := bad
  refine le_trans ?_ ((sq_le_sq₀ (sum_nonneg fun x _ => nn x)
    ((sum_nonneg fun x _ => nn x).trans h)).mpr h)
  rw [sq, sum_mul]
  apply sum_le_sum
  intro x _
  by_cases hx : IsUnit (r x)
  · simp [hx,w]
  · rw [ite_eq_right hx, show w x = |H x| from ite_eq_right hx]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum
    intro y _
    by_cases eq : r y = r x
    · simp [eq,hx,w]
    · rw [ite_eq_right eq, abs_zero]
      exact nn y

variable [Fintype R] [Fintype (MulChar R ℂ)]

private theorem char_kernel (a b : R) :
    (∑ χ : MulChar R ℂ, χ⁻¹ a * χ b) =
      if IsUnit a then (if b=a then (Fintype.card (MulChar R ℂ) : ℂ) else 0) else 0 := by
  by_cases hu : IsUnit a
  · have card : (Nat.card Rˣ : ℂ) = Fintype.card (MulChar R ℂ) := by
      have one := Part48f2.orthogonal (1 : R)
      simpa using one.symm
    have eq : a⁻¹ʳ * b = 1 ↔ b=a := by
      constructor
      · intro h
        have m := congrArg (fun v => a*v) h
        simpa [← mul_assoc,Ring.mul_inverse_cancel _ hu] using m
      · rintro rfl
        exact Ring.inverse_mul_cancel _ hu
    simp_rw [MulChar.inv_apply, ← map_mul, Part48f2.orthogonal, card, eq, ite_eq_left hu]
  · simp [hu, MulChar.map_nonunit _ hu]

private theorem unit_identity (r : X → R) (H : X → ℝ) :
    (∑ χ : MulChar R ℂ, twisted r H χ⁻¹ * twisted r H χ) =
    (Fintype.card (MulChar R ℂ) : ℂ) *
      ((∑ x, if IsUnit (r x) then H x * ∑ y, (if r y = r x then H y else 0)
        else 0 : ℝ) : ℂ) := by
  have split (χ : MulChar R ℂ) : twisted r H χ⁻¹ * twisted r H χ =
      ∑ x, ∑ y, ((H x : ℂ) * H y) * (χ⁻¹ (r x) * χ (r y)) := by
    unfold twisted
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    ring
  simp_rw [split]
  rw [sum_comm,Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp_rw [← mul_sum, char_kernel]
  by_cases hx : IsUnit (r x)
  · rw [ite_eq_left hx,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum,mul_sum]
    apply sum_congr rfl
    intro y _
    by_cases hy : r y = r x <;> simp only [ite_eq_left hx,hy,ite_true,
      ite_false,Complex.ofReal_zero,mul_zero]
    ring
  · simp [hx]

private theorem unit_bound (r : X → R) (H : X → ℝ) {T E : ℝ}
    (hz : ∑ x, H x = 0) (bad : nonunitMass r H ≤ E)
    (tw : ∀ χ : MulChar R ℂ, χ ≠ 1 → ‖twisted r H χ‖ ≤ T) :
    (∑ x, if IsUnit (r x) then H x * ∑ y, (if r y = r x then H y else 0)
        else 0) ≤ T^2 + E^2 := by
  have bound (χ : MulChar R ℂ) : ‖twisted r H χ‖ ≤ max T E := by
    by_cases h : χ = 1
    · rw [h]
      exact ((principal_bound r H hz).trans bad).trans (le_max_right _ _)
    · exact (tw χ h).trans (le_max_left _ _)
  have cross (χ : MulChar R ℂ) : ‖twisted r H χ⁻¹ * twisted r H χ‖ ≤ T^2 + E^2 := by
    rw [norm_mul]
    have p := (norm_nonneg _).trans (bound χ)
    refine (mul_le_mul (bound χ⁻¹) (bound χ) (norm_nonneg _) p).trans ?_
    rcases le_total T E with e|e
    · rw [max_eq_right e, ← sq]
      exact le_add_of_nonneg_left (sq_nonneg T)
    · rw [max_eq_left e, ← sq]
      exact le_add_of_nonneg_right (sq_nonneg E)
  have h : ‖∑ χ : MulChar R ℂ, twisted r H χ⁻¹ * twisted r H χ‖ ≤
      ∑ _χ : MulChar R ℂ, (T^2+E^2) :=
    (norm_sum_le _ _).trans (sum_le_sum fun χ _ => cross χ)
  rw [unit_identity, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    sum_const, card_univ, nsmul_eq_mul] at h
  have pos : (0:ℝ) < Fintype.card (MulChar R ℂ) := by exact_mod_cast Fintype.card_pos
  exact (le_abs_self _).trans ((mul_le_mul_iff_right₀ pos).mp h)

/-- Nonunit mass pays once for the missing principal character and once for
all nonunit residue classes combined. -/
theorem collision_bound (r : X → R) (H : X → ℝ) {T E : ℝ}
    (hz : ∑ x, H x = 0) (bad : nonunitMass r H ≤ E)
    (tw : ∀ χ : MulChar R ℂ, χ ≠ 1 → ‖twisted r H χ‖ ≤ T) :
    (∑ x, H x * ∑ y, (if r y = r x then H y else 0)) ≤ T^2 + 2*E^2 := by
  have h := add_le_add (unit_bound r H hz bad tw) (nonunit_bound r H bad)
  rw [← sum_add_distrib, add_assoc, ← two_mul] at h
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro x _
  split <;> simp

end Residues

/-- Actual binary residue of the degree-n monic represented by x. -/
def residue (D : B[X]) (x : Digits n) := AdjoinRoot.mk D (monicOf x).val

theorem congruenceMoment_bound {D : B[X]} (hm : D.Monic) (H : Digits n → ℝ) {T E : ℝ}
    (hz : ∑ x, H x = 0) (bad : nonunitMass (residue D) H ≤ E)
    (tw : ∀ χ : MulChar (AdjoinRoot D) ℂ, χ ≠ 1 → ‖twisted (residue D) H χ‖ ≤ T) :
    congruenceMoment D H ≤ T^2 + 2*E^2 := by
  let _ := Part46l4.residueFintype hm
  let _ := Fintype.ofFinite (MulChar (AdjoinRoot D) ℂ)
  exact collision_bound (residue D) H hz bad tw

open Filter
open scoped Topology

/-- The prime approximation and the two size estimates for its coefficients.
This is where Hayes's estimate (Pollack, Lemma 2.3) would enter. -/
def PrimeInput (n : ℕ) (S : Finset B[X]) (e : ℝ) (c : B[X] → ℝ) (P : ℝ) : Prop :=
  (∀ D ∈ S, Monic D) ∧ (∀ D ∈ S, D.natDegree ≤ n) ∧
  RationalApproximation (primeProfile n) S e c ∧
  e^2 ≤ P * ((2:ℝ)^(-(1/2:ℝ)))^n ∧
  (∑ D ∈ S, (c D)^2 * (2:ℝ)^D.natDegree) ≤ P

/-- A nonprincipal twist estimate. The permitted exponent is 3/4, so a bound
with exponent 1/2 + o(1) for factorization functions suffices. -/
def TwistInput (n : ℕ) (H : Digits n → ℝ) (S : Finset B[X]) (T P : ℝ) : Prop :=
  (∀ D ∈ S, ∀ χ : MulChar (AdjoinRoot D) ℂ, χ ≠ 1 → ‖twisted (residue D) H χ‖ ≤ T) ∧
  T^2 / ((2:ℝ)^n)^2 ≤ P * ((2:ℝ)^(-(1/2:ℝ)))^n

/-- Elementary hypotheses on the centered weight, separated from the two
character sum inputs. -/
def WeightInput (n : ℕ) (H : Digits n → ℝ) (S : Finset B[X]) (u E P : ℝ) : Prop :=
  (∑ x, H x) = 0 ∧
  (∑ x, (H x)^2) / (2:ℝ)^n ≤ P ∧
  (∀ D ∈ S, nonunitMass (residue D) H ≤ E) ∧
  E^2 / ((2:ℝ)^n)^2 ≤ P * ((2:ℝ)^(-(2/u)))^n

/-- All arithmetic hypotheses at a single degree, without an averaged
conclusion among them. -/
def TransferInputs (n : ℕ) (W : B[X] → ℝ) (b u P : ℝ) : Prop :=
  ∃ (S : Finset B[X]) (e : ℝ) (c : B[X] → ℝ) (T E : ℝ),
    PrimeInput n S e c P ∧ TwistInput n (residual n W b) S T P ∧
      WeightInput n (residual n W b) S u E P

/-- Difference of actual shifted and scaled prime-pair counts. -/
def shiftError (n : ℕ) (W : B[X] → ℝ) (b : ℝ) (h : Digits n) : ℝ :=
  (n:ℝ)^2 * ((shifted W h - b * twins n h) / (2:ℝ)^n)

/-- Finite normalized error for the actual prime-shift comparison. -/
theorem transfer_finite {W : B[X] → ℝ} {b u P : ℝ} (hp : 0 ≤ P)
    (data : TransferInputs n W b u P) :
    (∑ h : Digits n, (shiftError n W b h)^2) / (2:ℝ)^n ≤
      4 * (n:ℝ)^4 * P^2 * (((2:ℝ)^(-(1/2:ℝ)))^n + ((2:ℝ)^(-(2/u)))^n) := by
  obtain ⟨S,e,c,T,E,⟨mono,size,ha,ep,cp⟩,⟨tw,tp⟩,⟨hz,en,bad,bp⟩⟩ := data
  have est := prime_shift_transfer W mono size ha en
    (fun D hD => congruenceMoment_bound (mono D hD) _ hz (bad D hD) (tw D hD))
  rw [mul_div_assoc (2 * ∑ D ∈ S, (c D)^2 * (2:ℝ)^D.natDegree),
      add_div, mul_div_assoc (2:ℝ)] at est
  let r := ((2:ℝ)^(-(1/2:ℝ)))^n
  let s := ((2:ℝ)^(-(2/u)))^n
  have h : (∑ h : Digits n, ((shifted W h - b * twins n h) / (2:ℝ)^n)^2) / (2:ℝ)^n ≤
      2 * (P*r) * P + 2 * P * (P*r + 2 * (P*s)) := by
    apply est.trans
    gcongr
  unfold shiftError
  simp_rw [mul_pow, ← mul_sum, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((n:ℝ)^2)^2)).trans ?_
  dsimp only [r,s]
  exact le_of_eq (by ring)

/-- Any fixed polynomial loss can be absorbed strictly inside a geometric
exponent. The statement is uniform in the choices of the arithmetic data. -/
private theorem absorb {η α : ℝ} (h : η < α) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      4 * (n:ℝ)^k * ((2:ℝ)^(-α))^n ≤ ((2:ℝ)^(-η))^n / 2 := by
  let r := (2:ℝ)^(-α) / (2:ℝ)^(-η)
  have hr : 0 ≤ r := by unfold r; positivity
  have hl : r < 1 := (div_lt_one (by positivity)).mpr
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg h))
  have t := tendsto_pow_const_mul_const_pow_of_lt_one k hr hl
  filter_upwards [t.eventually_le_const (show (0:ℝ) < 1/8 by norm_num)] with n hn
  dsimp only [r] at hn
  rw [div_pow, ← mul_div_assoc] at hn
  have b := (div_le_iff₀ (by positivity)).mp hn
  linarith only [b]

theorem transfer_uniform {u η : ℝ} (hη : η < 1/2) (hu : η < 2/u) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : B[X] → ℝ) (b : ℝ),
    TransferInputs n W b u ((n:ℝ)^K) →
    (∑ h : Digits n, (shiftError n W b h)^2) / (2:ℝ)^n ≤ ((2:ℝ)^(-η))^n := by
  filter_upwards [absorb hη (4 + K*2), absorb hu (4 + K*2)] with n hn hs
  intro W b data
  apply (transfer_finite (by positivity) data).trans
  rw [pow_add, pow_mul] at hn hs
  rw [mul_add, mul_assoc (4:ℝ) ((n:ℝ)^4)]
  linarith only [hn, hs]

/-- Exponential mean square decay for an arbitrary sequence of weights. -/
theorem transfer_exponential {u η : ℝ} (hη : η < 1/2) (hu : η < 2/u) (K : ℕ)
    (W : ℕ → B[X] → ℝ) (b : ℕ → ℝ)
    (data : ∀ᶠ n : ℕ in atTop, TransferInputs n (W n) (b n) u ((n:ℝ)^K)) :
    ∀ᶠ n : ℕ in atTop, (∑ h : Digits n, (shiftError n (W n) (b n) h)^2) / (2:ℝ)^n ≤
      ((2:ℝ)^(-η))^n := by
  filter_upwards [transfer_uniform hη hu K, data] with n a d
  exact a (W n) (b n) d

end
end SuperPolyChar2.ExtensionTransfer

#print axioms SuperPolyChar2.ExtensionTransfer.rational_retained
#print axioms SuperPolyChar2.ExtensionTransfer.residue_energy
#print axioms SuperPolyChar2.ExtensionTransfer.fourier_transfer
#print axioms SuperPolyChar2.ExtensionTransfer.correlation_residual
#print axioms SuperPolyChar2.ExtensionTransfer.prime_shift_transfer
#print axioms SuperPolyChar2.ExtensionTransfer.collision_bound
#print axioms SuperPolyChar2.ExtensionTransfer.congruenceMoment_bound
#print axioms SuperPolyChar2.ExtensionTransfer.transfer_finite
#print axioms SuperPolyChar2.ExtensionTransfer.transfer_uniform
#print axioms SuperPolyChar2.ExtensionTransfer.transfer_exponential
