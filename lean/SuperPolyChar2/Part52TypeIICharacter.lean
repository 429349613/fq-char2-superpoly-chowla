import SuperPolyChar2.Part46l4FourierAP
import SuperPolyChar2.Part40dMovingBilinearClosure

/-! # Exact reduced-residue projection in a bilinear prime shift -/
namespace SuperPolyChar2.Part52TypeIICharacter

open Polynomial Finset Part46l4
open scoped Classical
variable {K : Type*} [Field K]
variable {m : K[X]} [Fintype (AdjoinRoot m)] [Fintype (MulChar (AdjoinRoot m) ℂ)]

noncomputable def value (χ : MulChar (AdjoinRoot m) ℂ) (P : K[X]) : ℂ :=
  χ (AdjoinRoot.mk m P)

noncomputable def amplitude {h : K[X]} (hh : IsCoprime (-h) m)
    (χ : MulChar (AdjoinRoot m) ℂ) : ℂ :=
  χ (↑((((unit_mk_iff m (-h)).mpr hh).unit)⁻¹) : AdjoinRoot m) /
    (Nat.card (AdjoinRoot m)ˣ:ℂ)

omit [Fintype (MulChar (AdjoinRoot m) ℂ)] in
theorem value_norm_le (χ : MulChar (AdjoinRoot m) ℂ) (P : K[X]) :
    ‖value χ P‖≤1 := by
  change ‖(liftCharacter m χ).value P‖≤1
  rw [(liftCharacter m χ).norm_eq]
  split <;> norm_num

/-- Congruence against a reduced target separates the two factors
exactly, including factors which are nonunits. -/
theorem indicator_eq {h : K[X]} (hh : IsCoprime (-h) m) (P Q : K[X]) :
    (if m∣P*Q+h then (1:ℂ) else 0) =
      ∑ χ : MulChar (AdjoinRoot m) ℂ, amplitude hh χ * value χ P * value χ Q := by
  let u := ((unit_mk_iff m (-h)).mpr hh).unit
  let N := Nat.card (AdjoinRoot m)ˣ
  have N0 : (N:ℂ)≠0 := by exact_mod_cast (Nat.card_pos (α:=(AdjoinRoot m)ˣ)).ne'
  have H := class_fourier hh (P*Q)
  simp only [sub_neg_eq_add] at H
  have term (χ : MulChar (AdjoinRoot m) ℂ) :
      amplitude hh χ * value χ P * value χ Q =
      (χ (↑(u⁻¹) : AdjoinRoot m) * χ (AdjoinRoot.mk m (P*Q))) / (N:ℂ) := by
    unfold amplitude value
    rw [map_mul,map_mul]
    unfold u N
    ring
  simp_rw [term,←sum_div]
  rw [H]
  split_ifs
  · exact (div_self N0).symm
  · simp

/-- No loss in coefficient mass is caused by the number of
characters of the auxiliary modulus. -/
theorem amplitude_mass {h : K[X]} (hh : IsCoprime (-h) m) :
    (∑ χ : MulChar (AdjoinRoot m) ℂ, ‖amplitude hh χ‖)=1 := by
  let N := Nat.card (AdjoinRoot m)ˣ
  have Np : (0:ℝ)<N := by exact_mod_cast Nat.card_pos (α:=(AdjoinRoot m)ˣ)
  have e (χ : MulChar (AdjoinRoot m) ℂ) : ‖amplitude hh χ‖=1/(N:ℝ) := by
    unfold amplitude
    rw [norm_div,Complex.norm_natCast]
    have hu : ‖χ (↑((((unit_mk_iff m (-h)).mpr hh).unit)⁻¹) : AdjoinRoot m)‖ = 1 :=
      Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity
        ((((unit_mk_iff m (-h)).mpr hh).unit)⁻¹))
    rw [hu]
  simp_rw [e]
  rw [sum_const, card_univ, nsmul_eq_mul]
  have H : Nat.card (MulChar (AdjoinRoot m) ℂ) = N :=
    MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity (AdjoinRoot m) ℂ
  rw [Nat.card_eq_fintype_card] at H
  rw [H, mul_one_div, div_self Np.ne']

open Part39s Char2Chowla.Part27a1 Char2Chowla.Part27b2A

private theorem avg_mul {ι : Type*} [Fintype ι] (a : ℂ) (f : ι→ℂ) :
    complexAvg (fun i => a * f i) = a * complexAvg f := by
  simp only [complexAvg, ←mul_sum, mul_div_assoc]

private theorem avg_sum {ι J : Type*} [Fintype ι] [Fintype J] (f : J→ι→ℂ) :
    complexAvg (fun i => ∑ j, f j i) = ∑ j, complexAvg (f j) := by
  unfold complexAvg
  rw [sum_comm, sum_div]

variable [Fintype K]
attribute [local instance] fintypeMonicDegK

noncomputable def restrictedShift (f : K[X]→ℤ) (h : K[X])
    (A B : ℕ) (α β : K[X]→ℂ) : ℂ :=
  complexAvg (fun a : MonicDegK K A => α a.1 * complexAvg (fun b : MonicDegK K B =>
    β b.1 * ((f (b.1*a.1+h) : ℝ):ℂ) * (if m∣b.1*a.1+h then 1 else 0)))

/-- A single reduced auxiliary congruence costs no constant in the
uniform complex-weight Type II estimate. -/
theorem restrictedShift_le (f : K[X]→ℤ) {h : K[X]} (hh : IsCoprime (-h) m)
    (A B : ℕ) (α β : K[X]→ℂ) (ha : ∀ P, ‖α P‖≤1) (hb : ∀ P, ‖β P‖≤1)
    {t : ℝ} (bound : ∀ α' β' : K[X]→ℂ, (∀ P, ‖α' P‖≤1) → (∀ P, ‖β' P‖≤1) →
      ‖Part40d.weightedShift f h A B α' β'‖ ≤ t) :
    ‖restrictedShift (m:=m) f h A B α β‖ ≤ t := by
  let a' (χ : MulChar (AdjoinRoot m) ℂ) (P : K[X]) := α P * value χ P
  let b' (χ : MulChar (AdjoinRoot m) ℂ) (P : K[X]) := β P * value χ P
  have eq : restrictedShift (m:=m) f h A B α β =
      ∑ χ, amplitude hh χ * Part40d.weightedShift f h A B (a' χ) (b' χ) := by
    unfold restrictedShift Part40d.weightedShift
    simp_rw [←avg_mul, ←avg_sum]
    apply congrArg complexAvg
    funext a
    apply congrArg complexAvg
    funext b
    rw [indicator_eq hh b.1 a.1,mul_sum,mul_sum]
    apply sum_congr rfl
    intro χ _
    unfold a' b'
    ring
  rw [eq]
  calc
    _ ≤ ∑ χ, ‖amplitude hh χ * Part40d.weightedShift f h A B (a' χ) (b' χ)‖ := norm_sum_le _ _
    _ ≤ ∑ χ, ‖amplitude hh χ‖ * t := by
      apply sum_le_sum
      intro χ _
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left (bound _ _ ?_ ?_) (norm_nonneg _)
      · intro P
        rw [show a' χ P=α P*value χ P by rfl,norm_mul]
        simpa only [one_mul] using mul_le_mul (ha P) (value_norm_le χ P) (norm_nonneg _) zero_le_one
      · intro P
        rw [show b' χ P=β P*value χ P by rfl,norm_mul]
        simpa only [one_mul] using mul_le_mul (hb P) (value_norm_le χ P) (norm_nonneg _) zero_le_one
    _ = t := by rw [←sum_mul,amplitude_mass hh,one_mul]

end SuperPolyChar2.Part52TypeIICharacter
#print axioms SuperPolyChar2.Part52TypeIICharacter.indicator_eq
#print axioms SuperPolyChar2.Part52TypeIICharacter.amplitude_mass

#print axioms SuperPolyChar2.Part52TypeIICharacter.restrictedShift_le

