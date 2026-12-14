import SuperPolyChar2.Part32aAxisFrobeniusAndXC
import SuperPolyChar2.Part63RatioMultiplicity

/-!
# Arithmetic of the long-axis conductor in characteristic two

Here D = s² Q, M e = D a + h, F = D Z + e, and U = axisD π Z.
We use the actual odd coefficient of π Q F, not a square root chosen in
a quotient ring.  The congruence is valid for every shift and every U.
-/

namespace SuperPolyChar2.Part63
open Polynomial Char2Chowla.Part27a1 SuperPolyChar2.Part32a

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The affine map on the common odd coordinate U. -/
noncomputable def longConductor (π s Q e U : K[X]) : K[X] :=
  s * Q * U + axisD (π * Q) e

/-- Identification with the Frobenius splitting of the actual product. -/
theorem longConductor_eq_axisD (π s Q e Z : K[X]) :
    longConductor π s Q e (axisD π Z) = axisD (π * Q) (s^2 * Q * Z + e) := by
  unfold longConductor
  rw [axisD_add]
  congr 1
  have he : π * Q * (s^2 * Q * Z) =
      (s * Q * axisE π Z)^2 + X * (s * Q * axisD π Z)^2 := by
    linear_combination (s * Q)^2 * axis_frob_identity π Z
  change _ = split1K (π * Q * (s^2 * Q * Z))
  rw [he, split1K_frob]

/-- Congruence (2.1). Neither (s,Q)=1 nor a degree bound on e is needed. -/
theorem longConductor_congr {s Q M e a h : K[X]} (π U : K[X])
    (hlift : M * e = s^2 * Q * a + h) :
    Q ∣ M * (longConductor π s Q e U)^2 - π * derivative Q * h := by
  refine ⟨M * s^2 * Q * U^2 + M * (derivative π * e + π * derivative e) +
    π * derivative Q * s^2 * a, ?_⟩
  unfold longConductor axisD
  rw [CharTwo.add_sq, ← derivative_eq_split1K_sq, derivative_mul, derivative_mul]
  linear_combination (π * derivative Q) * hlift

/-- The resulting conductor is a unit modulo Q. -/
theorem longConductor_coprime {π s Q M e a h : K[X]} (U : K[X])
    (hlift : M * e = s^2 * Q * a + h) (hsq : Squarefree Q)
    (hπ : IsCoprime Q π) (hh : IsCoprime Q h) :
    IsCoprime Q (longConductor π s Q e U) := by
  have hd : IsCoprime Q (derivative Q) := PerfectField.separable_iff_squarefree.mpr hsq
  obtain ⟨w, hw⟩ := longConductor_congr π U hlift
  have hu := ((hπ.mul_right hd).mul_right hh).add_mul_left_right w
  rw [add_comm _ (Q * w), ← sub_eq_iff_eq_add.mp hw] at hu
  rw [sq] at hu
  exact hu.of_mul_right_right.of_mul_right_right

/-- Equal finite ray classes force the same ratio π/M modulo Q. -/
theorem longConductor_ratio {π₀ π s Q M₀ M e₀ e a₀ a h U₀ U : K[X]}
    (hlift₀ : M₀ * e₀ = s^2 * Q * a₀ + h) (hlift : M * e = s^2 * Q * a + h)
    (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hclass : Q ∣ longConductor π s Q e U - longConductor π₀ s Q e₀ U₀) :
    Q ∣ π * M₀ - π₀ * M := by
  have hd : IsCoprime Q (derivative Q) := PerfectField.separable_iff_squarefree.mpr hsq
  apply (hd.mul_right hh).dvd_of_dvd_mul_right
  obtain ⟨b₀, hb₀⟩ := longConductor_congr π₀ U₀ hlift₀
  obtain ⟨b, hb⟩ := longConductor_congr π U hlift
  obtain ⟨z, hz⟩ := hclass
  refine ⟨M * b₀ - M₀ * b +
    M * M₀ * (longConductor π s Q e U + longConductor π₀ s Q e₀ U₀) * z, ?_⟩
  linear_combination M * hb₀ - M₀ * hb +
    M * M₀ * (longConductor π s Q e U + longConductor π₀ s Q e₀ U₀) * hz

/-- A single fixed obstruction to sharing a prime, independent of U. -/
theorem longConductor_shared_dvd {π s Q₀ Q₁ e₀ e₁ U P : K[X]}
    (h₀ : P ∣ longConductor π s Q₀ e₀ U) (h₁ : P ∣ longConductor π s Q₁ e₁ U) :
    P ∣ Q₁ * axisD (π * Q₀) e₀ - Q₀ * axisD (π * Q₁) e₁ := by
  have he : Q₁ * axisD (π * Q₀) e₀ - Q₀ * axisD (π * Q₁) e₁ =
      Q₁ * longConductor π s Q₀ e₀ U - Q₀ * longConductor π s Q₁ e₁ U := by
    unfold longConductor
    ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right h₀ Q₁) (dvd_mul_of_dvd_right h₁ Q₀)

/-- Distinct monic rows of the same degree: no rational-function
differentiation is needed. A zero obstruction would force Q₀ ∣ Q₁. -/
theorem longConductor_offdiag_ne {π s Q₀ Q₁ M e₀ a h : K[X]} {d : ℕ} (e₁ : K[X])
    (hlift : M * e₀ = s^2 * Q₀ * a + h)
    (h₀ : IsMonicOfDegree Q₀ d) (h₁ : IsMonicOfDegree Q₁ d) (hne : Q₀ ≠ Q₁)
    (hsq : Squarefree Q₀) (hπ : IsCoprime Q₀ π) (hh : IsCoprime Q₀ h) :
    Q₁ * axisD (π * Q₀) e₀ - Q₀ * axisD (π * Q₁) e₁ ≠ 0 := by
  have hc : IsCoprime Q₀ (axisD (π * Q₀) e₀) := by
    simpa [longConductor] using longConductor_coprime 0 hlift hsq hπ hh
  intro he
  have hd : Q₀ ∣ Q₁ := hc.dvd_of_dvd_mul_right ⟨_, sub_eq_zero.mp he⟩
  exact hne (eq_of_monic_of_dvd_of_natDegree_le h₀.monic h₁.monic hd
    (le_of_eq (h₁.natDegree_eq.trans h₀.natDegree_eq.symm))).symm

theorem lowConductor_shared_dvd {π s₀ Q₀ s₁ Q₁ a b U P : K[X]}
    (h₀ : P ∣ longConductor π s₀ Q₀ a U) (h₁ : P ∣ longConductor π s₁ Q₁ b U) :
    P ∣ s₁ * Q₁ * axisD (π * Q₀) a + s₀ * Q₀ * axisD (π * Q₁) b := by
  have he : s₁ * Q₁ * axisD (π * Q₀) a + s₀ * Q₀ * axisD (π * Q₁) b =
      s₁ * Q₁ * longConductor π s₀ Q₀ a U - s₀ * Q₀ * longConductor π s₁ Q₁ b U := by
    rw [← CharTwo.sub_eq_add]
    unfold longConductor
    ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right h₀ _) (dvd_mul_of_dvd_right h₁ _)

omit [Fintype K] in
private theorem sq_deriv_factor (A B : K[X]) :
    derivative (A^2 * B) = A^2 * derivative B := by
  rw [derivative_mul, sq A, derivative_mul, mul_comm (derivative A) A,
    add_self_polyK, zero_mul, zero_add]

/-- Low-corner determinant for two *different* slopes. The lift hypothesis
is D a + M b = h, with D=s₁² Q₁ and M=s₀² Q₀. -/
theorem lowConductor_det_sq {s₀ Q₀ s₁ Q₁ a b h : K[X]} (π : K[X])
    (hlift : s₁^2 * Q₁ * a + s₀^2 * Q₀ * b = h) :
    (s₁ * Q₁ * axisD (π * Q₀) a + s₀ * Q₀ * axisD (π * Q₁) b)^2 =
      derivative (π * (Q₀ * Q₁ * h)) := by
  have he : π * (Q₀ * Q₁ * h) =
      (s₁ * Q₁)^2 * (π * Q₀ * a) + (s₀ * Q₀)^2 * (π * Q₁ * b) := by
    rw [← hlift]
    ring
  rw [he, map_add, sq_deriv_factor, sq_deriv_factor, CharTwo.add_sq,
    mul_pow (s₁ * Q₁), mul_pow (s₀ * Q₀)]
  unfold axisD
  rw [← derivative_eq_split1K_sq, ← derivative_eq_split1K_sq]

/-- The low-corner obstruction is nonzero even if h itself is a square.
It suffices that π occurs to order one in π Q₀ Q₁ h. -/
theorem lowConductor_det_ne {π s₀ Q₀ s₁ Q₁ a b h : K[X]}
    (hlift : s₁^2 * Q₁ * a + s₀^2 * Q₀ * b = h)
    (hi : Irreducible π) (hc : IsCoprime π (Q₀ * Q₁ * h)) :
    s₁ * Q₁ * axisD (π * Q₀) a + s₀ * Q₀ * axisD (π * Q₁) b ≠ 0 := by
  have hd : IsCoprime π (derivative π) :=
    PerfectField.separable_iff_squarefree.mpr hi.squarefree
  have hu : IsCoprime π (derivative (π * (Q₀ * Q₁ * h))) := by
    rw [derivative_mul]
    exact (hd.mul_right hc).add_mul_left_right _
  rw [← lowConductor_det_sq π hlift] at hu
  intro he
  rw [he, zero_pow (by decide : 2 ≠ 0)] at hu
  exact hi.not_isUnit (hu.isUnit_of_dvd (dvd_zero π))

omit [CharP K 2] in
private theorem ratioWithQuotient_finite {p₀ M₀ Q : K[X]} (r l : ℕ) (hQ : Q ≠ 0) :
    Finite (RatioWithQuotient p₀ M₀ Q r l) := by
  let _ := fintypeMonicDegK K r
  let _ := fintypeMonicDegK K l
  let code : RatioWithQuotient p₀ M₀ Q r l → MonicDegK K r × MonicDegK K l :=
    fun t => (⟨t.val.1, t.property.1.monic, t.property.1.natDegree_eq⟩,
      ⟨t.val.2.1, t.property.2.1.monic, t.property.2.1.natDegree_eq⟩)
  apply Finite.of_injective code
  intro x y hxy
  have hp : x.val.1 = y.val.1 := congrArg (fun t => t.1.val) hxy
  have hM : x.val.2.1 = y.val.2.1 := congrArg (fun t => t.2.val) hxy
  have hB : x.val.2.2 = y.val.2.2 := by
    apply mul_left_cancel₀ hQ
    rw [← x.property.2.2, ← y.property.2.2, hp, hM]
  exact Subtype.ext (Prod.ext hp (Prod.ext hM hB))

/-- Bessel collision budget in the actual conductor coordinates.
The extra coordinates may be arbitrary functions of the label. -/
theorem longConductor_multiplicity_le {ι : Type*} {s Q h : K[X]} {r l : ℕ}
    (π M e a U : ι → K[X]) (i₀ : ι)
    (hp : ∀ i, IsMonicOfDegree (π i) r) (hm : ∀ i, IsMonicOfDegree (M i) l)
    (hc : IsCoprime (π i₀) (M i₀)) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hlift : ∀ i, M i * e i = s^2 * Q * a i + h)
    (hclass : ∀ i, Q ∣ longConductor (π i) s Q (e i) (U i) -
      longConductor (π i₀) s Q (e i₀) (U i₀))
    (hinj : Function.Injective (fun i => (π i, M i))) :
    Nat.card ι ≤ Fintype.card K ^ (r + l - Q.natDegree) := by
  classical
  have hdet (i : ι) : Q ∣ π i * M i₀ - π i₀ * M i :=
    longConductor_ratio (hlift i₀) (hlift i) hsq hh (hclass i)
  choose w hw using hdet
  let code : ι → RatioWithQuotient (π i₀) (M i₀) Q r l :=
    fun i => ⟨(π i, M i, w i), hp i, hm i, hw i⟩
  have hc₁ : Function.Injective code := by
    intro i j hij
    exact hinj (congrArg (fun t => (t.val.1, t.val.2.1)) hij)
  let _ := ratioWithQuotient_finite (p₀ := π i₀) (M₀ := M i₀) r l hsq.ne_zero
  exact (Nat.card_le_card_of_injective code hc₁).trans
    (ratio_multiplicity_le (hp i₀) (hm i₀) hc hsq.ne_zero)

end SuperPolyChar2.Part63
