import SuperPolyChar2.Part62CRTClass
import SuperPolyChar2.Part62CRTOrthogonality
import SuperPolyChar2.Part62CRTReciprocity

/-! # Exact separation of the common congruence and inverse frequencies -/

namespace SuperPolyChar2.Part62
open Polynomial Finset Part46f Part42c
open scoped Classical Topology
noncomputable section

/-- Exact unnormalized count after subtracting the zero frequency.
The same formula applies to a modulus whose degree is at most the
layer degree, when the sum defining the nonzero part is empty. -/
theorem joint_split {N l : ℕ} {D E g X₁ Y : Pol}
    (hg : g.Monic) (hx : X₁.Monic) (hy : Y.Monic) (hD : D.Monic) (_hE : E.Monic)
    (hiD : Irreducible D) (hiE : Irreducible E) (hxy : IsCoprime X₁ Y)
    (hdx : IsCoprime D (g*X₁)) (hey : IsCoprime E (g*Y)) (hj : g ∣ shift*(D+E))
    (hx4 : 4 ≤ X₁.natDegree) (hy4 : 4 ≤ Y.natDegree)
    (hl : l = g.natDegree+X₁.natDegree+Y.natDegree) (hn : l-N+2 ≤ X₁.natDegree) :
    joint N D E (g*X₁) (g*Y) - zPair N D E (g*X₁) (g*Y) =
      (2:ℝ)^N / 2^l * nonzeroPhase N l D E g X₁ Y := by
  have deg : (X₁*(g*Y)).natDegree = l := by
    rw [hx.natDegree_mul (hg.mul hy), hg.natDegree_mul hy]
    omega
  have hp : 0 < (X₁*(g*Y)).natDegree := by omega
  have hq : 0 < (g*Y).natDegree := by rw [hg.natDegree_mul hy]; omega
  have cop : IsCoprime X₁ (Y*D) := hxy.mul_right hdx.of_mul_right_right.symm
  have frequencies :
      (∑ W ∈ (lowBox (l-N)).erase 0,
        phaseSign N l W * primeSign (X₁*(g*Y)) W (crtRep D E g X₁ Y)) =
        nonzeroPhase N l D E g X₁ Y := by
    unfold nonzeroPhase
    apply sum_congr rfl
    intro W hw
    have hh := (crt_mem_frequency.mp hw).2
    have hw' : W.natDegree < X₁.natDegree := by omega
    exact congrArg (phaseSign N l W * ·)
      (crt_representative_sign hx (hg.mul hy) (hy.mul hD) cop hw'
        (crtTop_lt (E:=E) (hg.mul hy) hq) (crtNum_lt (E:=E) hg hy hD hy4))
  rw [joint_class hg hx hy hxy hdx hey hj,
    crt_single_modulus (hx.mul (hg.mul hy)) hp, deg, frequencies,
    crt_zPair hg hx hy hiD hiE hxy hdx hey hj hl]
  ring

theorem nonzeroPhase_empty {N l : ℕ} (hl : l ≤ N) (D E g X₁ Y : Pol) :
    nonzeroPhase N l D E g X₁ Y = 0 := by
  unfold nonzeroPhase
  apply sum_eq_zero
  intro W hw
  have h := (crt_mem_frequency.mp hw).2
  omega

end
end SuperPolyChar2.Part62
