import SuperPolyChar2.Part62Base
import SuperPolyChar2.Part54CStripRectangleSupport
import SuperPolyChar2.Part54CStripHasseCRT

/-! # Raw congruence cells and the binary inverse phase -/

namespace SuperPolyChar2.Part62
open Polynomial Finset Part46f Part54CBinaryFourier
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK

def lowBox (s : ℕ) : Finset Pol :=
  (Finset.univ : Finset (degreeLT K s)).image Subtype.val

def phaseSign (N l : ℕ) (W : Pol) : ℝ :=
  if W.natDegree + 1 + N = l then -1 else 1

def modInv (x M : Pol) : Pol :=
  if hx : IsCoprime x M then Classical.choose hx %ₘ M else 0

def invSign (M C x : Pol) : ℝ :=
  phaseR (AdjoinRoot.mk M (C * modInv x M))

def zPair (N : ℕ) (D E P Q : Pol) : ℝ :=
  if (¬D ∣ P) ∧ (¬E ∣ Q) ∧ gcd P Q ∣ shift*(D+E) then
    (2:ℝ)^N / ((2:ℝ)^P.natDegree * (2:ℝ)^Q.natDegree) *
      (2:ℝ)^(gcd P Q).natDegree
  else 0

def zCell (N i j : ℕ) (D E U V R S : Pol) : ℝ :=
  ∑ B ∈ monics K (i-U.natDegree), ∑ C ∈ monics K (j-R.natDegree),
    zPair N D E (U*V*B) (R*S*C)

def four (m l : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  f m m - f m l - f l m + f l l

def joint (N : ℕ) (D E P Q : Pol) : ℝ :=
  ∑ A ∈ monics K N, if P ∣ D*A+shift ∧ Q ∣ E*A+shift then (1:ℝ) else 0

def crtTop (E Q : Pol) := (shift * modInv E Q) %ₘ Q

def crtNum (D E g Y : Pol) := (shift + crtTop E (g*Y)*D) / g

def nonzeroPhase (N l : ℕ) (D E g X₁ Y : Pol) : ℝ :=
  ∑ W ∈ (lowBox (l-N)).erase 0,
    phaseSign N l W * invSign (Y*D) (W*crtNum D E g Y) X₁

theorem modInv_mk {x M : Pol} (_hm : M.Monic) (hx : IsCoprime x M) :
    AdjoinRoot.mk M x * AdjoinRoot.mk M (modInv x M) = 1 := by
  rw [modInv, dite_eq_left hx]
  obtain ⟨v,hv⟩ := Classical.choose_spec hx
  have e := congrArg (AdjoinRoot.mk M) (modByMonic_add_div (Classical.choose hx) M)
  simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at e
  have f := congrArg (AdjoinRoot.mk M) hv
  simp only [map_one, map_add, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero] at f
  rw [e, mul_comm]
  exact f

end
end SuperPolyChar2.Part62
