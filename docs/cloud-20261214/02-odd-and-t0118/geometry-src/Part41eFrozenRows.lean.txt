import SuperPolyChar2.Part34b1aDilatedSelberg

/-! # Odd-degree Möbius factors on a residue class of the squarefull modulus -/

namespace SuperPolyChar2.Part41e

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A Char2Chowla.Part27a3B Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C SuperPolyChar2.Part34
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The common modulus freezes all repeated-prime factors and the factor at X. -/
noncomputable def freezeMod {k : ℕ} (D : Fin k → K[X]) : K[X] :=
  X^2 * ∏ i, (sqfullPartK (D i))^2

omit [Fintype K] [CharP K 2] in
theorem freeze_degree {k H : ℕ} (D : Fin k → K[X])
    (hD : ∀ i, (sqfullPartK (D i)).natDegree ≤ H) :
    (freezeMod D).natDegree ≤ 2+2*k*H := by
  classical
  have hm (i) : ((sqfullPartK (D i))^2).Monic := (sqfullPartK_monic _).pow _
  rw [freezeMod, natDegree_mul (pow_ne_zero _ X_ne_zero)
    (Polynomial.monic_prod_of_monic _ _ (fun i _ => hm i)).ne_zero,
    natDegree_prod_of_monic _ _ (fun i _ => hm i),natDegree_pow,natDegree_X]
  have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin k)))
    (f := fun i => ((sqfullPartK (D i))^2).natDegree) (g := fun _ => 2*H)
    (fun i _ => by rw [(sqfullPartK_monic (D i)).natDegree_pow]; nlinarith [hD i])
  simp at hsum
  simp only [natDegree_pow, mul_one]
  nlinarith

private theorem split_square_dvd {A B : K[X]} (h : A^2 ∣ B) :
    A ∣ (splitPairK B).1 ∧ A ∣ (splitPairK B).2 := by
  obtain ⟨v,rfl⟩ := h
  change A ∣ split0K (A^2*v) ∧ A ∣ split1K (A^2*v)
  rw [split0K_mul_sq,split1K_mul_sq]
  exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩

/-- The repeated-prime factor remains constant throughout a common residue
class, even when distinct rows share primes. -/
theorem squarefull_factor_on_class {k : ℕ} (D : Fin k → K[X]) (i : Fin k) (U v : K[X]) :
    chiSingleHcanK (D i) 0 (splitPairK (U+freezeMod D*v)) =
    chiSingleHcanK (D i) 0 (splitPairK U) := by
  have hd : (sqfullPartK (D i))^2 ∣ freezeMod D*v :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun j => (sqfullPartK (D j))^2) (mem_univ i)) _) _
  rw [splitPairK_add]
  exact chiSingleHcanK_periodic (dvd_refl _) _ _ (split_square_dvd hd).1 (split_square_dvd hd).2

/-- Pointwise factorization with the actual Möbius function and the actual
simple-prime phases. Only the repeated-prime factor is constant on this class. -/
theorem odd_row_on_class {k d : ℕ} (D : Fin k → K[X]) (i : Fin k) (U v : K[X])
    (hmon : (D i).Monic) (hdeg : (D i).natDegree = d) (hd : 1 ≤ d)
    (hU : (U+freezeMod D*v).natDegree ≤ d) :
    muK ((U+freezeMod D*v)^2+X*(D i)^2) =
      oddInfSignK K d * chiSingleHcanK (D i) 0 (splitPairK U) *
        ∏ P ∈ irredSuppK (sqfreePartK (D i)), chiMultiPK (D i) {0} P (splitPairK (U+freezeMod D*v)) := by
  let V := U+freezeMod D*v
  have h := single_crt_split_of_sign_K (M := D i) (u := 0) hmon (splitPairK V) (oddInfSignK K d)
  simp only [frobNormMapK_splitPairK,add_zero] at h
  have hf := h (fun W hcop hW => muK_frob_single_odd hd hU hmon hdeg hcop hW)
  dsimp only [V] at hf
  rwa [squarefull_factor_on_class] at hf

/-- On an ordinary Frobenius axis, all the squarefull and infinite-place
factors of the actual k-point Möbius product are constant on a residue class.
The remaining factors are precisely the simple local signs for each row. -/
theorem axis_product_on_class {k d : ℕ} (π : K[X]) (G : Fin k → K[X]) (w₀ v : K[X])
    (hπ : Irreducible π) (hπm : π.Monic) (hG : ∀ i, (G i).Monic)
    (hd : 1 ≤ d) (hdeg : ∀ i, (π * G i).natDegree = 2*d+1)
    (hgood : ∀ i, ¬π ∣ SuperPolyChar2.Part32a.axisD π (G i))
    (hw : (π * (w₀ + freezeMod (fun j => SuperPolyChar2.Part32a.axisD π (G j))*v)).natDegree ≤ d) :
    let D := fun j => SuperPolyChar2.Part32a.axisD π (G j)
    let U := fun j => SuperPolyChar2.Part32a.axisE π (G j)+π*w₀
    let R := freezeMod D
    (∏ i, muK (G i + π*(w₀+R*v)^2)) =
      (∏ i, -oddInfSignK K d * chiSingleHcanK (D i) 0 (splitPairK (U i))) *
      ∏ i, ∏ P ∈ irredSuppK (sqfreePartK (D i)),
        chiMultiPK (D i) {0} P (splitPairK (U i + R*(π*v))) := by
  classical
  dsimp only
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  let D := fun j => SuperPolyChar2.Part32a.axisD π (G j)
  let E := SuperPolyChar2.Part32a.axisE π (G i)
  let R := freezeMod D
  have hp := SuperPolyChar2.Part32a.axisD_monic_and_deg_of_odd_prod hπm (hG i) (hdeg i)
  have he : E+π*(w₀+R*v) = (E+π*w₀)+R*(π*v) := by ring
  have hU : ((E+π*w₀)+R*(π*v)).natDegree ≤ d := by
    rw [←he]
    exact (Polynomial.natDegree_add_le ..).trans (max_le hp.2.2 hw)
  have hrow := odd_row_on_class D i (E+π*w₀) (π*v) hp.1 hp.2.1 hd hU
  rw [SuperPolyChar2.Part32a.muK_axis_case1 hπ (hgood i)]
  change -muK ((E+π*(w₀+R*v))^2+X*(D i)^2) = _
  rw [he,hrow]
  ring


end SuperPolyChar2.Part41e
