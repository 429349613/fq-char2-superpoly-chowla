import SuperPolyChar2.Part48a4LargePrimeVaughan
import SuperPolyChar2.Part48d2PrincipalMark
import SuperPolyChar2.Part48gProductFourier
import SuperPolyChar2.Part48hDegreeAggregation

/-! # Combining the two Fourier contributions at a fixed small modulus -/
namespace SuperPolyChar2.Part48g3

open Filter Finset Polynomial Char2Chowla.Part27a1
open Part47a Part47c Part47e Part47j Part47k Part48a Part48b Part48g Part48h
open scoped Classical Topology

private theorem principal_cap {q : ℝ} (hq : 1≤q) {e l D N : ℕ} (hle : e≤l) :
    (2/(D:ℝ))*(q^e*(q^N*q^(-(13/1000:ℝ)*N))+q^(N-D)) ≤
      (2/(D:ℝ))*(q^l*q^((1-(13/1000:ℝ))*(N:ℝ))+q^(N-D)) := by
  have qp : 0<q := zero_lt_one.trans_le hq
  have norm : q^N*q^(-(13/1000:ℝ)*N)=q^((1-(13/1000:ℝ))*(N:ℝ)) := by
    rw [←Real.rpow_natCast q N,←Real.rpow_add qp]
    congr 1
    ring
  rw [norm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq hle) (Real.rpow_nonneg qp.le _)) le_rfl

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private theorem retag_sum {I : Type*} {i j : Fintype I} {v w : I→ℝ} {C D : ℝ}
    (bound : ∑ x ∈ @univ I i, v x ≤ C) (cap : C=D) (eq : ∀ x,w x=v x) :
    ∑ x ∈ @univ I j, w x ≤ D := by
  cases Subsingleton.elim j i
  rw [←cap]
  exact (sum_le_sum (fun x _=>(eq x).le)).trans bound

private theorem normalized_vaughan {M : K[X]} (hM : M.Monic) (ψ : PolynomialCharacter M)
    {D N : ℕ} (hN : 0<N) (hD : M.natDegree<D) (fit : 2*(D+M.natDegree)≤N)
    (f : K[X]→ℤ) (hf : f=muK ∨ f=lambdaK) :
    (∑ i : PrimeRows K D, (residueUnitCount i.1.1:ℝ)⁻¹ *
      ‖weightedCoeff (productCharacter (primeRow i).2 ψ) f N‖) ≤
      3*((N:ℝ)+1)^3*(qK K:ℝ)^(branchExponent N D) := by
  have H := large_prime_vaughan_bound (N:=N) (D:=D) (m:=M) ψ hM hN hD fit f hf
  apply retag_sum H rfl
  intro i
  exact (div_eq_inv_mul _ _).symm

/-- At each sufficiently large reduced degree the principal and
nonprincipal contributions give the signed progression its fixed-modulus
budget, uniformly in the mark degree, shift, and coprimality mask. -/
theorem combined_prime_bound :
    ∀ᶠ N : ℕ in atTop, ∀ {D l : ℕ} {g m a : K[X]},
      m.Monic → g.Monic → (g*m).natDegree≤l → l<D → 2*(D+(g*m).natDegree)≤N →
      IsCoprime a m →
      (∀ P∈monicIrredFinsetK K D, IsCoprime P (g*m) ∧ IsCoprime a P) →
      ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
        (∑ P ∈ monicIrredFinsetK K D, |(progressionSum N (P*m) a
          (fun F=>if IsCoprime g F then f F else 0):ℝ)|) ≤ fixedModulusCap (qK K) N D l := by
  filter_upwards [Part48d2.principal_mark_character_block (K:=K)] with N H
  intro D l g m a hm hg dd ld fit ha cp f hf
  have dpos : 0<D := by omega
  have bound := H (D:=D) dpos (by omega) (hg.mul hm)
  unfold fixedModulusCap
  apply of_character_bounds hm hg ha (fun P=>(cp P.1 P.2).2)
    (fun P=>(cp P.1 P.2).1.of_mul_right_right) f
  · intro ψ
    exact (bound ψ (fun P=>principalAt P) (fun P=>principalAt_principal P) f hf).trans
      (principal_cap (by exact_mod_cast (Fintype.card_pos : 1≤Fintype.card K)) dd)
  · intro ψ
    have B := normalized_vaughan (M:=g*m) (D:=D) (N:=N) (hg.mul hm) ψ (by omega : 0<N) (lt_of_le_of_lt dd ld) fit f hf
    exact retag_sum B rfl (fun _=>rfl)

end SuperPolyChar2.Part48g3
