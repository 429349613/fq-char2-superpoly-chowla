import SuperPolyChar2.Part62Base
import SuperPolyChar2.Part54CStripRectangleSupport
import SuperPolyChar2.Part33aSelberg1DApModQ

/-! # Fourier mass of a monic polynomial layer

Translation removes the leading monomial after taking the absolute
value. Orthogonality on the translated degree box counts the zero
residue with its full multiplicity, including layers longer than the
modulus.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter Part46f Part54CBinaryFourier
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

private theorem inv_monic_as_box {F : Type*} [Field F] [Fintype F] (u : ℕ) (f : F[X] → ℝ) :
    (∑ x ∈ monics F u, f x) = ∑ x : degreeLT F u, f (X ^ u + x.val) := by
  rw [monics, sum_image (fun _ _ _ _ e => Subtype.val_injective e)]
  exact (Fintype.sum_equiv (degreeLTEquivMonicDegK F u) _ _ (fun _ => rfl)).symm

local instance invLowFintype (u : ℕ) : Fintype (degreeLT K u) := fintypeDegreeLTK K u

private theorem inv_zero_residues {M : Pol} (hm : M.Monic) (u : ℕ) :
    ((univ : Finset (degreeLT K u)).filter (fun x => M ∣ x.val)).card ≤
      2^(u-M.natDegree) := by
  have hc : IsCoprime (1 : Pol) M := isCoprime_one_left
  by_cases h : M.natDegree ≤ u
  · have H := Part33a.card_degreeLTK_ap_dvd (C:=0) hm hc h
    simpa only [one_mul,add_zero,show qK K = 2 by simp [qK,K]] using H.le
  · have H := Part33a.card_degreeLTK_ap_dvd_le_one (C:=0) hm hc (le_of_not_ge h)
    simpa only [one_mul,add_zero,Nat.sub_eq_zero_of_le (le_of_not_ge h),pow_zero] using H

private theorem inv_linear_nonneg {M : Pol} (hm : M.Monic)
    (u : ℕ) (k : AdjoinRoot M) :
    0 ≤ ∑ x : degreeLT K u, phaseR (k*AdjoinRoot.mk M x.val) := by
  by_cases h : ∀ x : degreeLT K u, phaseR (k*AdjoinRoot.mk M x.val) = 1
  · simp only [h, sum_const,card_univ,nsmul_eq_mul,mul_one]
    positivity
  obtain ⟨z,hz⟩ := not_forall.mp h
  have he := Equiv.sum_comp (Equiv.addRight z)
    (fun x : degreeLT K u => phaseR (k*AdjoinRoot.mk M x.val))
  change (∑ x : degreeLT K u, phaseR (k*AdjoinRoot.mk M (x+z).val)) = _ at he
  simp only [Submodule.coe_add, map_add, mul_add, phaseR_add hm, ←sum_mul] at he
  have zero : (∑ x : degreeLT K u, phaseR (k*AdjoinRoot.mk M x.val)) *
      (phaseR (k*AdjoinRoot.mk M z.val) - 1) = 0 := by
    rw [mul_sub, he, mul_one, sub_self]
  exact le_of_eq ((mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr hz)).symm

private theorem inv_remove_leading {M : Pol} (hm : M.Monic) (hp : 0 < M.natDegree)
    (u : ℕ) (k : AdjoinRoot M) :
    |∑ x ∈ monics K u, phaseR (k*AdjoinRoot.mk M x)| =
      ∑ x : degreeLT K u, phaseR (k*AdjoinRoot.mk M x.val) := by
  rw [inv_monic_as_box]
  simp only [map_add,mul_add,phaseR_add hm,←mul_sum,abs_mul,
    Part54CStripRectangleSupport.phase_sign hm hp,one_mul]
  exact abs_of_nonneg (inv_linear_nonneg hm u k)

/-- Unnormalized Fourier mass for any degree, including the full box and
the case where the same residue occurs more than once. -/
theorem inverse_fourier_mass {M : Pol} [Fintype (AdjoinRoot M)] (hm : M.Monic)
    (hp : 0 < M.natDegree) (u : ℕ) :
    (∑ k : AdjoinRoot M, |∑ x ∈ monics K u, phaseR (k*AdjoinRoot.mk M x)|) ≤
      (Fintype.card (AdjoinRoot M) : ℝ) * (2:ℝ)^(u-M.natDegree) := by
  simp_rw [inv_remove_leading hm hp]
  rw [sum_comm]
  simp_rw [phaseR_orth hm hp, AdjoinRoot.mk_eq_zero]
  rw [←sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast inv_zero_residues hm u

end
end SuperPolyChar2.Part62
