import SuperPolyChar2.Part43bIrreducibleParity
import Mathlib.RingTheory.PowerSeries.Basic

/-! # Nonrationality of the extracted binary parity layer

The coefficients are binary digits. The coefficientwise reduction of a
multiple of four to the binary field discards this layer.
-/
namespace SuperPolyChar2.Part43b

open Polynomial Char2Chowla.Part27a1
open scoped Classical

/-- A finite-field power series admits a rational expression regular at
the origin if a polynomial with nonzero constant term clears its denominator. -/
def HasBinaryRationalExpression (s : PowerSeries (ZMod 2)) : Prop :=
  ∃ p q : (ZMod 2)[X], q.coeff 0 ≠ 0 ∧ (q : PowerSeries (ZMod 2))*s=p

private theorem denominator_dvd_period {q : (ZMod 2)[X]} (hc : q.coeff 0 ≠ 0) :
    ∃ P : ℕ, 0<P ∧ q ∣ X^P-1 := by
  classical
  have hq : q ≠ 0 := by rintro rfl; simp at hc
  have hmon : q.Monic := by
    have hz := Polynomial.leadingCoeff_ne_zero.mpr hq
    have he : ∀ z : ZMod 2, z=0 ∨ z=1 := by decide
    exact (he q.leadingCoeff).resolve_left hz
  let _ : Fintype (degreeLT (ZMod 2) q.natDegree) := fintypeDegreeLTK (ZMod 2) _
  let R (n : ℕ) : degreeLT (ZMod 2) q.natDegree :=
    ⟨X^n %ₘ q, by
      rw [Polynomial.mem_degreeLT,←Polynomial.degree_eq_natDegree hq]
      exact Polynomial.degree_modByMonic_lt _ hmon⟩
  obtain ⟨a,b,hne,eq⟩ := Finite.exists_ne_map_eq_of_infinite R
  have hex : ∃ i j : ℕ, i<j ∧ R j = R i := by
    rcases lt_or_gt_of_ne hne with hab|hba
    · exact ⟨a,b,hab,eq.symm⟩
    · exact ⟨b,a,hba,eq⟩
  obtain ⟨i,j,hij,hrem⟩ := hex
  refine ⟨j-i,by omega,?_⟩
  have hcop : IsCoprime q (X: (ZMod 2)[X]) :=
    (irreducible_X.coprime_iff_not_dvd.mpr (fun hd => hc (X_dvd_iff.mp hd))).symm
  apply (hcop.pow_right (n := i)).dvd_of_dvd_mul_left
  have hval : X^j %ₘ q = X^i %ₘ q := congrArg Subtype.val hrem
  rw [Polynomial.modByMonic_eq_sub_mul_div,Polynomial.modByMonic_eq_sub_mul_div] at hval
  refine ⟨X^j /ₘ q - X^i /ₘ q,?_⟩
  rw [mul_sub,mul_one,←pow_add,Nat.add_sub_of_le hij.le]
  linear_combination hval

/-- Rationality over the binary field forces eventual periodicity of the
actual coefficients, by finding a period modulo the denominator. -/
theorem eventually_periodic_of_binary_rational {s : PowerSeries (ZMod 2)}
    (hs : HasBinaryRationalExpression s) :
    ∃ N P : ℕ, 0<P ∧ ∀ n≥N, PowerSeries.coeff (n+P) s = PowerSeries.coeff n s := by
  obtain ⟨p,q,hq,he⟩ := hs
  obtain ⟨P,hP,t,ht⟩ := denominator_dvd_period hq
  refine ⟨(t*p).natDegree+1,P,hP,fun n hn => ?_⟩
  have hpoly : ((PowerSeries.X : PowerSeries (ZMod 2))^P-1)*s = ↑(t*p) := by
    calc _ = (↑((X:(ZMod 2)[X])^P-1):PowerSeries (ZMod 2))*s := by simp
         _ = _ := by rw [ht, Polynomial.coe_mul, mul_comm (q : PowerSeries (ZMod 2)),
           mul_assoc,he,Polynomial.coe_mul]
  have h := congrArg (PowerSeries.coeff (R:=ZMod 2) (n+P)) hpoly
  rw [sub_mul,one_mul,map_sub,PowerSeries.coeff_X_pow_mul,Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at h
  exact (sub_eq_zero.mp h).symm

/-- The two consecutive indices associated to the same irreducible count
carry the same binary parity bit. -/
noncomputable def pairedParitySeries : PowerSeries (ZMod 2) :=
  PowerSeries.mk (fun n => (Iq (ZMod 2) ((n-1)/2) : ZMod 2))

theorem pairedParitySeries_nonrational : ¬ HasBinaryRationalExpression pairedParitySeries := by
  intro hs
  obtain ⟨N,P,hP,hper⟩ := eventually_periodic_of_binary_rational hs
  apply paired_parity_not_eventually_periodic
  refine ⟨N,P,hP,fun n hn => ?_⟩
  have he := hper n hn
  simp only [pairedParitySeries,PowerSeries.coeff_mk] at he
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ 2).mp he
  rw [Nat.odd_iff,Nat.odd_iff,hmod]

end SuperPolyChar2.Part43b
