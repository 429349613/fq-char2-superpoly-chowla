import Char2Chowla.Part27b2ABinPackAndRankinFq

/-! Finite witness exclusion budget for S68 P2/P3. Filtering the same set
in both the ray witnesses and their reference density removes at most
the degree budget of the forbidden target. -/

namespace SuperPolyChar2.Part63

open Polynomial Finset Char2Chowla.Part27b2A
open scoped Classical

variable {K : Type*} [Field K]

theorem witnessDivisorDegreeBudget (S : Finset K[X]) (h : K[X]) (r : ℕ)
    (hh : h ≠ 0) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ P.natDegree = r) :
    (S.filter (fun P => P ∣ h)).card * r ≤ h.natDegree := by
  classical
  let B := S.filter (fun P => P ∣ h)
  have hb (P : K[X]) (hp : P ∈ B) := hS P (Finset.mem_filter.mp hp).1
  have hd : (∏ P ∈ B, P) ∣ h :=
    (prod_monic_primes_dvd_iff_K (fun P hp => (hb P hp).1)
      (fun P hp => (hb P hp).2.1.prime) h).mpr
      (fun P hp => (Finset.mem_filter.mp hp).2)
  have hs : (∑ P ∈ B, P.natDegree) = B.card * r := by
    calc
      _ = ∑ P ∈ B, r := sum_congr rfl (fun P hp => (hb P hp).2.2)
      _ = _ := by simp
  calc
    B.card * r = (∑ P ∈ B, P.natDegree) := hs.symm
    _ = (∏ P ∈ B, P).natDegree :=
      (natDegree_prod_of_monic B (fun P => P) (fun P hp => (hb P hp).1)).symm
    _ ≤ _ := natDegree_le_of_dvd hd hh

theorem witnessExistsAvoidingTarget (S : Finset K[X]) (h : K[X]) (r : ℕ)
    (hh : h ≠ 0) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ P.natDegree = r)
    (hbig : h.natDegree < S.card * r) : ∃ P ∈ S, ¬ P ∣ h := by
  classical
  by_contra! hnone
  have hf : S.filter (fun P => P ∣ h) = S := filter_eq_self.mpr hnone
  exact (not_le_of_gt hbig) (hf ▸ witnessDivisorDegreeBudget S h r hh hS)

end SuperPolyChar2.Part63