import SuperPolyChar2.Part62Base
import SuperPolyChar2.Part52SieveDivision
import SuperPolyChar2.Part55SwitchProfile

/-!
# Residue counts for the conditional sieve

Fix a rough factor B. Each small prime excludes zero from the other
factor A. Above the lower cutoff it also excludes the unique solution of
B A + h = 0. Distinct primes can be prescribed simultaneously up to the
degree of A.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter Part46a Part46f Part46h1 Part46i Part55SwitchProfile
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section

attribute [local instance] fintypeMonicDegK

theorem local_q : qK K = 2 := ZMod.card 2

/-- The optional second residue at the primes in the middle band. -/
def localTag (b : ℕ) (p : Pol) : ℝ := if b ≤ p.natDegree then 1 else 0

def localBad (b : ℕ) (B p A : Pol) : ℝ :=
  localTag b p * (if p ∣ B*A+shift then 1 else 0) + (if p ∣ A then 1 else 0)

def localProb (b : ℕ) (p : Pol) : ℝ :=
  localTag b p * residueRecip p + residueRecip p

private theorem local_monic_sum {F : Type*} [Field F] [Fintype F] (N : ℕ) (f : F[X] → ℝ) :
    (∑ A ∈ monics F N, f A) = ∑ A : MonicDegK F N, f A.val := by
  rw [monics, sum_image (fun _ _ _ _ e => Subtype.val_injective e)]

private theorem local_crt_sum {D E B : Pol} {N : ℕ}
    (hmD : D.Monic) (hmE : E.Monic) (hDE : IsCoprime D E) (hBE : IsCoprime B E)
    (hdeg : (D*E).natDegree ≤ N) :
    (∑ A ∈ monics K N, (if E ∣ B*A+shift then (1:ℝ) else 0) *
      (if D ∣ A then (1:ℝ) else 0)) =
    (2:ℝ)^N * residueRecip (D*E) := by
  obtain ⟨a,_,_,ha⟩ := Part52SieveDivision.inverse_residue (h := -shift) hBE
  obtain ⟨c,hc,_,_⟩ := Part52SieveDivision.inverse_residue (h := a) hDE
  have eq (A : Pol) :
      (if E ∣ B*A+shift then (1:ℝ) else 0) * (if D ∣ A then (1:ℝ) else 0) =
      if D*E ∣ 1*A + -(D*c) then (1:ℝ) else 0 := by
    have ha' : E ∣ B*A + shift ↔ E ∣ A-a := by simpa using ha A
    rw [one_mul, ← sub_eq_add_neg, ← Part52SieveDivision.crt_class hDE hc, ← ha']
    by_cases h : E ∣ B*A+shift <;> simp [h]
  simp_rw [eq]
  rw [local_monic_sum, sum_boole]
  have hc' := Part33a.card_monicDegK_ap_dvd (Q := 1) (C := -(D*c)) (hmD.mul hmE)
    (isCoprime_one_left) hdeg
  rw [hc', residueRecip, local_q, Nat.cast_pow]
  push_cast
  rw [show (2:ℝ)^N = 2^(N-(D*E).natDegree)*2^(D*E).natDegree by
    rw [← pow_add, Nat.sub_add_cancel hdeg], mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

private theorem local_indicator {U : Finset Pol}
    (hp : ∀ p ∈ U, p.Monic ∧ Irreducible p) (A : Pol) :
    (∏ p ∈ U, if p ∣ A then (1:ℝ) else 0) =
      if (∏ p ∈ U, p) ∣ A then (1:ℝ) else 0 := by
  rw [Finset.prod_boole, prod_monic_primes_dvd_iff_K
    (fun p h => (hp p h).1) (fun p h => (hp p h).2.prime)]
  split_ifs <;> rfl

private theorem local_disjoint {U V : Finset Pol}
    (hp : ∀ p ∈ U, p.Monic ∧ Irreducible p) (hV : V ⊆ U) :
    IsCoprime (∏ p ∈ U \ V,p) (∏ p ∈ V,p) := by
  apply IsCoprime.prod_left
  intro p h
  obtain ⟨pm,pi⟩ := hp p (mem_sdiff.mp h).1
  apply IsCoprime.prod_right
  intro q hq
  obtain ⟨qm,qi⟩ := hp q (hV hq)
  apply pi.coprime_iff_not_dvd.mpr
  intro hd
  have he := eq_of_monic_of_associated pm qm ((pi.dvd_irreducible_iff_associated qi).mp hd)
  exact (mem_sdiff.mp h).2 (he.symm ▸ hq)

theorem local_recip_prod {U : Finset Pol} (hm : ∀ p ∈ U, p.Monic) :
    residueRecip (∏ p ∈ U,p) = ∏ p ∈ U,residueRecip p := by
  simp only [residueRecip, natDegree_prod_of_monic U (fun p => p) hm,
    Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]

/-- Each choice of a second residue on V gives one class modulo the
product over U. A zero tag simply removes that choice. -/
private theorem local_choices {U V : Finset Pol} {B : Pol} {N : ℕ}
    (hp : ∀ p ∈ U, p.Monic ∧ Irreducible p) (hV : V ⊆ U)
    (hu : ∀ p ∈ U, IsCoprime B p) (hd : (∏ p ∈ U,p).natDegree ≤ N) (b : ℕ) :
    (∑ A ∈ monics K N,
      (∏ p ∈ V, localTag b p * (if p ∣ B*A+shift then (1:ℝ) else 0)) *
        ∏ p ∈ U \ V, if p ∣ A then (1:ℝ) else 0) =
    (2:ℝ)^N * ((∏ p ∈ V, localTag b p * residueRecip p) *
      ∏ p ∈ U \ V, residueRecip p) := by
  have hs : U \ V ⊆ U := sdiff_subset
  have h₁ := fun p h => hp p (hs h)
  have h₂ := fun p h => hp p (hV h)
  have hD := monic_prod_of_monic (U \ V) (fun p => p) (fun p h => (h₁ p h).1)
  have hE := monic_prod_of_monic V (fun p => p) (fun p h => (h₂ p h).1)
  have hBE : IsCoprime B (∏ p ∈ V,p) := IsCoprime.prod_right fun p h => hu p (hV h)
  have hcnt := local_crt_sum hD hE (local_disjoint hp hV) hBE (N:=N)
    (by rwa [prod_sdiff hV])
  rw [prod_sdiff hV, local_recip_prod (fun p h => (hp p h).1),
    ← prod_sdiff (f:=residueRecip) hV] at hcnt
  simp_rw [prod_mul_distrib, local_indicator h₂, local_indicator h₁, mul_assoc]
  rw [← mul_sum, hcnt]
  ring

/-- Exact joint moments for the bad residue events on a monic layer. -/
theorem local_moment {S N : ℕ} {U : Finset Pol} {B : Pol} (b : ℕ)
    (hU : U ⊆ allPlaces K S) (hu : ∀ p ∈ U, IsCoprime B p)
    (hd : U.card * S ≤ N) :
    (∑ A ∈ monics K N, ∏ p ∈ U, localBad b B p A) =
      (2:ℝ)^N * ∏ p ∈ U, localProb b p := by
  have spec (p : Pol) (h : p ∈ U) := mem_allPlaces.mp (hU h)
  have hp (p : Pol) (h : p ∈ U) := And.intro (spec p h).1 (spec p h).2.1
  have hd' : (∏ p ∈ U,p).natDegree ≤ N := by
    rw [natDegree_prod_of_monic U (fun p => p) (fun p h => (hp p h).1)]
    apply (sum_le_sum fun p h => (spec p h).2.2.le).trans
    rwa [sum_const, smul_eq_mul]
  simp_rw [localBad, localProb, prod_add]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun V h => local_choices hp (mem_powerset.mp h) hu hd' b

end
end SuperPolyChar2.Part62
