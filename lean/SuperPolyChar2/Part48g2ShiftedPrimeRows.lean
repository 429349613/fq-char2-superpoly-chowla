import SuperPolyChar2.Part48aVaughan
import SuperPolyChar2.Part48b2MultiplicativeLargeSieve
import SuperPolyChar2.Part49c2BonferroniModuli

/-! # Reduction of the actual marked progressions at a fixed small modulus

The common factor of the small modulus and the shift is fixed before the
large prime is summed. Thus the reduced degree, coprimality mask, and
auxiliary character modulus are independent of the large prime.
-/

namespace SuperPolyChar2.Part48g2

open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part29b
open Char2Chowla.Part27b2A Part47a Part47e Part48b
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]

/-- Both arithmetic functions use the same reduced residue. The mask is the
removed gcd for Möbius and the unit polynomial for Liouville. -/
theorem fixed_small_modulus_reduction {d h : K[X]} (hd : d.Monic) (hh : h≠0)
    (f : K[X]→ℤ) (hf : f=muK ∨ f=lambdaK) {D n : ℕ}
    (hn : h.natDegree≤n) (hD : h.natDegree<D) (hdD : d.natDegree<D) :
    ∃ (N : ℕ) (m g a : K[X]), N≤n ∧ n≤N+h.natDegree ∧
      m.Monic ∧ g.Monic ∧ (g*m).natDegree≤d.natDegree ∧ IsCoprime a m ∧
      (∀ P∈monicIrredFinsetK K D, IsCoprime P (g*m) ∧ IsCoprime a P) ∧
      ∀ P : K[X],
        |(progressionSum n (P*d) h f : ℝ)| ≤
          |(progressionSum N (P*m) a (fun F => if IsCoprime g F then f F else 0):ℝ)| := by
  let G := monicGcdK d h
  let m := d /ₘ G
  let a := h /ₘ G
  obtain ⟨gm,mm,de,he,cop⟩ := Part36b2a.coprime_quotient_by_monicGcdK (b:=h) hd
  change G.Monic at gm
  change m.Monic at mm
  change d=G*m at de
  change h=G*a at he
  change IsCoprime m a at cop
  let N := n-G.natDegree
  have dg : G.natDegree≤h.natDegree := natDegree_le_of_dvd ⟨a,he⟩ hh
  have na : a≠0 := by intro z;rw [z,mul_zero] at he;exact hh he
  have da : a.natDegree≤h.natDegree := natDegree_le_of_dvd ⟨G,he.trans (mul_comm ..)⟩ hh
  have dm : m.natDegree≤d.natDegree := natDegree_le_of_dvd ⟨G,de.trans (mul_comm ..)⟩ hd.ne_zero
  have n_eq : G.natDegree+N=n := by dsimp [N];omega
  have cdeg {p M : K[X]} (pi : Irreducible p) (nz : M≠0) (lt : M.natDegree<p.natDegree) :
      IsCoprime p M := pi.coprime_iff_not_dvd.mpr (fun dv => (not_le.mpr lt) (natDegree_le_of_dvd dv nz))
  rcases hf with rfl | rfl
  · refine ⟨N,m,G,a,Nat.sub_le ..,by omega,mm,gm,de ▸ le_rfl,cop.symm,?_,?_⟩
    · intro p hp
      obtain ⟨_,pi,pd⟩ := mem_monicIrredFinsetK_iff.mp hp
      rw [←de]
      exact ⟨cdeg pi hd.ne_zero (by omega),(cdeg pi na (by omega)).symm⟩
    · intro P
      have e := mobius_progression_common_factor gm N (P*m) a
      rw [n_eq,←he,show G*(P*m)=P*d by rw [de];ring] at e
      rw [e,Int.cast_mul,abs_mul]
      apply mul_le_of_le_one_left (abs_nonneg _)
      exact_mod_cast abs_muK_le_one G
  · refine ⟨N,m,1,a,Nat.sub_le ..,by omega,mm,monic_one,by simpa using dm,cop.symm,?_,?_⟩
    · intro p hp
      obtain ⟨_,pi,pd⟩ := mem_monicIrredFinsetK_iff.mp hp
      rw [one_mul]
      exact ⟨cdeg pi mm.ne_zero (by omega),(cdeg pi na (by omega)).symm⟩
    · intro P
      have e := liouville_progression_common_factor gm N (P*m) a
      rw [n_eq,←he,show G*(P*m)=P*d by rw [de];ring] at e
      simp only [isCoprime_one_left,ite_true]
      rw [e,Int.cast_mul,abs_mul]
      apply mul_le_of_le_one_left (abs_nonneg _)
      exact_mod_cast Part34.abs_lamK_le_one G

/-- A common bound for the reduced rows controls the absolute sum over
large prime moduli before the remaining small moduli are summed. -/
theorem reduction_sum {d h : K[X]} (hd : d.Monic) (hh : h≠0)
    (f : K[X]→ℤ) (hf : f=muK ∨ f=lambdaK) {D n : ℕ}
    (hn : h.natDegree≤n) (hD : h.natDegree<D) (hdD : d.natDegree<D) {L : ℝ}
    (bound : ∀ (N : ℕ) (m g a : K[X]), N≤n → n≤N+h.natDegree →
      m.Monic → g.Monic → (g*m).natDegree≤d.natDegree → IsCoprime a m →
      (∀ P∈monicIrredFinsetK K D, IsCoprime P (g*m) ∧ IsCoprime a P) →
      ∑ P ∈ monicIrredFinsetK K D,
        |(progressionSum N (P*m) a (fun F => if IsCoprime g F then f F else 0):ℝ)| ≤ L) :
    ∑ P ∈ monicIrredFinsetK K D, |(progressionSum n (P*d) h f : ℝ)| ≤ L := by
  obtain ⟨N,m,g,a,h₁,h₂,hm,hg,dg,hc,cp,H⟩ :=
    fixed_small_modulus_reduction hd hh f hf hn hD hdD
  exact (sum_le_sum fun p _ => H p).trans (bound N m g a h₁ h₂ hm hg dg hc cp)

end SuperPolyChar2.Part48g2
