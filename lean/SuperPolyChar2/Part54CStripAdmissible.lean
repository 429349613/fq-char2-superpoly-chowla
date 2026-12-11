import SuperPolyChar2.Part54CBernoulliPolynomial
import SuperPolyChar2.Part54CStripBinaryBox

/-! # Binary strip admissibility and the local quarter cap -/
namespace SuperPolyChar2.Part54CStripAdmissible

open Polynomial Finset Part47e Part48e Char2Chowla.Part27a1
open Part54CStripBinaryBox Part54CBernoulliPolynomial
open Part55SwitchProfile Part55SwitchSieveAssembly
open scoped Classical

theorem prime_totient {p : F[X]} (pm : p.Monic) (pi : Irreducible p) :
    residueUnitCount p = 2^p.natDegree-1 := by
  have E := totient_prime_power pm pi (e:=1) (by decide)
  simpa [qK] using E

theorem degree_one_dvd_shift {p : F[X]} (pm : p.Monic) (hp : p.natDegree=1) :
    p∣shift := by
  have h : p.degree ≤ 1 := by rw [degree_eq_natDegree pm.ne_zero,hp]; simp
  have q := eq_X_add_C_of_degree_le_one h
  have c1 : p.coeff 1=1 := by simpa only [hp] using pm.coeff_natDegree
  rw [c1,C_1,one_mul] at q
  have bit : ∀ x : F, x=0 ∨ x=1 := by decide
  rcases bit (p.coeff 0) with e|e
  · rw [e,C_0,add_zero] at q
    rw [q,shift_factor]
    exact dvd_mul_right _ _
  · rw [e,C_1] at q
    rw [q,shift_factor]
    exact dvd_mul_left _ _

theorem shift_admissible (p : F[X]) (pm : p.Monic) (pi : Irreducible p)
    (u : residueUnitCount p≤1) : p∣shift := by
  have H : 2^p.natDegree-1≤1 := by rwa [←prime_totient pm pi]
  have d : p.natDegree<2 := by
    by_contra! le
    have Q := Nat.pow_le_pow_right (n:=2) (by decide : 0<2) le
    norm_num at Q
    omega
  exact degree_one_dvd_shift pm (by have k := pi.natDegree_pos; omega)

theorem major_residue_quarter {n : ℕ} {p : F[X]} (hp : p∈majorPlaces shift n) :
    0≤residueRecip p ∧ residueRecip p≤1/4 := by
  unfold majorPlaces at hp
  rw [sievePlaces_filter] at hp
  obtain ⟨m,i,_⟩ := mem_allPlaces.mp (mem_filter.mp hp).1
  have d : 2≤p.natDegree := by
    by_contra! le
    exact (mem_filter.mp hp).2.1 (degree_one_dvd_shift m (by have k := i.natDegree_pos; omega))
  have A : (4:ℝ)≤(2:ℝ)^p.natDegree := by
    calc
      (4:ℝ) = 2^2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) d
  unfold residueRecip
  rw [show (qK F:ℝ)=2 by simp [qK]]
  exact ⟨by positivity,by simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<4) A⟩

end SuperPolyChar2.Part54CStripAdmissible

#print axioms SuperPolyChar2.Part54CStripAdmissible.shift_admissible
#print axioms SuperPolyChar2.Part54CStripAdmissible.major_residue_quarter
