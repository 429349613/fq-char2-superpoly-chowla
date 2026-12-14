import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import SuperPolyChar2.Part63HayesLabelledRay

/-! Euler trace regrouping via actual finite-field points and their
minimal polynomials. This is independent of how a Lang tower counts a
fixed norm class. -/

namespace SuperPolyChar2.Part63
open Polynomial Finset Part53RayEuler Part53RaySeries Char2Chowla.Part27a1
open scoped Classical
noncomputable section

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]

private theorem finite_power_poly_monic (n : ℕ) (hn : n ≠ 0) :
    (X ^ (Nat.card K)^n - X : K[X]).Monic := by
  apply (monic_X (R := K)).pow _ |>.sub_of_left
  have hq : 1 < Nat.card K := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  rw [degree_X, degree_X_pow]
  exact_mod_cast (Nat.one_lt_pow hn hq)

omit [Fintype K] in
private theorem finite_aeval_power_poly {n : ℕ} (hc : Nat.card E = (Nat.card K)^n)
    (x : E) : aeval x (X ^ (Nat.card K)^n - X : K[X]) = 0 := by
  rw [map_sub, map_pow, aeval_X, ← hc, Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]

theorem hayes_finite_minpoly_degree_dvd {n : ℕ} (hn : n ≠ 0)
    (hc : Nat.card E = (Nat.card K)^n) (x : E) :
    (minpoly K x).Monic ∧ Irreducible (minpoly K x) ∧ (minpoly K x).natDegree ∣ n := by
  have hz := finite_aeval_power_poly hc x
  have hi : IsIntegral K x := ⟨_, finite_power_poly_monic n hn, hz⟩
  exact ⟨minpoly.monic hi, minpoly.irreducible hi,
    (minpoly.irreducible hi).natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (minpoly.dvd K x hz)⟩

theorem hayes_finite_root_census {n : ℕ} (hc : Nat.card E = (Nat.card K)^n)
    {P : K[X]} (pm : P.Monic) (pi : Irreducible P) (hd : P.natDegree ∣ n) :
    ((univ : Finset E).filter (fun x => minpoly K x = P)).card = P.natDegree := by
  have H : (P.map (algebraMap K E)) ∣ (X ^ Nat.card E - X : E[X]) := by
    have h := Polynomial.map_dvd (algebraMap K E)
      (pi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd)
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, ← hc] using h
  have he : 1 < Nat.card E := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hsplit : (P.map (algebraMap K E)).Splits :=
    (Polynomial.splits_X_pow_nat_card_sub_X (K := E)).of_dvd
      (X_pow_sub_X_ne_zero he) H
  have hset : (↑((univ : Finset E).filter (fun x => minpoly K x = P)) : Set E) =
      P.rootSet E := by
    ext x
    change x ∈ univ.filter (fun x : E => minpoly K x = P) ↔ x ∈ P.rootSet E
    rw [mem_filter, mem_rootSet_of_ne pi.ne_zero]
    simp only [mem_univ, true_and]
    constructor
    · intro h
      rw [← h]
      exact minpoly.aeval K x
    · intro hx
      exact (minpoly.eq_of_irreducible_of_monic pi hx pm).symm
  let e : ↥((univ : Finset E).filter (fun x => minpoly K x = P)) ≃ P.rootSet E :=
    { toFun := fun x => ⟨x.val, by rw [← hset]; exact x.property⟩
      invFun := fun x => ⟨x.val, by
        change x.val ∈ (↑((univ : Finset E).filter (fun y => minpoly K y = P)) : Set E)
        rw [hset]
        exact x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e]
  exact Polynomial.card_rootSet_eq_natDegree (K := E)
    (PerfectField.separable_of_irreducible pi) hsplit

/-- A generic weight on monics has its Euler trace equal to the sum of
weights of the actual minimal-polynomial powers at extension-field points. -/
theorem hayes_euler_trace_eq_minpoly_power_sum (v : MonicWeight K) {n : ℕ} (hn : n ≠ 0)
    (hc : Nat.card E = (Nat.card K)^n) :
    v.trace n = ∑ x : E, (if hp : (minpoly K x).Monic then
      v.value (minpoly K x) hp else 0)^(n/(minpoly K x).natDegree) := by
  classical
  let T : Finset K[X] := n.divisors.biUnion (monicIrredFinsetK K)
  let w (P : K[X]) : ℂ := (if hp : P.Monic then v.value P hp else 0)^(n/P.natDegree)
  have hmap (x : E) (_hx : x ∈ (univ : Finset E)) : minpoly K x ∈ T := by
    obtain ⟨hm,hi,hd⟩ := hayes_finite_minpoly_degree_dvd hn hc x
    exact mem_biUnion.mpr ⟨_, Nat.mem_divisors.mpr ⟨hd,hn⟩,
      mem_monicIrredFinsetK.mpr ⟨hm,rfl,hi⟩⟩
  have hT (P : K[X]) (hP : P ∈ T) : P.Monic ∧ Irreducible P ∧ P.natDegree ∣ n := by
    obtain ⟨d,hd,hPd⟩ := mem_biUnion.mp hP
    obtain ⟨hm,hdeg,hi⟩ := mem_monicIrredFinsetK.mp hPd
    exact ⟨hm,hi,hdeg ▸ (Nat.mem_divisors.mp hd).1⟩
  have hw : (∑ x : E, w (minpoly K x)) = ∑ P ∈ T, (P.natDegree:ℂ)*w P := by
    rw [← sum_fiberwise_of_maps_to hmap]
    apply sum_congr rfl
    intro P hP
    have hP' := hT P hP
    calc
      _ = ∑ _x ∈ univ.filter (fun x : E => minpoly K x = P), w P := by
        apply sum_congr rfl
        intro x hx
        rw [(mem_filter.mp hx).2]
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, hayes_finite_root_census hc hP'.1 hP'.2.1 hP'.2.2]
  change v.trace n = ∑ x : E, w (minpoly K x)
  rw [hw, MonicWeight.trace]
  have hmaps (P : K[X]) (hP : P ∈ T) : P.natDegree ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨(hT P hP).2.2, hn⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  apply sum_congr rfl
  intro d hd
  have heq : T.filter (fun P => P.natDegree = d) = monicIrredFinsetK K d := by
    ext P
    rw [mem_filter, mem_monicIrredFinsetK]
    constructor
    · rintro ⟨hp,hdeg⟩
      have H := hT P hp
      exact ⟨H.1,hdeg,H.2.1⟩
    · rintro ⟨hm,hdeg,hi⟩
      exact ⟨mem_biUnion.mpr ⟨d,hd,mem_monicIrredFinsetK.mpr ⟨hm,hdeg,hi⟩⟩,hdeg⟩
  rw [heq]
  apply sum_congr rfl
  intro P hp
  have hdeg := (mem_monicIrredFinsetK.mp hp).2.1
  simp only [w, hdeg]

end
end SuperPolyChar2.Part63