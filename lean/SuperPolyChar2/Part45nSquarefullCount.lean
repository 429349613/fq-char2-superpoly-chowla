import SuperPolyChar2.Part36b1aCompositeApDensities

/-! # A uniform count for monic squarefull polynomials of each degree -/

namespace SuperPolyChar2.Part45n

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open scoped Classical

variable {K : Type*} [Field K]

/-- Separate odd multiplicities by extracting one cube at each such prime. -/
theorem square_cube_representation (F : K[X]) :
    ∃ a b : K[X], a.Monic ∧ b.Monic ∧ sqfullPartK F = a^2*b^3 := by
  classical
  let S := (irredSuppK F).filter (fun p => 2 ≤ multK F p)
  let u (p : K[X]) := (multK F p - 3*(multK F p%2))/2
  let v (p : K[X]) := multK F p%2
  have mon (p : K[X]) (hp : p ∈ S) := monic_of_mem_irredSuppK (Finset.mem_filter.mp hp).1
  refine ⟨∏ p ∈ S, p^(u p), ∏ p ∈ S, p^(v p),
    Polynomial.monic_prod_of_monic _ _ (fun p hp => (mon p hp).pow _),
    Polynomial.monic_prod_of_monic _ _ (fun p hp => (mon p hp).pow _), ?_⟩
  unfold sqfullPartK
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [←pow_mul, ←pow_mul, ←pow_add]
  have h : 2 ≤ multK F p := (Finset.mem_filter.mp hp).2
  congr 1
  dsimp only [u,v]
  omega

variable [Fintype K]
noncomputable local instance layer (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

private noncomputable def products (D k : ℕ) : Finset K[X] :=
  let i := min k (3*k-D)
  (Finset.univ : Finset (MonicDegK K i × MonicDegK K (k-i))).image
    (fun x => x.1.1 ^ 2 * x.2.1 ^ 3)

private theorem card_products (D k : ℕ) : (products (K:=K) D k).card ≤ qK K ^ k := by
  unfold products
  apply Finset.card_image_le.trans
  rw [Finset.card_univ, Fintype.card_prod, card_monicDegK, card_monicDegK, ←pow_add,
    Nat.add_sub_of_le (min_le_left _ _)]

private theorem geometric_count (q m : ℕ) (hq : 2 ≤ q) :
    ∑ k ∈ Finset.range (m+1), q^k ≤ 2*q^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have H := Nat.mul_le_mul_left (q^m) hq
    omega

/-- If 2 deg(a) + 3 deg(b) = D, fixing k = deg(a) + deg(b) determines
both degrees. Thus at most q^k products are charged to each k ≤ D/2. -/
theorem count_square_cube_products (S : Finset K[X]) {D : ℕ}
    (hs : ∀ f ∈ S, f.natDegree = D ∧ ∃ a b : K[X], a.Monic ∧ b.Monic ∧ f = a^2*b^3) :
    S.card ≤ 2*qK K^(D/2) := by
  classical
  have sub : S ⊆ (Finset.range (D/2+1)).biUnion (products (K:=K) D) := by
    intro f hf
    obtain ⟨deg, a, b, ha, hb, eq⟩ := hs f hf
    have HD : 2*a.natDegree+3*b.natDegree=D := by
      rwa [eq, natDegree_mul (ha.pow 2).ne_zero (hb.pow 3).ne_zero, ha.natDegree_pow, hb.natDegree_pow] at deg
    let k := a.natDegree+b.natDegree
    have hk : k < D/2+1 := by dsimp [k]; omega
    let i := min k (3*k-D)
    have hi : a.natDegree=i := by dsimp [i,k]; omega
    have hj : b.natDegree=k-i := by dsimp [k,i]; omega
    apply Finset.mem_biUnion.mpr
    refine ⟨k, Finset.mem_range.mpr hk, ?_⟩
    exact Finset.mem_image.mpr
      ⟨(⟨a,ha,hi⟩,⟨b,hb,hj⟩), Finset.mem_univ _, eq.symm⟩
  exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (fun k _ => card_products (K:=K) D k)).trans
      (geometric_count _ _ (by exact_mod_cast Fintype.one_lt_card))))

/-- A monic polynomial is squarefull when its squarefull part is itself.
The exponent is the integer floor, including odd D and D = 0. -/
theorem squarefull_layer_card (D : ℕ) :
    ((Finset.univ : Finset (MonicDegK K D)).filter (fun F => sqfullPartK F.1 = F.1)).card
      ≤ 2*qK K^(D/2) := by
  classical
  let S := (Finset.univ : Finset (MonicDegK K D)).filter (fun F => sqfullPartK F.1 = F.1)
  let val : MonicDegK K D ↪ K[X] := ⟨Subtype.val, Subtype.val_injective⟩
  have H := count_square_cube_products (D:=D) (S.map val) (fun f hf => by
    obtain ⟨F, hF, rfl⟩ := Finset.mem_map.mp hf
    refine ⟨F.2.2, ?_⟩
    obtain ⟨a,b,ha,hb,eq⟩ := square_cube_representation F.1
    exact ⟨a,b,ha,hb, (Finset.mem_filter.mp hF).2.symm.trans eq⟩)
  simpa only [Finset.card_map] using H

end SuperPolyChar2.Part45n
