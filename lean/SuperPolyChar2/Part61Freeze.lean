import SuperPolyChar2.Part51Mobius
import SuperPolyChar2.Part61Capacity

/-!
# Reassembling the frozen square-coordinate slices

The monic modulus E² fixes the residue, and a high quotient block of length
2e fixes the leading coefficients. The remaining m coefficients vary freely.
The uniform estimate on each of these slices has the same normalized saving
on the entire box.
-/

namespace SuperPolyChar2.Part61

open Polynomial Finset Part51Mobius Char2Chowla.Part27a1
open scoped Classical
attribute [local instance] fintypeDegreeLTK
noncomputable section

/-- The support condition in the intrinsic dimension of the live slice. -/
def SliceProfile (q : ℝ) (n m : ℕ) (s : ℝ) : Prop :=
  ∃ (N : ℕ) (b : ℕ → ℕ), N ≤ n + 2 ∧
    (∀ i, b i ≤ graphCapacity N i) ∧
    (∀ i, b i ≠ 0 → m ≤ 2 * (i + 1)) ∧
    |s| ≤ q^m * ∑ i ∈ range (m + 1), (b i : ℝ) * q^(-(i : ℝ)/2)

variable {K : Type*} [Field K] [Fintype K]

/-- One modulus and one high block length work for all origins inside
the square-coordinate box. -/
def FrozenGraph (n L : ℕ) (f : K[X] → ℝ) : Prop :=
  ∃ (E : K[X]) (e m : ℕ), E.Monic ∧ 2500 * E.natDegree ≤ n ∧ 10000 * e ≤ n ∧
    m + 2 * E.natDegree + 2 * e = (L+1)/2 ∧
    ∀ w₀ : K[X], w₀.degree < (↑((L+1)/2) : WithBot ℕ) →
      SliceProfile (qK K) n m (∑ x : degreeLT K m, f (w₀ + E^2 * x.val))

/-- The loss from the two frozen blocks and from the endpoint of the
support interval fits within the available linear margin. -/
theorem frozen_support {n L r e m i : ℕ} (hn : 20000 ≤ n) (hl : 9*n < 25*L)
    (hr : 2500*r ≤ n) (he : 10000*e ≤ n) (hm : m + 2*r + 2*e = (L+1)/2)
    (hi : m ≤ 2*(i+1)) : 89*n ≤ 1000*i := by
  omega

theorem SliceProfile.toGraph {q s : ℝ} {n L r e m : ℕ}
    (hp : SliceProfile q n m s) (hn : 20000 ≤ n) (hl : 9*n < 25*L)
    (hr : 2500*r ≤ n) (he : 10000*e ≤ n) (hm : m + 2*r + 2*e = (L+1)/2) :
    HasGraphProfile q n m s := by
  obtain ⟨N, b, hN, hcap, hs, h⟩ := hp
  exact ⟨N, b, hN, hcap, fun i hb => frozen_support hn hl hr he hm (hs i hb), h⟩

omit [Fintype K] in
/-- The degree of an actual slice origin follows by taking the zero low
block in the inverse of the two successive Euclidean divisions. -/
private theorem origin_degree {R : K[X]} (hR : R.Monic) {lo hi t : ℕ}
    (ht : R.natDegree + ((X^lo : K[X]).natDegree + hi) = t)
    (r : degreeLT K R.natDegree) (b : degreeLT K hi) :
    (r.val + R * (X^lo * b.val)).degree < (t : WithBot ℕ) := by
  have h := mem_degreeLT.mp ((boxFreezeEquiv hR lo hi).symm (r, 0, b)).property
  rw [boxFreezeEquiv_symm_val, ht] at h
  simpa using h

/-- Reassemble the complete square-coordinate sum using exact box sizes. -/
theorem frozen_bound {n L : ℕ} {f : K[X] → ℝ}
    (hq : 4096 ≤ qK K) (hn : 20000 ≤ n) (hl : 9*n < 25*L)
    (hu : L ≤ n) (h : FrozenGraph n L f) :
    |∑ w : degreeLT K ((L+1)/2), f w.val| ≤
      2 * ((n : ℝ)+1) * (qK K : ℝ)^((L+1)/2 : ℕ) * ((qK K : ℝ)^(-(1 : ℝ)/80000))^n := by
  obtain ⟨E, e, m, hE, hr, he, hm, hs⟩ := h
  have hlen : (E^2).natDegree + ((X^m : K[X]).natDegree + 2*e) = (L+1)/2 := by
    rw [hE.natDegree_pow, natDegree_X_pow]
    omega
  have hq' : 4096 ≤ (qK K : ℝ) := by exact_mod_cast hq
  let δ := 2 * ((n : ℝ)+1) * ((qK K : ℝ)^(-(1 : ℝ)/80000))^n
  have live (r : degreeLT K (E^2).natDegree) (b : degreeLT K (2*e)) :
      |∑ x : degreeLT K (X^m : K[X]).natDegree,
          f (r.val + E^2 * (x.val + X^m*b.val))| ≤
      (Fintype.card (degreeLT K (X^m : K[X]).natDegree) : ℝ) * δ := by
    let w₀ := r.val + E^2 * (X^m*b.val)
    have hw : w₀.degree < (↑((L+1)/2) : WithBot ℕ) :=
      origin_degree (hE.pow 2) hlen r b
    have hp := (hs w₀ hw).toGraph hn hl hr he hm
    have bound := graph_budget hq' (show m ≤ n by omega) hp
    have eq (x : K[X]) : r.val + E^2 * (x + X^m*b.val) = w₀ + E^2*x := by
      unfold w₀
      ring
    rw [natDegree_X_pow, card_degreeLTK, Nat.cast_pow]
    simp only [eq]
    apply bound.trans_eq
    unfold δ
    ring
  have total := boxFreeze_average_le (hE.pow 2) m (2*e) f δ live
  rw [hlen, card_degreeLTK, Nat.cast_pow] at total
  apply total.trans_eq
  unfold δ
  ring

end
end SuperPolyChar2.Part61
