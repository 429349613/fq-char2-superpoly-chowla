import SuperPolyChar2.Part61Nodes
import SuperPolyChar2.Part61Boxes
import SuperPolyChar2.Part61Blocks
import SuperPolyChar2.Part61Multipliers

/-!
# From two critical polynomials to the local geometric input

The input is stated on the actual Möbius sum in one affine coefficient
slice. The two derivative polynomials, their bad-root modulus and the
lengths lost to freezing are specified before applying that input.
-/

namespace SuperPolyChar2.Part61

open Polynomial Finset Filter Part46f Part46h1 Part59 Part60
open Char2Chowla.Part27a1
open scoped Classical Topology
attribute [local instance] fintypeDegreeLTK
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

def pairSign (h Q B C₀ D₀ v : K[X]) : ℝ :=
  monicSign h (C₀ + Q*v) (D₀ + B*v) true

omit [Fintype K] in
theorem pairSign_le (h Q B C₀ D₀ v : K[X]) : |pairSign h Q B C₀ D₀ v| ≤ 1 := by
  have hm (F : K[X]) : |(muK F:ℝ)| ≤ 1 := by exact_mod_cast abs_muK_le_one F
  simp only [pairSign, monicSign, ite_true]
  split
  · rw [abs_mul]
    exact (mul_le_mul (hm _) (hm _) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  · simp

/-- The arithmetic hypotheses on the two fixed complementary factors. -/
structure RowData (h : K[X]) (n j d : ℕ) (Q B C₀ D₀ : K[X]) : Prop where
  window : JointRange n j d
  qmem : Q ∈ monics K (n-d)
  bmem : B ∈ monics K (n-j)
  cop : admissible h Q B
  small : 10000*(rho Q + rho B) ≤ n
  left : C₀.degree < Q.degree
  right : D₀.natDegree ≤ max (B.natDegree - 1) (2 - Q.natDegree)
  eqn : B*C₀ = Q*D₀+h

variable [CharP K 2]

/-- One sign profile on each surviving square-coordinate slice. The
geometric input fixes neither the number of bad rows nor their weights. -/
def RationalProfiles (h : K[X]) : Prop :=
  ∀ ⦃n j d : ℕ⦄ ⦃Q B C₀ D₀ : K[X]⦄, RowData h n j d Q B C₀ D₀ →
    ∀ ⦃L : ℕ⦄, L = j+d-n →
    ∀ u : degreeLT K (L/2), ∀ E : K[X], E.Monic → 2500 * E.natDegree ≤ n →
      Nodes n L Q C₀ u.val E → Nodes n L B D₀ u.val E →
      ∀ m : ℕ, m + 2*E.natDegree + 2*(n/10000) = (L+1)/2 →
      ∀ w₀ : K[X], w₀.degree < ↑((L+1)/2) →
        SliceProfile (qK K) n m (∑ x : degreeLT K m,
          pairSign h Q B C₀ D₀ (X^L + X*u.val^2 + (w₀ + E^2*x.val)^2))

variable {h Q B C₀ D₀ : K[X]} {n j d L : ℕ}

omit [CharP K 2] in
theorem RowData.degrees (r : RowData h n j d Q B C₀ D₀) :
    Q.natDegree ≤ n ∧ B.natDegree ≤ n ∧
    C₀.natDegree ≤ max (Q.natDegree-1) 2 ∧ D₀.natDegree ≤ max (B.natDegree-1) 2 ∧
    C₀.natDegree ≤ n ∧ D₀.natDegree ≤ n := by
  have hq := (mem_monic_layer.mp r.qmem).2
  have hb := (mem_monic_layer.mp r.bmem).2
  have hn := r.window.size
  have hd := r.right
  have hc : C₀.natDegree ≤ Q.natDegree - 1 := by
    by_cases hz : C₀ = 0
    · simp [hz]
    have hlt := natDegree_lt_natDegree hz r.left
    omega
  omega

/-- The arithmetic exclusions give both node conditions, with a single
explicit product modulus usable simultaneously on the two sides. -/
theorem regular_freeze (r : RowData h n j d Q B C₀ D₀) (hL : L = j+d-n)
    (u : degreeLT K (L/2))
    (hu : RegularBox n L Q B (criticalBase Q C₀ L) (criticalBase B D₀ L) u)
    (hg : RationalProfiles h) :
    FrozenGraph n L (fun w => pairSign h Q B C₀ D₀ (X^L + X*u.val^2 + w^2)) := by
  have hmQ := (mem_monic_layer.mp r.qmem).1
  have hmB := (mem_monic_layer.mp r.bmem).1
  let W := criticalBase Q C₀ L + Q*u.val
  let Z := criticalBase B D₀ L + B*u.val
  have a := good_rho hmQ (Nat.succ_pos (n/60000)) hu.2.1
  have b := good_rho hmB (Nat.succ_pos (n/60000)) hu.2.2
  let E := badRootProduct Q W * badRootProduct B Z
  have he : E.Monic := (badRootProduct_monic ..).mul (badRootProduct_monic ..)
  have hb : 2500 * E.natDegree ≤ n := pair_bad_degree r.small a.2 b.2
  have hl := r.window.length.1
  have hn := r.window.size
  have ht : 2 ≤ L/2 - n/10000 := by omega
  let m := (L+1)/2 - 2*E.natDegree - 2*(n/10000)
  have hd : m + 2*E.natDegree + 2*(n/10000) = (L+1)/2 := by unfold m; omega
  have hc := fixedPair_coprime r.cop.2.1 r.cop.2.2 r.eqn
  have h₁ : Nodes n L Q C₀ u.val E :=
    nodes_of_regular hmQ r.degrees.2.2.1 hc.1 ht u hu.1 a.1 (dvd_mul_right ..)
  have h₂ : Nodes n L B D₀ u.val E :=
    nodes_of_regular hmB r.degrees.2.2.2.1 hc.2.1 ht u hu.1 b.1 (dvd_mul_left ..)
  exact ⟨E,n/10000,m,he,hb,by omega,hd,hg r hL u E he hb h₁ h₂ m hd⟩

end
end SuperPolyChar2.Part61
