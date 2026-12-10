import SuperPolyChar2.Part44v2FieldGram

/-! # Retained and complete signed moments in the all-field quarter band -/
namespace SuperPolyChar2.Part44v
open Polynomial Finset Filter Char2Chowla.Part27a1
open Part32a Part37k Part39a
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
omit [Fintype K] [CharP K 2] in
theorem field_height_parity {n A B r : ℕ} {h : K[X]} (hh : Part42u.lowOrUpper n A B h)
    (hmod : r%2=(if h.natDegree=A+B+1 then A else A+1)%2) :
    h≠0 ∧ h.natDegree≤n ∧
      ((h.natDegree<A+B ∧ (A+r)%2=1) ∨ (h.Monic ∧ h.natDegree=A+B+1 ∧ (A+r)%2=0)) := by
  rcases hh with ⟨hn,hd,he⟩ | ⟨hm,hd,he⟩
  · rw [ite_eq_right (by omega)] at hmod
    exact ⟨hn,by omega,Or.inl ⟨hd,by omega⟩⟩
  · have hz : h.natDegree=A+B+1 := hd.trans he.symm
    rw [ite_eq_left hz] at hmod
    exact ⟨hm.ne_zero,hd.le,Or.inr ⟨hm,hz,by omega⟩⟩

/-- The target average uses the original slopes and all degree-r prime axes.
Its parity is determined by the moving leading term. -/
def SignedWide (f : K[X]→ℤ) (S : ℕ) : Prop :=
  ∃ C u : ℝ, 0<C ∧ 0<u ∧ ∃ P : ℕ, ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B →
    A+B≤n → n≤A+B+1 → 2000*n≤S*(n-4*B) → n≤20*B →
    ∀ h : K[X], Part42u.lowOrUpper n A B h →
    let p := if h.natDegree=A+B+1 then A else A+1
    let r := Part42f.parityRadius S n p
    let t := max ((A+3)/4) (B+160*r)
    markedGram r t A B f h ≤ C*(n:ℝ)^P*(qK K:ℝ)^(-u*n)

/-- The pointwise input after the common-factor and square-part cutoffs.
Each axis is required to avoid both divisors and the vanishing cross determinant. -/
def RetainedWide (f : K[X]→ℤ) (S : ℕ) : Prop :=
  ∃ C u : ℝ, 0<C ∧ 0<u ∧ ∃ P : ℕ, ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B →
    A+B≤n → n≤A+B+1 → 2000*n≤S*(n-4*B) → n≤20*B →
    ∀ h : K[X], Part42u.lowOrUpper n A B h →
    let p := if h.natDegree=A+B+1 then A else A+1
    let r := Part42f.parityRadius S n p
    let t := max ((A+3)/4) (B+160*r)
    ∀ b c : MonicDegK K B, b≠c → ¬exceptSlope h (n/(2*S)) b.1 → ¬exceptSlope h (n/(2*S)) c.1 →
      ∀ i : Axis K r, ¬i.1∣b.1*c.1 → c.1*axisD i.1 (b.1*h)+b.1*axisD i.1 (c.1*h)≠0 →
        markedPair (A:=A) t f h i b c ≤ C*(n:ℝ)^P*(qK K:ℝ)^(-u*n)

end SuperPolyChar2.Part44v
