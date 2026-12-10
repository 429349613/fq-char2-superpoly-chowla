import SuperPolyChar2.Part42q5WideAbsorption
import SuperPolyChar2.Part42pWideGram

/-! # The wide slope range reduces to a single signed arithmetic average -/

namespace SuperPolyChar2.Part42q

open Polynomial Filter Char2Chowla.Part27a1
open SuperPolyChar2.Part40d SuperPolyChar2.Part42p
open scoped Classical Topology

private abbrev F₂ := ZMod 2

theorem binary_height_parity {n A B r : ℕ} {h : F₂[X]} (hh : binaryHeight n A B h)
    (hmod : r%2=(if h.natDegree=A+B+1 then A else A+1)%2) :
    h≠0 ∧ h.natDegree≤n ∧
      ((h.natDegree<A+B ∧ (A+r)%2=1) ∨ (h.natDegree=A+B+1 ∧ (A+r)%2=0)) := by
  rcases hh with ⟨hn,hd,he⟩ | ⟨hm,hd,he⟩
  · rw [ite_eq_right (by omega)] at hmod
    exact ⟨hn,by omega,Or.inl ⟨hd,by omega⟩⟩
  · have hz : h.natDegree=A+B+1 := hd.trans he.symm
    rw [ite_eq_left hz] at hmod
    exact ⟨hm.ne_zero,hd.le,Or.inr ⟨hz,by omega⟩⟩

/-- The target average uses the original slopes and all degree-r prime axes.
Its parity is determined by the moving leading term. -/
def SignedWide (f : F₂[X]→ℤ) (S : ℕ) : Prop :=
  ∃ C u : ℝ, 0<C ∧ 0<u ∧ ∃ P : ℕ, ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B →
    A+B≤n → n≤A+B+1 → 2000*n≤S*(n-4*B) → n≤20*B →
    ∀ h : F₂[X], binaryHeight n A B h →
    let p := if h.natDegree=A+B+1 then A else A+1
    let r := Part42f.parityRadius S n p
    let t := max ((A+3)/4) (B+160*r)
    markedGram r t A B f h ≤ C*(n:ℝ)^P*(2:ℝ)^(-u*n)

theorem wide_branch_of_signed {f : F₂[X]→ℤ} (hf : ∀ z, |f z|≤1) (S : ℕ)
    (hS : 40000≤S) (hraw : SignedWide f S) :
    SquaredBranch f binaryHeight S (fun n B => n≤20*B) := by
  obtain ⟨C,u,hC,hu,P,H⟩ := hraw
  obtain ⟨V,hV,hgram⟩ := wide_gram_bound
  obtain ⟨δ,hδ,Hrate⟩ := wide_moment_eventually (S:=S) (by omega) (show 0<9*V by positivity) hC hu P
  refine ⟨1,δ,one_pos,hδ,0,?_⟩
  filter_upwards [H,Hrate,eventually_ge_atTop (8*S)] with n hh hrate hn A B hB hlo hhi hband hw h hheight α β hα hβ
  let p := if h.natDegree=A+B+1 then A else A+1
  let r := Part42f.parityRadius S n p
  let t := max ((A+3)/4) (B+160*r)
  have h2S : 2*S≤n := by omega
  obtain ⟨hr,hmod,hlin,hsmall,hcut⟩ := Part42f.radius_spec p hS h2S hband
  change n≤2*S*r at hlin
  change r%2=p%2 at hmod
  change 20000*r≤n at hsmall
  change 4*B+1000*r≤n at hcut
  have hmult : (2*S)*4≤(2*S)*r := by rw [show (2*S)*4=8*S by ring];exact hn.trans hlin
  have hr4 : 4≤r := Nat.le_of_mul_le_mul_left hmult (by omega)
  have ht : 1≤t := (show 1≤B+160*r by omega).trans (Nat.le_max_right ..)
  have htn : t≤n := max_le (by omega) (by omega)
  have hdata := binary_height_parity (r:=r) hheight hmod
  have hΓ := hgram p hS h2S hband hhi hlo hw hr4 h hdata.1 hdata.2.1 hdata.2.2 f hf α β hα hβ
  let E := 9*(V*(2:ℝ)^(-(24/(S:ℝ))*n))
  have hraw' := hh A B hB hlo hhi hband hw h hheight
  have hz := hrate r t hr ht (by omega) htn hlin E (markedGram r t A B f h)
    (by dsimp [E];positivity) (by dsimp [E];ring_nf;exact le_refl _) hraw'
  have hp := hΓ.trans hz
  rw [show qK F₂=2 by decide,Nat.cast_ofNat,pow_zero,mul_one,one_mul]
  exact hp.trans (le_add_of_nonneg_left (by positivity))

end SuperPolyChar2.Part42q
