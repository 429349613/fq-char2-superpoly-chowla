import SuperPolyChar2.Part42q2SlopeGram
import SuperPolyChar2.Part42q3MomentAbsorption

/-! # Bandwidth gluing for the complete complex bilinear form -/

namespace SuperPolyChar2.Part42q

open Polynomial Filter
open Char2Chowla.Part27a1 SuperPolyChar2.Part40d
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K]

/-- The exact full-space diagonal is isolated before any polynomial losses. -/
def SquaredBranch (f : K[X]→ℤ) (admissible : ℕ → ℕ → ℕ → K[X] → Prop)
    (S : ℕ) (branch : ℕ → ℕ → Prop) : Prop :=
  ∃ C u : ℝ, 0<C ∧ 0<u ∧ ∃ P : ℕ, ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B →
    A+B≤n → n≤A+B+1 → 2000*n≤S*(n-4*B) → branch n B →
    ∀ h : K[X], admissible n A B h → ∀ α β : K[X] → ℂ, (∀ x, ‖α x‖≤1) → (∀ x, ‖β x‖≤1) →
      ‖weightedShift f h A B α β‖^2 ≤ 1/(qK K:ℝ)^B+C*(n:ℝ)^P*(qK K:ℝ)^(-u*n)

/-- A norm-level estimate can be obtained from a squared branch or used
directly after a fixed-slope argument. -/
def NormBranch (f : K[X]→ℤ) (admissible : ℕ → ℕ → ℕ → K[X] → Prop)
    (S : ℕ) (branch : ℕ → ℕ → Prop) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B →
    A+B≤n → n≤A+B+1 → 2000*n≤S*(n-4*B) → branch n B →
    ∀ h : K[X], admissible n A B h → ∀ α β : K[X] → ℂ, (∀ x, ‖α x‖≤1) → (∀ x, ‖β x‖≤1) →
      ‖weightedShift f h A B α β‖ ≤ (qK K:ℝ)^(-(B:ℝ)/2)+(qK K:ℝ)^(-c*n)

theorem squaredBranch_of_offGram {f : K[X]→ℤ} {admissible S branch}
    (hf : ∀ z, |f z|≤1) (H : BranchBound f admissible S branch) : SquaredBranch f admissible S branch := by
  obtain ⟨C,u,hC,hu,P,H⟩ := H
  refine ⟨C,u,hC,hu,P,?_⟩
  filter_upwards [H] with n hh A B hB hlo hhi hS hband h hgood α β hα hβ
  exact (weightedShift_sq_le_offGram f hf h A B α β hα hβ).trans
    (add_le_add_right (hh A B hB hlo hhi hS hband h hgood) _)

theorem normBranch_of_squared {f : K[X]→ℤ} {admissible S branch}
    (H : SquaredBranch f admissible S branch) : NormBranch f admissible S branch := by
  obtain ⟨C,u,hC,hu,P,H⟩ := H
  have hq : 1<(qK K:ℝ) := by exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  refine ⟨u/4,by positivity,?_⟩
  filter_upwards [H,absorb_gram_eventually hq hC (show 2*(u/4)<u by linarith) P]
    with n h₁ h₂ A B hB hlo hhi hS hband h hgood α β hα hβ
  exact h₂ B _ (norm_nonneg _) (h₁ A B hB hlo hhi hS hband h hgood α β hα hβ)

/-- Both witness methods now refer to the identical bilinear kernel on the
complete monic spaces. All thresholds precede the moving shifts and weights. -/
theorem glue_bandwidth {f : K[X]→ℤ} {admissible : ℕ → ℕ → ℕ → K[X] → Prop}
    {ε : ℝ} (hε : 0<ε)
    (hnarrow : ∀ S : ℕ, 40000≤S → NormBranch f admissible S (fun n B => 20*B≤n))
    (hwide : ∀ S : ℕ, 40000≤S → NormBranch f admissible S (fun n B => n≤20*B)) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B → A+B≤n → n≤A+B+1 →
      (B:ℝ)≤(1/4-ε)*n → ∀ h : K[X], admissible n A B h → ∀ α β : K[X]→ℂ,
      (∀ x, ‖α x‖≤1) → (∀ x, ‖β x‖≤1) →
      ‖weightedShift f h A B α β‖ ≤ (qK K:ℝ)^(-(B:ℝ)/2)+(qK K:ℝ)^(-c*n) := by
  obtain ⟨S,hS,hgeom⟩ := schedule_divisor hε
  obtain ⟨c₁,hc₁,H₁⟩ := hnarrow S hS
  obtain ⟨c₂,hc₂,H₂⟩ := hwide S hS
  have hq : 1≤(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  refine ⟨min c₁ c₂,lt_min hc₁ hc₂,?_⟩
  filter_upwards [H₁,H₂] with n h1 h2 A B hB hlo hhi hband h ha α β hα hβ
  have hr {u : ℝ} (hu : min c₁ c₂ ≤ u) : (qK K:ℝ)^(-u*n) ≤ (qK K:ℝ)^(-(min c₁ c₂)*n) :=
    Real.rpow_le_rpow_of_exponent_le hq (mul_le_mul_of_nonneg_right (neg_le_neg hu) (Nat.cast_nonneg n))
  rcases le_total (20*B) n with hbranch | hbranch
  · exact (h1 A B hB hlo hhi (hgeom n B hband) hbranch h ha α β hα hβ).trans
      (add_le_add_right (hr (min_le_left ..)) _)
  · exact (h2 A B hB hlo hhi (hgeom n B hband) hbranch h ha α β hα hβ).trans
      (add_le_add_right (hr (min_le_right ..)) _)

/-- The two admissible height conventions for the binary form. -/
def binaryHeight (n A B : ℕ) (h : (ZMod 2)[X]) : Prop :=
  (h≠0 ∧ h.natDegree<A+B ∧ A+B=n) ∨ (h.Monic ∧ h.natDegree=n ∧ A+B+1=n)

/-- Report the low-shift and monic moving-height endpoints in the
original binary normalization, with a common rate and degree threshold. -/
theorem binary_endpoints_of_branches {ε : ℝ} (hε : 0<ε)
    (hnarrow : ∀ S : ℕ, 40000≤S → NormBranch muK binaryHeight S (fun n B => 20*B≤n))
    (hwide : ∀ S : ℕ, 40000≤S → NormBranch muK binaryHeight S (fun n B => n≤20*B)) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B → (B:ℝ)≤(1/4-ε)*n →
      ∀ α β : (ZMod 2)[X]→ℂ, (∀ x, ‖α x‖≤1) → (∀ x, ‖β x‖≤1) →
      let R := (2:ℝ)^(-(B:ℝ)/2)+(2:ℝ)^(-c*n)
      (A+B=n → ∀ h : (ZMod 2)[X], h≠0 → h.natDegree<A+B → ‖Part39t.complexBilinearMu h A B α β‖ ≤ R) ∧
      (A+B+1=n → ∀ N : MonicDegK (ZMod 2) n, ‖Part39t.complexBilinearMu N.1 A B α β‖ ≤ R) := by
  obtain ⟨c,hc,H⟩ := glue_bandwidth hε hnarrow hwide
  refine ⟨c,hc,?_⟩
  filter_upwards [H] with n hh A B hB hband α β hα hβ R
  constructor
  · intro he h hn hd
    simpa only [binary_bilinear_eq,qK,ZMod.card,Nat.cast_ofNat,R] using
      hh A B hB he.le (by omega) hband h (Or.inl ⟨hn,hd,he⟩) α β hα hβ
  · intro he N
    simpa only [binary_bilinear_eq,qK,ZMod.card,Nat.cast_ofNat,R] using
      hh A B hB (by omega) he.ge hband N.1 (Or.inr ⟨N.2.1,N.2.2,he⟩) α β hα hβ

end SuperPolyChar2.Part42q
