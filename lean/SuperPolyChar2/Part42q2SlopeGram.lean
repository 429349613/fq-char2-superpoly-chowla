import SuperPolyChar2.Part42qBilinearRates
import SuperPolyChar2.Part42lAveragedSlopes
import SuperPolyChar2.Part41aInvariant

/-! # Diagonal and averaged off-diagonal of the true shifted bilinear kernel -/

namespace SuperPolyChar2.Part42q

open Polynomial Finset Filter
open Char2Chowla.Part27a1 SuperPolyChar2.Part39a SuperPolyChar2.Part39s SuperPolyChar2.Part40d
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K]

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n

/-- The complete long-variable correlation for an individual pair of slopes. -/
noncomputable def slopeGram (f : K[X] → ℤ) (h : K[X]) (A : ℕ) {B : ℕ} (i j : MonicDegK K B) : ℝ :=
  wAvg (fun a : MonicDegK K A => (f (i.1*a.1+h):ℝ)*(f (j.1*a.1+h):ℝ))

/-- The two short slopes are selected independently; coincident slopes
contribute zero to this off-diagonal average. -/
noncomputable def offGram (f : K[X] → ℤ) (h : K[X]) (A B : ℕ) : ℝ :=
  wAvg (fun i : MonicDegK K B => wAvg (fun j : MonicDegK K B =>
    if i=j then 0 else |slopeGram f h A i j|))

theorem weightedShift_sq_le_offGram (f : K[X] → ℤ) (hf : ∀ z, |f z|≤1)
    (h : K[X]) (A B : ℕ) (α β : K[X] → ℂ) (hα : ∀ x, ‖α x‖≤1) (hβ : ∀ x, ‖β x‖≤1) :
    ‖weightedShift f h A B α β‖^2 ≤ 1/(qK K:ℝ)^B + offGram f h A B := by
  classical
  let _ : Nonempty (MonicDegK K A) := ⟨⟨X^A,monic_X_pow A,natDegree_X_pow A⟩⟩
  let _ : Nonempty (MonicDegK K B) := ⟨⟨X^B,monic_X_pow B,natDegree_X_pow B⟩⟩
  let K₀ (a : MonicDegK K A) (i : MonicDegK K B) := (f (i.1*a.1+h):ℝ)
  let G (i j : MonicDegK K B) := |slopeGram f h A i j|
  have hG (i : MonicDegK K B) : G i i ≤ 1 := by
    have hk (a : MonicDegK K A) : |K₀ a i| ≤ 1 := by dsimp only [K₀];exact_mod_cast hf (i.1*a.1+h)
    have hcard : 0<(Fintype.card (MonicDegK K A):ℝ) := by exact_mod_cast Fintype.card_pos
    change |(∑ a : MonicDegK K A, K₀ a i * K₀ a i) / (Fintype.card (MonicDegK K A):ℝ)| ≤ 1
    rw [abs_div,abs_of_pos hcard,div_le_one hcard]
    calc _ ≤ ∑ a : MonicDegK K A, |K₀ a i*K₀ a i| := abs_sum_le_sum_abs ..
      _ ≤ ∑ _a : MonicDegK K A,(1:ℝ) := sum_le_sum fun a _ => by
        rw [abs_mul]; exact (mul_le_mul (hk a) (hk a) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      _ = _ := by simp
  have hsplit (i j : MonicDegK K B) : G i j ≤
      (if i=j then (1:ℝ) else 0)+(if i=j then 0 else G i j) := by
    by_cases he : i=j
    · subst j; simpa using hG i
    · simp [he]
  have hq : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have hrow (i : MonicDegK K B) : wAvg (G i) ≤ 1/(qK K:ℝ)^B+
      wAvg (fun j : MonicDegK K B => if i=j then 0 else G i j) := by
    apply (Part41a.mean_mono (hsplit i)).trans_eq
    simp [wAvg,sum_add_distrib,add_div,card_monicDegK]
  have ht := Part42l.bilinear_le_mean_gram K₀ (fun a => α a.1) (fun i => β i.1)
    (fun a => hα a.1) (fun i => hβ i.1)
  apply ht.trans ((Part41a.mean_mono hrow).trans_eq ?_)
  unfold offGram
  change wAvg (fun i : MonicDegK K B => 1/(qK K:ℝ)^B + wAvg (fun j => if i=j then 0 else G i j)) = _
  simp only [wAvg,sum_add_distrib,add_div,sum_const,card_univ,nsmul_eq_mul,
    card_monicDegK,Nat.cast_pow]
  rw [mul_div_cancel_left₀ _ (pow_pos hq B).ne']

/-- A branch supplies an estimate for the real, fully averaged off-diagonal.
The normalization permits a power of n in every off-diagonal bound. -/
def BranchBound (f : K[X]→ℤ) (admissible : ℕ → ℕ → ℕ → K[X] → Prop)
    (S : ℕ) (branch : ℕ → ℕ → Prop) : Prop :=
  ∃ C u : ℝ, 0<C ∧ 0<u ∧ ∃ P : ℕ, ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B →
    A+B≤n → n≤A+B+1 → 2000*n≤S*(n-4*B) → branch n B →
    ∀ h : K[X], admissible n A B h → offGram f h A B ≤ C*(n:ℝ)^P*(qK K:ℝ)^(-u*n)

/-- Glues the fixed-slope CRT and averaged-slope large-sieve ranges at
20B=n and restores the exact square root of the diagonal. -/
theorem weightedShift_of_branches (f : K[X] → ℤ) (hf : ∀ z, |f z|≤1)
    (admissible : ℕ → ℕ → ℕ → K[X] → Prop) (ε : ℝ) (hε : 0<ε)
    (hnarrow : ∀ S : ℕ, 40000≤S → BranchBound f admissible S (fun n B => 20*B≤n))
    (hwide : ∀ S : ℕ, 40000≤S → BranchBound f admissible S (fun n B => n≤20*B)) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B → A+B≤n → n≤A+B+1 →
      (B:ℝ)≤(1/4-ε)*n → ∀ h : K[X], admissible n A B h → ∀ α β : K[X]→ℂ,
      (∀ x, ‖α x‖≤1) → (∀ x, ‖β x‖≤1) →
      ‖weightedShift f h A B α β‖ ≤ (qK K:ℝ)^(-(B:ℝ)/2)+(qK K:ℝ)^(-c*n) := by
  obtain ⟨S,hS,hgeom⟩ := schedule_divisor hε
  obtain ⟨C₁,u₁,hC₁,hu₁,P₁,H₁⟩ := hnarrow S hS
  obtain ⟨C₂,u₂,hC₂,hu₂,P₂,H₂⟩ := hwide S hS
  let c := min u₁ u₂/4
  have hc : 0<c := by dsimp only [c];exact div_pos (lt_min hu₁ hu₂) (by norm_num)
  have hq : 1<(qK K:ℝ) := by exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  have h₁ : 2*c<u₁ := by dsimp only [c];linarith only [min_le_left u₁ u₂,hu₁]
  have h₂ : 2*c<u₂ := by dsimp only [c];linarith only [min_le_right u₁ u₂,hu₂]
  refine ⟨c,hc,?_⟩
  filter_upwards [H₁,H₂,absorb_gram_eventually hq hC₁ h₁ P₁,absorb_gram_eventually hq hC₂ h₂ P₂]
    with n h1 h2 h3 h4 A B hB hn₁ hn₂ hband h ha α β hα hβ
  have he := weightedShift_sq_le_offGram f hf h A B α β hα hβ
  have hsg := hgeom n B hband
  rcases le_total (20*B) n with hbranch | hbranch
  · exact h3 B _ (norm_nonneg _) (he.trans (add_le_add_right (h1 A B hB hn₁ hn₂ hsg hbranch h ha) _))
  · exact h4 B _ (norm_nonneg _) (he.trans (add_le_add_right (h2 A B hB hn₁ hn₂ hsg hbranch h ha) _))

end SuperPolyChar2.Part42q
