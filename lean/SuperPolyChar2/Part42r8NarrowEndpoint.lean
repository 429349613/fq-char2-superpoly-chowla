import SuperPolyChar2.Part42r7NarrowNormalization
import SuperPolyChar2.Part42r6NarrowSigned
import SuperPolyChar2.Part42r7bPairParameters

/-! # The narrow-band binary Möbius bound for low shifts and upper monic targets -/
namespace SuperPolyChar2.Part42r
open Finset Filter Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part32d SuperPolyChar2.Part37k SuperPolyChar2.Part39a
open SuperPolyChar2.Part39j SuperPolyChar2.Part40d SuperPolyChar2.Part42m SuperPolyChar2.Part42n
open SuperPolyChar2.Part42q
open scoped Classical Topology
noncomputable local instance narrowEndpointMonic (n : ℕ) : Fintype (MonicDegK F n) := fintypeMonicDegK F n

set_option maxHeartbeats 1100000 in
/-- Exponentially small Gram correlations at all retained pairs. -/
theorem narrow_mobius_pairs (S : ℕ) (hS : 40000 ≤ S) : NarrowPairEstimate S := by
  classical
  obtain ⟨u,hu,hrate⟩ := narrow_error_eventually S hS
  refine ⟨u,hu,?_⟩
  filter_upwards [hrate] with n hrate A B r d m hB hsum hsum' hshort hlarge hsmall hlin hsplit h h₀ dh hcase b c hne hgb hgc
  let bs : Fin 2 → MonicDegK F B := ![b,c]
  have hkeep (i) : ¬exceptSlope h r (bs i).1 := by fin_cases i <;> simp [bs,hgb,hgc]
  obtain ⟨v⟩ := exists_retained_pair h bs r hkeep
  have hpar : 2*d ≤ A+r ∧ A+r ≤ 2*d+1 := by rcases hcase with ⟨ho,_⟩|⟨heq,_⟩ <;> omega
  let N := narrow_parameters hS hB hsum hsum' hshort hlarge hsmall hlin hpar hsplit
  have hn : v.Z.b 0≠v.Z.b 1 := by rw [v.b_eq,v.b_eq];exact fun e => hne (Subtype.ext e)
  have hb (i) : (v.Z.b i).Monic := v.b_eq i ▸ (bs i).2.1
  have db (i) : (v.Z.b i).natDegree=B := v.b_eq i ▸ (bs i).2.2
  have he : 0 ≤ squarefullError F d B r := by unfold squarefullError;positivity
  have hGram := narrow_signed (J:=4*r) (cut:=5*r) N.budget v.Z h v.h_eq h₀ hn hb db hcase
    hsplit N.input_pos N.radius N.axis_proj dh N.marks N.mark_proj N.axes he (fun π hπ i => by
      have hp := mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hπ).1
      exact v.squarefull hp.1 hp.2.1 hp.2.2 hsplit N.input_pos (by have := N.radius;have := N.axis_proj;omega) N.slope_proj hcase i)
    (fun π hπ a hgood p hp hits => by
      have hh := mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hπ).1
      exact narrow_certificate N v hh.1 hh.2.2 hsplit hcase a hgood p hp hits)
  let t := markers m 0
  let prob := (((r+3*B+n:ℕ):ℝ)*((2:ℝ)^t)⁻¹+2*(squarefullError F d B r+((2:ℝ)^r)⁻¹))
  have hprob : prob ≤ 2*(squarefullError F d B r+1/(2:ℝ)^r)+((r:ℝ)+3*B+n)/(2:ℝ)^t := by
    dsimp [prob]
    push_cast
    rw [one_div,div_eq_mul_inv,add_comm]
  have hE := hrate A B r t d hsum hsum' hshort (by omega) (by dsimp [t];have := N.mark_large 0;omega)
    (by omega) hpar.2 hlin prob hprob
  have root_eq : (2:ℝ)^(-(↑(4*r):ℤ))=(2:ℝ)^(-(4:ℝ)*(r:ℝ)) := by
    rw [←Real.rpow_intCast];push_cast;ring_nf
  rw [root_eq] at hGram
  have h' := hGram.trans (by simpa only [prob,t,one_div] using hE)
  simpa only [Fin.prod_univ_two,v.b_eq,bs,Matrix.cons_val_zero,Matrix.cons_val_one] using h'

theorem narrow_mobius_squared (S : ℕ) (hS : 40000 ≤ S) :
    SquaredBranch muK binaryHeight S (fun n B => 20*B ≤ n) :=
  narrow_squared_of_pairs S hS (narrow_mobius_pairs S hS)

theorem narrow_mobius (S : ℕ) (hS : 40000 ≤ S) :
    NormBranch muK binaryHeight S (fun n B => 20*B ≤ n) :=
  normBranch_of_squared (narrow_mobius_squared S hS)

/-- The bound is uniform over all nonzero lower shifts and all monic targets
one degree above the product, with no parameter or row assumptions. -/
theorem narrow_mobius_typeII :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1 ≤ B → 20*B ≤ n →
      ∀ α β : F[X]→ℂ, (∀ a, ‖α a‖ ≤ 1) → (∀ b, ‖β b‖ ≤ 1) →
      let R := (2:ℝ)^(-(B:ℝ)/2)+(2:ℝ)^(-c*n)
      (A+B=n → ∀ h : F[X], h≠0 → h.natDegree < A+B → ‖weightedShift muK h A B α β‖ ≤ R) ∧
      (A+B+1=n → ∀ N : MonicDegK F n, ‖weightedShift muK N.1 A B α β‖ ≤ R) := by
  obtain ⟨c,hc,H⟩ := narrow_mobius 40000 (by decide)
  refine ⟨c,hc,?_⟩
  filter_upwards [H] with n hn A B hB hs α β hα hβ R
  have hfrac : 2000*n ≤ 40000*(n-4*B) := by omega
  constructor
  · intro he h hz hd
    simpa only [show qK F=2 by decide,Nat.cast_ofNat,R] using
      hn A B hB he.le (by omega) hfrac hs h (Or.inl ⟨hz,hd,he⟩) α β hα hβ
  · intro he N
    simpa only [show qK F=2 by decide,Nat.cast_ofNat,R] using
      hn A B hB (by omega) he.ge hfrac hs N.1 (Or.inr ⟨N.2.1,N.2.2,he⟩) α β hα hβ

end SuperPolyChar2.Part42r
