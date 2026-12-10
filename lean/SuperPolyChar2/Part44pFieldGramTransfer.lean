import SuperPolyChar2.Part44v2FieldGram
import SuperPolyChar2.Part42l2WitnessGram
import SuperPolyChar2.Part40dMovingBilinearClosure
import SuperPolyChar2.Part41kExponentialAbsorption

/-! # A finite Gram bound from actual prime-pair moments over a characteristic-two field -/
namespace SuperPolyChar2.Part44p
open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part39a Part39s Part40d Part44v
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] [CharP F 2]
noncomputable local instance fieldGramMonic (n : ℕ) : Fintype (MonicDegK F n) := fintypeMonicDegK F n


private theorem const_mean {A : Type*} [Fintype A] [Nonempty A] (z : ℝ) :
    wAvg (fun _ : A => z) = z := by
  have hc : (Fintype.card A:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp [wAvg,nsmul_eq_mul,hc]

private theorem pair_error_one {A B r : ℕ} (t : ℕ) (h : F[X]) (π τ : Axis F r)
    (a : MonicDegK F A) :
    primePairError t (fun _ : MonicDegK F B => 1) π.1 τ.1 h a.1 =
      wAvg (fun b : MonicDegK F B => slopeWitness t h π a b * slopeWitness t h τ a b) -
      (primeDensity F t)^2 := by
  let _ : Nonempty (MonicDegK F B) := ⟨⟨X^B,monic_X_pow _,natDegree_X_pow _⟩⟩
  rw [← const_mean (A:=MonicDegK F B) ((primeDensity F t)^2)]
  unfold primePairError slopeWitness
  simp only [one_mul,wAvg,Finset.sum_sub_distrib,sub_div]

/-- The signed term uses the specified arithmetic function and moving shift.
The unsigned input is the two-axis mean square for the same prime witnesses. -/
theorem field_gram_from_moment {A B r t : ℕ} (h : F[X]) (hr : 4 ≤ r)
    (ht : 0 < t) (ha : A ≤ 4*t) (hb : B < t) (sep : 2*r < t) (hrm : r+2*t ≤ A+1)
    (hpar : (h.natDegree < A+B ∧ (A+r)%2=1) ∨ (h.Monic ∧ h.natDegree=A+B+1 ∧ (A+r)%2=0))
    (f : F[X]→ℤ) (hf : ∀ z, |f z|≤1) (α β : F[X]→ℂ) (hα : ∀ a, ‖α a‖≤1) (hβ : ∀ b, ‖β b‖≤1)
    {E : ℝ} (hE : 0 ≤ E)
    (hpair_raw : ∀ i j : Axis F r, i ≠ j →
      wAvg (fun x : MonicDegK F A => (primePairError t (fun _ : MonicDegK F B => 1) i.1 j.1 h x.1)^2) ≤ E) :
    ‖weightedShift f h A B α β‖^2 ≤
      (markedGram r t A B f h+Real.sqrt (4^4/(Iq F r:ℝ)+(E+2*(primeDensity F t)^2*Real.sqrt E))) /
        (primeDensity F t)^2 := by
  classical

  let _ : Nonempty (MonicDegK F A) := ⟨⟨X^A,monic_X_pow _,natDegree_X_pow _⟩⟩
  let _ : Nonempty (MonicDegK F B) := ⟨⟨X^B,monic_X_pow _,natDegree_X_pow _⟩⟩
  have haxis : 2 ≤ Fintype.card (Axis F r) := by
    simpa only [Axis,Fintype.card_coe,Iq] using Part41k.Iq_le_from_degree (K:=F) 2 r hr (by omega)
  let _ : Nontrivial (Axis F r) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : 0<primeDensity F t := by
    have hiq : 1≤Iq F t := Part41k.Iq_le_from_degree 1 t (by omega) (by omega)
    exact div_pos (by exact_mod_cast (show 0<Iq F t by omega)) (pow_pos (by exact_mod_cast (Fintype.card_pos (α:=F))) _)
  have hm (i : Axis F r) : wAvg (fun x : MonicDegK F A =>
      wAvg (slopeWitness (B:=B) t h i x)) = primeDensity F t := by
    exact actual_witness_joint_mean i.2 (by simpa only [Axis,Fintype.card_coe,Iq] using (show 1<Fintype.card (Axis F r) by omega)) sep hb hrm
  have hpt (i : Axis F r) (a : MonicDegK F A) (b : MonicDegK F B) :
      |slopeWitness t h i a b|≤4 := by
    have di := mem_monicIrredFinsetK_iff.mp i.2
    have v := actual_witness_le_four di.1 di.2.2 ht ha hb.le (by omega) a b hpar
    exact (abs_of_nonneg v.1).le.trans v.2
  have hpair (i j : Axis F r) (hne : i≠j) :
      wAvg (fun a : MonicDegK F A => (wAvg (fun b : MonicDegK F B =>
        slopeWitness t h i a b * slopeWitness t h j a b) - (primeDensity F t)^2)^2) ≤ E := by
    simpa only [pair_error_one] using hpair_raw i j hne
  have he := Part42l.complex_slope_witness_transfer (slopeWitness t h) (kernel f h)
    (fun x b => by dsimp [kernel];exact_mod_cast hf (b.1*x.1+h))
    (fun x => α x.1) (fun b => β b.1) (fun x => hα x.1) (fun b => hβ b.1) hpos
    hE (by norm_num : (0:ℝ)≤4) hpt hm hpair
    (le_refl (markedGram r t A B f h))
  simpa only [weightedShift,kernel,Axis,Fintype.card_coe,Iq] using he

end SuperPolyChar2.Part44p
