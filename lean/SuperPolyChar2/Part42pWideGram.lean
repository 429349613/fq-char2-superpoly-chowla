import SuperPolyChar2.Part40dMovingBilinearClosure
import SuperPolyChar2.Part42iWitnessSize
import SuperPolyChar2.Part42jWideWitnessDecay
import SuperPolyChar2.Part42l2WitnessGram
import SuperPolyChar2.Part41kExponentialAbsorption

/-! # Actual wide-band Gram bound for the two polynomial slope variables -/
namespace SuperPolyChar2.Part42p
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part39a Part39s Part40d Part42g Part42i Part42j
open scoped Classical
noncomputable local instance (n : ℕ) : Fintype (MonicDegK F n) := fintypeMonicDegK F n

abbrev Axis (r : ℕ) := ↥(monicIrredFinsetK F r)

noncomputable def slopeWitness {A B r : ℕ} (t : ℕ) (h : F[X]) (π : Axis r)
    (a : MonicDegK F A) (b : MonicDegK F B) : ℝ :=
  primeWitness t π.1 b.1 h (axisD π.1 a.1)

noncomputable def kernel {A B : ℕ} (f : F[X] → ℤ) (h : F[X])
    (a : MonicDegK F A) (b : MonicDegK F B) : ℝ := f (b.1*a.1+h)

/-- Weighted absolute pair means with all monic slopes and all prime axes. -/
noncomputable def markedGram (r t A B : ℕ) (f : F[X] → ℤ) (h : F[X]) : ℝ :=
  wAvg (fun i : Axis r => wAvg (fun b : MonicDegK F B × MonicDegK F B =>
    |wAvg (fun x : MonicDegK F A => (slopeWitness t h i x b.1*slopeWitness t h i x b.2)*
      (kernel f h x b.1*kernel f h x b.2))|))

private theorem const_mean {A : Type*} [Fintype A] [Nonempty A] (z : ℝ) :
    wAvg (fun _ : A => z) = z := by
  have hc : (Fintype.card A:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp [wAvg,nsmul_eq_mul,hc]

private theorem pair_error_one {A B r : ℕ} (t : ℕ) (h : F[X]) (π τ : Axis r)
    (a : MonicDegK F A) :
    primePairError t (fun _ : MonicDegK F B => 1) π.1 τ.1 h a.1 =
      wAvg (fun b : MonicDegK F B => slopeWitness t h π a b * slopeWitness t h τ a b) -
      (primeDensity t)^2 := by
  let _ : Nonempty (MonicDegK F B) := ⟨⟨X^B,monic_X_pow _,natDegree_X_pow _⟩⟩
  rw [← const_mean (A:=MonicDegK F B) ((primeDensity t)^2)]
  unfold primePairError slopeWitness
  simp only [one_mul,wAvg,Finset.sum_sub_distrib,sub_div]

set_option maxHeartbeats 850000 in
/-- Both height parities are admitted. The only signed term on the right
is the actual marked Gram average of the specified arithmetic function. -/
theorem wide_gram_bound :
    ∃ C : ℝ, 0<C ∧ ∀ {S n A B : ℕ} (p : ℕ), 40000≤S → 2*S≤n →
    2000*n≤S*(n-4*B) → n≤A+B+1 → A+B≤n → n≤20*B →
    let r := Part42f.parityRadius S n p
    let t := max ((A+3)/4) (B+160*r)
    let E := 9*(C*(2:ℝ)^(-(24/(S:ℝ))*(n:ℝ)))
    4≤r → ∀ h : F[X], h≠0 → h.natDegree≤n →
    ((h.natDegree<A+B ∧ (A+r)%2=1) ∨ (h.natDegree=A+B+1 ∧ (A+r)%2=0)) →
    ∀ (f : F[X]→ℤ), (∀ z, |f z|≤1) → ∀ (α β : F[X]→ℂ),
    (∀ a, ‖α a‖≤1) → (∀ b, ‖β b‖≤1) →
    ‖weightedShift f h A B α β‖^2 ≤
      (markedGram r t A B f h+Real.sqrt (4^4/(Iq F r:ℝ)+(E+2*(primeDensity t)^2*Real.sqrt E))) /
        (primeDensity t)^2 := by
  classical
  obtain ⟨C,hC,hw⟩ := wide_prime_witness_decay
  refine ⟨C,hC,?_⟩
  intro S n A B p hS hn hband hsum hsum' hBwide r t E hr h hh dh hpar f hf α β hα hβ
  let _ : Nonempty (MonicDegK F A) := ⟨⟨X^A,monic_X_pow _,natDegree_X_pow _⟩⟩
  let _ : Nonempty (MonicDegK F B) := ⟨⟨X^B,monic_X_pow _,natDegree_X_pow _⟩⟩
  have haxis : 2 ≤ Fintype.card (Axis r) := by
    simpa only [Axis,Fintype.card_coe,Iq] using Part41k.Iq_le_from_degree (K:=F) 2 r hr (by omega)
  let _ : Nontrivial (Axis r) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hrad := Part42f.radius_spec p hS hn hband
  change 1≤r ∧ _ ∧ _ ∧ 20000*r≤n ∧ 4*B+1000*r≤n at hrad
  obtain ⟨_,_,_,_,hgap⟩ := hrad
  have ht : 0<t := by dsimp [t];omega
  have hb : B<t := by dsimp [t];omega
  have sep : 2*r<t := by dsimp [t];omega
  have hrm : r+2*t≤A+1 := by dsimp [t];omega
  have ha : A≤4*t := by dsimp [t];omega
  have hb1 : 1≤B := by omega
  have hpos : 0<primeDensity t := by
    have hiq : 1≤Iq F t := Part41k.Iq_le_from_degree 1 t (by omega) (by omega)
    dsimp [primeDensity]
    positivity
  have hm (i : Axis r) : wAvg (fun x : MonicDegK F A =>
      wAvg (slopeWitness (B:=B) t h i x)) = primeDensity t := by
    exact actual_witness_joint_mean i.2 (by simpa only [Axis,Fintype.card_coe,Iq] using (show 1<Fintype.card (Axis r) by omega)) sep hb hrm
  have hpt (i : Axis r) (a : MonicDegK F A) (b : MonicDegK F B) :
      |slopeWitness t h i a b|≤4 := by
    have di := mem_monicIrredFinsetK_iff.mp i.2
    have v := actual_witness_le_four di.1 di.2.2 ht ha hb.le (by omega) hb1 a b hpar
    exact (abs_of_nonneg v.1).le.trans v.2
  have hpair (i j : Axis r) (hne : i≠j) :
      wAvg (fun a : MonicDegK F A => (wAvg (fun b : MonicDegK F B =>
        slopeWitness t h i a b * slopeWitness t h j a b) - (primeDensity t)^2)^2) ≤ E := by
    have di := mem_monicIrredFinsetK_iff.mp i.2
    have dj := mem_monicIrredFinsetK_iff.mp j.2
    have v := (hw p hS hn hband hsum hsum' hBwide di.1 dj.1 di.2.1 dj.2.1 (fun e => hne (Subtype.ext e))
      di.2.2 dj.2.2 hh dh (fun _ => 1) (fun _ => by norm_num)).2.2.1
    simpa only [pair_error_one] using v
  have he := Part42l.complex_slope_witness_transfer (slopeWitness t h) (kernel f h)
    (fun x b => by dsimp [kernel];exact_mod_cast hf (b.1*x.1+h))
    (fun x => α x.1) (fun b => β b.1) (fun x => hα x.1) (fun b => hβ b.1) hpos
    (by dsimp [E];positivity) (by norm_num : (0:ℝ)≤4) hpt hm hpair
    (le_refl (markedGram r t A B f h))
  simpa only [weightedShift,kernel,Axis,Fintype.card_coe,Iq] using he

end SuperPolyChar2.Part42p
