import SuperPolyChar2.Part46l4FourierAP
import SuperPolyChar2.Part47eArithmeticInputs
import SuperPolyChar2.Part36b2a1GeneralOffDiagSteps

/-! # Fourier transfer of twisted monic-layer estimates to a single progression

The Fourier expansion uses every character of the units of the quotient ring.
Its normalization cancels the number of characters. For a nonunit residue,
the additional coprimality mask for Möbius is absorbed into a character on
the original modulus.
-/

namespace SuperPolyChar2.Part47k

open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part29b
open SuperPolyChar2.Part47c SuperPolyChar2.Part47a SuperPolyChar2.Part47e SuperPolyChar2.Part46l4
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

noncomputable def twistedLayer {m : K[X]} (χ : PolynomialCharacter m)
    (n : ℕ) (f : K[X] → ℤ) : ℂ := ∑ F : MonicDegK K n, χ.value F.1 * (f F.1 : ℂ)

/-- Normalized finite Fourier inversion costs no factor equal to the size
of the unit group. The weights may be arbitrary complex numbers. -/
theorem fourier_class_bound {m h : K[X]} (hm : m.Monic) (hh : IsCoprime h m)
    (n : ℕ) (w : K[X] → ℂ) {L : ℝ}
    (H : ∀ χ : PolynomialCharacter m,
      ‖∑ F : MonicDegK K n, χ.value F.1 * w F.1‖ ≤ L) :
    ‖∑ F : MonicDegK K n, if m ∣ F.1-h then w F.1 else 0‖ ≤ L := by
  classical
  let _ : Fintype (AdjoinRoot m) := residueFintype hm
  let _ : Fintype (MulChar (AdjoinRoot m) ℂ) := Fintype.ofFinite _
  let U := Nat.card (AdjoinRoot m)ˣ
  have hcard : Fintype.card (MulChar (AdjoinRoot m) ℂ) = U := by
    have he := orthogonal (1 : AdjoinRoot m)
    simpa [U] using (show (Fintype.card (MulChar (AdjoinRoot m) ℂ):ℂ)=U by simpa [U] using he)
  have hU : 0 < (U:ℝ) := by exact_mod_cast (hcard ▸ Fintype.card_pos : 0<U)
  obtain ⟨u,hu⟩ := (unit_mk_iff m h).2 hh
  let v : AdjoinRoot m := (↑u⁻¹ : AdjoinRoot m)
  have key (F : K[X]) : v * AdjoinRoot.mk m F = 1 ↔ m ∣ F-h := by
    rw [←AdjoinRoot.mk_eq_mk, ←hu]
    constructor
    · intro hw
      have he := congrArg (fun z : AdjoinRoot m => (u : AdjoinRoot m)*z) hw
      simpa [v, ←mul_assoc] using he
    · intro hw
      simp [v,hw]
  have identity :
      (U : ℂ) * (∑ F : MonicDegK K n, if m ∣ F.1-h then w F.1 else 0) =
      ∑ χ : MulChar (AdjoinRoot m) ℂ, χ v *
        ∑ F : MonicDegK K n, (liftCharacter m χ).value F.1 * w F.1 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro F _
    change _ = ∑ χ : MulChar (AdjoinRoot m) ℂ, χ v * (χ (AdjoinRoot.mk m F.1) * w F.1)
    simp_rw [←mul_assoc, ←map_mul]
    rw [←Finset.sum_mul, orthogonal, key]
    by_cases hf : m ∣ F.1-h <;> simp [hf,U]
  have hcoeff (χ : MulChar (AdjoinRoot m) ℂ) : ‖χ v‖ = 1 :=
    Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u⁻¹)
  have hnorm := congrArg norm identity
  rw [norm_mul,Complex.norm_natCast] at hnorm
  apply (mul_le_mul_iff_right₀ hU).mp
  calc _ = _ := hnorm
       _ ≤ ∑ χ : MulChar (AdjoinRoot m) ℂ,
          ‖χ v * ∑ F : MonicDegK K n, (liftCharacter m χ).value F.1 * w F.1‖ := norm_sum_le _ _
       _ ≤ ∑ _χ : MulChar (AdjoinRoot m) ℂ, L := by
         apply sum_le_sum; intro χ _
         rw [norm_mul,hcoeff,one_mul]
         exact H _
       _ = _ := by simp [nsmul_eq_mul,hcard]

/-- Multiply a character modulo the first factor by a character modulo the
second. No coprimality condition on the two moduli is needed. -/
noncomputable def productCharacter {m g : K[X]} (χ : PolynomialCharacter m)
    (ψ : PolynomialCharacter g) : PolynomialCharacter (g*m) where
  value := χ.value * ψ.value
  periodic F G H := by
    change χ.value F*ψ.value F=χ.value G*ψ.value G
    rw [χ.periodic F G ((dvd_mul_left m g).trans H), ψ.periodic F G ((dvd_mul_right g m).trans H)]
  norm_eq F := by
    change ‖χ.value F*ψ.value F‖=_
    rw [norm_mul,χ.norm_eq,ψ.norm_eq,IsCoprime.mul_right_iff]
    by_cases h₁ : IsCoprime F m <;> by_cases h₂ : IsCoprime F g <;> simp [h₁,h₂]

private theorem sum_indicator_progression (d : ℕ) (m h : K[X]) (f : K[X] → ℤ) :
    (∑ F : MonicDegK K d, if m ∣ F.1-h then (f F.1 : ℂ) else 0) =
      (progressionSum d m h f : ℂ) := by
  classical
  unfold progressionSum
  rw [Int.cast_sum,←Finset.sum_filter]
  exact Finset.sum_subtype _ (p := fun F : MonicDegK K d => m ∣ F.1-h)
    (fun _ => by simp) (fun F : MonicDegK K d => (f F.1 : ℂ))

theorem reduced_progression_bound {m h : K[X]} (hm : m.Monic) (hh : IsCoprime h m)
    (d : ℕ) (f : K[X] → ℤ) {L : ℝ}
    (H : ∀ χ : PolynomialCharacter m, ‖twistedLayer χ d f‖ ≤ L) :
    |(progressionSum d m h f : ℝ)| ≤ L := by
  have bound := fourier_class_bound hm hh d (fun F => (f F:ℂ)) H
  rw [sum_indicator_progression] at bound
  simpa using bound

theorem masked_progression_bound {m g h : K[X]} (hm : m.Monic) (hg : g.Monic)
    (hh : IsCoprime h m) (d : ℕ) (f : K[X] → ℤ) {L : ℝ}
    (H : ∀ χ : PolynomialCharacter (g*m), ‖twistedLayer χ d f‖ ≤ L) :
    |(progressionSum d m h (fun F => if IsCoprime g F then f F else 0) : ℝ)| ≤ L := by
  classical
  let _ : Fintype (AdjoinRoot g) := residueFintype hg
  let ψ := liftCharacter g (1 : MulChar (AdjoinRoot g) ℂ)
  apply reduced_progression_bound hm hh d _
  intro χ
  have he (F : K[X]) : χ.value F * ((if IsCoprime g F then f F else 0 : ℤ):ℂ) =
      (productCharacter χ ψ).value F * (f F : ℂ) := by
    change _ = (χ.value F * (1 : MulChar (AdjoinRoot g) ℂ) (AdjoinRoot.mk g F)) * _
    by_cases hF : IsCoprime g F
    · rw [ite_eq_left hF,MulChar.one_apply ((unit_mk_iff g F).mpr hF.symm),mul_one]
    · rw [ite_eq_right hF,MulChar.map_nonunit _ (fun hu => hF ((unit_mk_iff g F).mp hu).symm)]
      simp
  simpa only [twistedLayer,he] using H (productCharacter χ ψ)

/-- A single-character coefficient bound, with the radius or other analytic
parameters chosen using the ambient degree `n`. The contributing degree
`d` may be slightly smaller after removing a common factor. -/
def TwistedLayerTypeI (K : Type*) [Field K] [Fintype K] : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ m : K[X], m.Monic → 2*m.natDegree≤n →
    ∀ d : ℕ, d≤n → n≤2*d → ∀ χ : PolynomialCharacter m,
    ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) → ‖twistedLayer χ d f‖ ≤ typeIRowCap K C n

/-- The same constant works in all reduced and nonreduced progression rows.
In the latter case the Möbius twist has modulus `g*m'`, while Liouville
uses modulus `m'`. Both fit the original degree budget. -/
theorem singleProgressionTypeI_of_twisted (input : TwistedLayerTypeI K) :
    SingleProgressionTypeI K := by
  classical
  obtain ⟨C,hC,H⟩ := input
  intro h hnz
  refine ⟨C,hC,?_⟩
  filter_upwards [H,eventually_ge_atTop (2*h.natDegree)] with n twisted hn
  intro m hm dmod f hf
  let g := monicGcdK m h
  let M := m /ₘ g
  let a := h /ₘ g
  let d := n-g.natDegree
  obtain ⟨hg,hM,hmg,hhg,hcop⟩ := Part36b2a.coprime_quotient_by_monicGcdK (b:=h) hm
  change g.Monic at hg
  change M.Monic at hM
  change m=g*M at hmg
  change h=g*a at hhg
  change IsCoprime M a at hcop
  have dm : m.natDegree = g.natDegree + M.natDegree := by rw [hmg,hg.natDegree_mul hM]
  have hgd : g.natDegree ≤ h.natDegree := natDegree_le_of_dvd ⟨a,hhg⟩ hnz
  have sizes : g.natDegree+d=n ∧ d≤n ∧ n≤2*d ∧ 2*M.natDegree≤n := by dsimp only [d]; omega
  rcases hf with rfl | rfl
  · have e := mobius_progression_common_factor hg d M a
    rw [←hmg,←hhg,sizes.1] at e
    have bound := masked_progression_bound hM hg hcop.symm d muK (fun χ =>
      twisted (g*M) (hg.mul hM) (by rw [←hmg]; exact dmod) d sizes.2.1 sizes.2.2.1 χ _ (Or.inl rfl))
    rw [e,Int.cast_mul,abs_mul]
    have hmu : |(muK g : ℝ)| ≤ 1 := by exact_mod_cast abs_muK_le_one g
    exact (mul_le_of_le_one_left (abs_nonneg _) hmu).trans bound
  · have e := liouville_progression_common_factor hg d M a
    rw [←hmg,←hhg,sizes.1] at e
    have bound := reduced_progression_bound hM hcop.symm d lambdaK (fun χ =>
      twisted M hM sizes.2.2.2 d sizes.2.1 sizes.2.2.1 χ _ (Or.inr rfl))
    rw [e,Int.cast_mul,abs_mul]
    have hlam : |lambdaK g|≤1 := by unfold lambdaK; split_ifs <;> simp [abs_pow]
    have hLI : |(lambdaK g : ℝ)| ≤ 1 := by exact_mod_cast hlam
    exact (mul_le_of_le_one_left (abs_nonneg _) hLI).trans bound

end SuperPolyChar2.Part47k
