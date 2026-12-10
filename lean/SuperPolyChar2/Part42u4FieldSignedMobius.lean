import SuperPolyChar2.Part42u3FieldLocal
import SuperPolyChar2.Part42u2bFieldParameters
import SuperPolyChar2.Part42m3SharedTargets

/-! # Retained signed two-point correlations on the narrow band -/
namespace SuperPolyChar2.Part42u
open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part32c SuperPolyChar2.Part32d SuperPolyChar2.Part34
open SuperPolyChar2.Part39a SuperPolyChar2.Part39f SuperPolyChar2.Part39j
open SuperPolyChar2.Part42n SuperPolyChar2.Part42m SuperPolyChar2.Part42k
open Part42y
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] [CharP F 2]
noncomputable local instance narrowSignedMonic (n : ℕ) : Fintype (MonicDegK F n) := fintypeMonicDegK F n

set_option maxHeartbeats 1800000 in
/-- Exact CRT moments, the physical fibre and the three actual exceptional
conditions imply this original fixed-slope Möbius estimate. -/
theorem field_signed_mobius {A B r d m R J cut n : ℕ} (H : Budget A B r d m R)
    (Z : RetainedInput F) (h : F[X]) (hZ : ∀ i,Z.h i=h)
    (h0 : h≠0) (hne : Z.b 0≠Z.b 1) (hb : ∀ i,(Z.b i).Monic) (hd : ∀ i,(Z.b i).natDegree=B)
    (hcase : (A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1))
    (hsplit : d+m=A) (hpos : 0<A) (hr : 1≤r) (hrd : r ≤ d) (hh : h.natDegree≤n)
    (hmarks : ∀ i, 1 ≤ markers m i ∧ markers m i ≤ A) (hfit : markers m 0 ≤ d)
    (hax : 1<Iq F r-(2*B/r+1)) {e : ℝ} (he : 0≤e)
    (hSq : ∀ π ∈ narrowAxes r Z.b h, ∀ i, probMonicDegK F A
      (fun a => cut < (sqfullPartK (rows π (fun j => Z.core j*Z.root j)
        (fun j => Z.core j*Z.reduced j) a i)).natDegree) ≤ e)
    (hcert : ∀ π ∈ narrowAxes r Z.b h, ∀ a : MonicDegK F A,
      ¬badRows π h Z.b (fun j => Z.core j*Z.root j) (fun j => Z.core j*Z.reduced j)
        (markers m 0) cut a.1 → ∀ p : Fin 2 → F[X],
      (∀ i,p i ∈ monicIrredFinsetK F (markers m i)) →
      (∀ i,p i ∣ Z.b i*axisD π a.1+axisD π (Z.b i*Z.h i)) → Nonempty (AxisCertificate m J π a.1 Z p)) :
    |wAvg (fun a : MonicDegK F A => ∏ i, (muK (Z.b i*a.1+h):ℝ))| ≤
      (5122*(qK F:ℝ)^(-(J:ℤ)))^((2048:ℝ)⁻¹) + (2*(A:ℝ))^2*((d+B:ℕ):ℝ)^2 *
        ((((r+3*B+n:ℕ):ℝ)*((qK F:ℝ)^(markers m 0))⁻¹+2*(e+((qK F:ℝ)^r)⁻¹))+
          1/Real.sqrt ((Iq F r-(2*B/r+1):ℕ):ℝ)) := by
  classical
  let f (a : F[X]) := ∏ i, (muK (Z.b i*a+h):ℝ)
  have hf (a : F[X]) : |f a|≤1 := by
    unfold f
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => by exact_mod_cast abs_muK_le_one _)
  apply field_signed_of_local H Z h h0 hne hb hd hcase hsplit hpos hr hrd hh hmarks hfit hax he hSq f hf
  intro π hπ Y Bad
  have hp := mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hπ).1
  have hbox : π.natDegree+2*m≤A+1 := hp.2.2 ▸ H.axisCRT
  have hm := field_signed_pair π hp.2.1 hbox Z (markers m)
    (fun a => Bad a.1) (hcert π hπ)
  rw [show Z.h=(fun _ => h) from funext hZ] at hm
  exact hm

end SuperPolyChar2.Part42u
