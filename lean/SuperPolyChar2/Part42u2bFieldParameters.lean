import SuperPolyChar2.Part42k3RetainedCertificate
import SuperPolyChar2.Part42q6NarrowAbsorption

/-! # The arithmetic and geometrical parameters of retained narrow-band rows -/
namespace SuperPolyChar2.Part42u
open Polynomial Finset Char2Chowla.Part27a1
open Part32a Part42k Part42m Part42n
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

structure FieldParameters (K : Type*) [Field K] [Fintype K] (A B r d m : ℕ) : Prop where
  budget : Budget A B r d m (Part42k1.freezeCap r (5*r))
  radius : 1 ≤ r
  input_pos : 0 < A
  axis_proj : r ≤ d
  slope_proj : B ≤ d
  marks : ∀ i, 1 ≤ markers m i ∧ markers m i ≤ A
  mark_large : ∀ i, 5*r < markers m i
  mark_proj : markers m 0 ≤ d
  axes : 1 < Iq K r-(2*B/r+1)

theorem field_parameters {S n A B r d m : ℕ} (hS : 40000 ≤ S) (hB : 1 ≤ B)
    (hsum : A+B ≤ n) (hsum' : n ≤ A+B+1) (hs : 20*B ≤ n) (hl : 16*S+8 ≤ r)
    (hsmall : 20000*r ≤ n) (hlin : n ≤ 2*S*r) (hp : 2*d ≤ A+r ∧ A+r ≤ 2*d+1)
    (hdm : d+m=A) : FieldParameters K A B r d m := by
  have hr : 1≤r := by omega
  have hcap : Part42k1.freezeCap r (5*r)≤100*r := by dsimp [Part42k1.freezeCap];omega
  have H := narrow_budget (R:=Part42k1.freezeCap r (5*r)) hr hsmall hsum' hs hp hdm hcap
  have ht (i : Fin 2) : 5*r < markers m i := by
    have hb := H.large i
    dsimp only [Part42k1.freezeCap] at hb
    omega
  have hdiv : 2*B/r≤4*S := by
    apply Nat.div_le_of_le_mul
    nlinarith only [hlin,hsum,Nat.zero_le A]
  have hIq : (2*B/r+1)+2 ≤ Iq K r := Part41k.Iq_le_from_degree _ _ (by omega) (by omega)
  refine ⟨H,hr,by omega,by omega,by omega,?_,ht,by simp [markers];omega,by omega⟩
  intro i
  exact ⟨by have := ht i;omega,by fin_cases i <;> simp [markers] <;> omega⟩

theorem field_certificate {A B r d m : ℕ} {h : K[X]} {b : Fin 2 → MonicDegK K B}
    (N : FieldParameters K A B r d m) (v : RetainedPair h b r)
    {π : K[X]} (hπ : π.Monic) (dπ : π.natDegree=r) (hdm : d+m=A)
    (hcase : (A+r=2*d+1 ∧ h.natDegree < A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1))
    (a : MonicDegK K A)
    (hgood : ¬badRows π h v.Z.b (fun i => v.Z.core i*v.Z.root i)
      (fun i => v.Z.core i*v.Z.reduced i) (markers m 0) (5*r) a.1)
    (p : Fin 2 → K[X]) (hp : ∀ i,p i ∈ monicIrredFinsetK K (markers m i))
    (hits : ∀ i,p i ∣ v.Z.b i*axisD π a.1+axisD π (v.Z.b i*v.Z.h i)) :
    Nonempty (AxisCertificate m (4*r) π a.1 v.Z p) := by
  exact v.axisCertificate (markers m) (Part42k1.narrow_geometry N.budget N.radius) N.mark_large
    hπ dπ N.input_pos hdm hcase a
    (by simpa only [show v.Z.b=(fun i => (b i).1) from funext v.b_eq] using hgood)
    p hp (fun i => by simpa only [v.b_eq,v.h_eq] using hits i)

end SuperPolyChar2.Part42u
