import SuperPolyChar2.Part39mLinearWitnessClosure
import SuperPolyChar2.Part42fParityRadius

/-! # Exact narrow-band witness moments with two different marker degrees -/
namespace SuperPolyChar2.Part42n
open Finset Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part39a SuperPolyChar2.Part39f SuperPolyChar2.Part39j SuperPolyChar2.Part39m
open SuperPolyChar2.Part32a SuperPolyChar2.Part32d
open scoped Classical

def markers (m : ℕ) : Fin 2→ℕ := ![(m+1)/2,m/3]

structure Budget (A B r d m R : ℕ) : Prop where
  axisCRT : r+2*m≤A+1
  size : (∑ i,markers m i) ≤ m
  distinct : Function.Injective (markers m)
  large : ∀ i,B+2*r+2*R< markers m i
  frozen : 2*R+4*r≤ m
  frozenA : R≤(m+1)/2
  frozenB : R≤ m/2
  targetA : (m+1)/2≤ markers m 0
  targetB : m/2≤ markers m 0
  targetGap : markers m 0+4*r≤ m
  primeGap : 4*r< markers m 0
  rowGap : ∀ i,d+B+4*r≤ m+markers m i
  otherGap : markers m 1+4*r≤ m

/-- The first marker reaches the Walsh terminal's half box, while the
second leaves enough independent digits for two exact CRT row conditions. -/
theorem narrow_budget {A B n r d m R : ℕ} (hr : 1≤r) (hsmall : 20000*r≤n)
    (hlo : n≤A+B+1) (hB : 20*B≤n) (hpar : 2*d≤A+r ∧ A+r≤2*d+1)
    (hsplit : d+m=A) (hR : R≤100*r) : Budget A B r d m R := by
  have hcmp : m/3<(m+1)/2 := by omega
  constructor
  · omega
  · simp only [Fin.sum_univ_two,markers,Matrix.cons_val_zero,Matrix.cons_val_one]
    omega
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [markers]
  · intro i; fin_cases i <;> simp [markers] <;> omega
  · omega
  · omega
  · omega
  · exact le_refl _
  · simp [markers]; omega
  · simp [markers]; omega
  · simp [markers]; omega
  · intro i; fin_cases i <;> simp [markers] <;> omega
  · simp [markers]; omega

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (k : ℕ) : Fintype (degreeLT K k) := fintypeDegreeLTK K k

/-- Exact mean and mixed moment for a fixed pair of affine rows. The
offset polynomials are unrestricted. Each witness is a genuine divisor of
the corresponding Frobenius conductor. -/
theorem pair_moments {A B r d m R : ℕ} (H : Budget A B r d m R)
    {π τ : K[X]} (hπ : π∈monicIrredFinsetK K r) (hτ : τ∈monicIrredFinsetK K r) (hne : π≠τ)
    (c a : Fin 2→K[X]) (hn : ∀ i,c i≠0) (hd : ∀ i,(c i).natDegree≤B) :
    let t := markers m
    let u := ((primeTuples K t).card:ℝ)/(qK K:ℝ)^(∑ i,t i)
    let Y (j : K[X]) (x : degreeLT K A) := conductorWeight t (rows j c a (monicOfDegLT A x).1)
    wAvg (Y π)=u ∧ wAvg (fun x => Y π x*Y τ x)=u^2 := by
  intro t u Y
  have sep (i) : 2*r<t i := by have := H.large i;dsimp [t];omega
  have slope (p) (hp : p∈primeTuples K t) (i) : IsCoprime (p i) (c i) := by
    obtain ⟨_,hi,dp⟩ := primeTuple_spec hp i
    apply hi.coprime_iff_not_dvd.mpr
    intro dv
    have dp' := natDegree_le_of_dvd dv (hn i)
    have hb := H.large i
    change _ = markers m i at dp
    have := hd i
    omega
  have gπ : π.natDegree+2*m≤A+1 := by rw [(mem_monicIrredFinsetK_iff.mp hπ).2.2];exact H.axisCRT
  have gτ : τ.natDegree+2*m≤A+1 := by rw [(mem_monicIrredFinsetK_iff.mp hτ).2.2];exact H.axisCRT
  constructor
  · exact dilated_weight_mean t π τ c a H.distinct slope
      (fun p hm => primeTuple_axis_unit sep hm hπ hτ hne) H.size gτ
  · exact dilated_weight_mixed_mean t π τ c a H.distinct slope
      (fun p hm => primeTuple_axis_unit sep hm hτ hπ hne.symm) H.size gπ gτ

end SuperPolyChar2.Part42n
