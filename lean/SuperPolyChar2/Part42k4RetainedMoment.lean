import SuperPolyChar2.Part42k2WeightedAxis
import SuperPolyChar2.Part42k3RetainedCertificate
import SuperPolyChar2.Part42iWitnessSize

/-! # Signed two-row moment at one retained slope pair and one good axis -/
namespace SuperPolyChar2.Part42k

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b1A
open SuperPolyChar2.Part32a SuperPolyChar2.Part39a SuperPolyChar2.Part42i
open SuperPolyChar2.Part42j SuperPolyChar2.Part42m
open scoped Classical
noncomputable local instance (n : ℕ) : Fintype (MonicDegK F n) := fintypeMonicDegK F n

/-- The original two-row product including its two raw prime counts.
Bad base points are paid exactly their witness weight. -/
theorem signed_pair_of_certificate {A B r m J t : ℕ} (π h : F[X])
    (hπ : π.Monic) (hi : Irreducible π) (hr : π.natDegree=r) (hroom : r+2*m≤A+1)
    (Z : RetainedInput F) (b : Fin 2 → MonicDegK F B)
    (hb : ∀ i, Z.b i=(b i).1) (hz : ∀ i, Z.h i=h)
    (ht : 0<t) (hAt : A≤4*t) (hBt : B≤t) (hrt : r≤t) (hB : 1≤B)
    (hcase : (h.natDegree<A+B ∧ (A+r)%2=1) ∨ (h.natDegree=A+B+1 ∧ (A+r)%2=0))
    (Bad : MonicDegK F A → Prop) [DecidablePred Bad]
    (hcert : ∀ a : MonicDegK F A, ¬Bad a → ∀ p : Fin 2 → F[X],
      (∀ i, p i ∈ monicIrredFinsetK F t) →
      (∀ i, p i ∣ Z.b i*axisD π a.1+axisD π (Z.b i*Z.h i)) →
      Nonempty (AxisCertificate m J π a.1 Z p))
    {e : ℝ} (hbad : wAvg (fun a : MonicDegK F A =>
      (primeWitness t π (b 0).1 h (axisD π a.1)*primeWitness t π (b 1).1 h (axisD π a.1))*
       (if Bad a then 1 else 0)) ≤ e) :
    |wAvg (fun a : MonicDegK F A =>
      (primeWitness t π (b 0).1 h (axisD π a.1)*primeWitness t π (b 1).1 h (axisD π a.1))*
      ((muK ((b 0).1*a.1+h):ℝ)*(muK ((b 1).1*a.1+h):ℝ)))| ≤
      16*(5122*(2:ℝ)^(-(J:ℤ)))^((2048:ℝ)⁻¹)+e := by
  classical
  have hm := signed_primeWitness_pair π hi (hr ▸ hroom) Z (fun _ => t) Bad hcert
  dsimp only at hm
  simp only [Fin.prod_univ_two,hb,hz,show qK F=2 by decide,Nat.cast_ofNat] at hm
  let Y (a : MonicDegK F A) := primeWitness t π (b 0).1 h (axisD π a.1)*
    primeWitness t π (b 1).1 h (axisD π a.1)
  have hy (a : MonicDegK F A) : Y a≤16 := by
    have H (i : Fin 2) := actual_witness_le_four hπ hr ht hAt hBt hrt hB a (b i) hcase
    exact (mul_le_mul (H 0).2 (H 1).2 (H 1).1 (by norm_num)).trans_eq (by norm_num)
  have hn : (Fintype.card (MonicDegK F A):ℝ)≠0 := by
    rw [card_monicDegK,show qK F=2 by decide,Nat.cast_pow,Nat.cast_ofNat];positivity
  have hav : wAvg Y ≤ 16 := (Part41a.mean_mono hy).trans_eq (by simp [wAvg,nsmul_eq_mul,hn])
  have he : wAvg (fun a => if Bad a then Y a else 0)≤e := by
    have heq (a : MonicDegK F A) : (if Bad a then Y a else 0)=Y a*(if Bad a then 1 else 0) := by
      by_cases hb' : Bad a <;> simp [hb']
    simp_rw [heq]
    exact hbad
  apply hm.trans
  rw [mul_comm 16]
  exact add_le_add (mul_le_mul_of_nonneg_left hav (by positivity)) he

/-- A retained pair in either natural height regime has the following explicit
signed moment on every nondegenerate axis. All marks and Möbius values are
taken on the original slopes. -/
theorem retained_signed_pair {A B r d m t : ℕ} {h π : F[X]}
    (b : Fin 2 → MonicDegK F B) (v : RetainedPair h b r)
    (G : Part42k1.Geometry m (4*r) d B r r (5*r) (fun _ => t))
    (hπ : π.Monic) (hi : Irreducible π) (hr : π.natDegree=r)
    (hA : 0<A) (hsplit : d+m=A) (hrd : r≤d) (htd : t≤d)
    (hAt : A≤4*t) (hB : 1≤B) (hmarks : 5*r<t)
    (hcase : (A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1))
    (hD : (b 1).1*axisD π ((b 0).1*h)+(b 0).1*axisD π ((b 1).1*h) ≠ 0)
    (hunit : ∀ i, ¬π∣ v.Z.core i*v.Z.root i) :
    |wAvg (fun a : MonicDegK F A =>
      (primeWitness t π (b 0).1 h (axisD π a.1)*primeWitness t π (b 1).1 h (axisD π a.1))*
      ((muK ((b 0).1*a.1+h):ℝ)*(muK ((b 1).1*a.1+h):ℝ)))| ≤
      16*(5122*(2:ℝ)^(-((4*r:ℕ):ℤ)))^((2048:ℝ)⁻¹)+(((d+B)/t:ℕ):ℝ)^2*
      (((((b 1).1*axisD π ((b 0).1*h)+(b 0).1*axisD π ((b 1).1*h)).natDegree/t:ℕ):ℝ)*((2:ℝ)^t)⁻¹+
      2*(squarefullError F d B r+((2:ℝ)^r)⁻¹)) := by
  classical
  let c (i : Fin 2) := v.Z.core i*v.Z.root i
  let z (i : Fin 2) := v.Z.core i*v.Z.reduced i
  let Bad (a : MonicDegK F A) := badRows π h (fun i => (b i).1) c z t (5*r) a.1
  have hBt : B<t := by have := G.primeLarge 0;omega
  have hp : (h.natDegree<A+B ∧ (A+r)%2=1) ∨ (h.natDegree=A+B+1 ∧ (A+r)%2=0) := by
    rcases hcase with ⟨ho,hl⟩|⟨he,_,hh⟩ <;> omega
  have hroom : r+2*m≤A+1 := by rcases hcase with ⟨ho,_⟩|⟨he,_⟩ <;> omega
  apply signed_pair_of_certificate π h hπ hi hr hroom v.Z b v.b_eq v.h_eq (by omega) hAt hBt.le
    (by omega) hB hp Bad
  · intro a ha p hP hh
    exact v.axisCertificate (fun _ => t) G (fun _ => hmarks) hπ hr hA hsplit hcase a ha p hP
      (fun i => by simpa only [v.b_eq,v.h_eq] using hh i)
  · have hs := weighted_badRows (m:=m) (cut:=5*r) (fun _ => t) (fun _ => by omega) π h
      (fun i => (b i).1) c z hπ hi hr hsplit hA hrd htd (fun i => (b i).2.1)
      (fun i => (b i).2.2) hBt hcase hD hunit (fun i => v.squarefull hπ hi hr hsplit hA
      (by omega) (by omega) hcase i)
    simpa only [sq] using hs

end SuperPolyChar2.Part42k
