import SuperPolyChar2.Part42yFieldWitness
import SuperPolyChar2.Part42vRawSlopeGeometry

/-! # The signed retained pair on one prime axis over each characteristic-two field -/
namespace SuperPolyChar2.Part42y
open Finset Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open Part32a Part34 Part39a Part39f Part39j Part42k Part42m
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance fieldAxisMonics (A : ℕ) : Fintype (MonicDegK K A) := fintypeMonicDegK K A

/-- The weight of all three explicit exceptional conditions, with the
original monic-space denominator and arbitrary prime-marker degrees. -/
theorem field_bad_cost {n A B r d m cut : ℕ} {h π : K[X]} (Z : RetainedInput K)
    (t : Fin 2→ℕ) (hπ : π.Monic) (hi : Irreducible π) (dr : π.natDegree=r)
    (hsp : d+m=A) (hA : 0<A) (hr : r≤d) (hT : 1≤t 0) (ht : t 0≤d) (hB : B<t 0)
    (hb : ∀i,(Z.b i).Monic) (hd : ∀i,(Z.b i).natDegree=B)
    (hcase : (A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1))
    (hh : h.natDegree≤n) (hu : ¬π∣Z.b 0*Z.b 1)
    (hΔ : Z.b 1*axisD π (Z.b 0*h)+Z.b 0*axisD π (Z.b 1*h) ≠ 0)
    {e : ℝ} (hSq : ∀ i,probMonicDegK K A (fun a => cut < (sqfullPartK (rows π
      (fun l => Z.core l*Z.root l) (fun l => Z.core l*Z.reduced l) a i)).natDegree) ≤ e) :
    let Y := fieldWeight t π Z.b (fun _ => h)
    let Bad := badRows π h Z.b (fun i => Z.core i*Z.root i) (fun i => Z.core i*Z.reduced i) (t 0) cut
    wAvg (fun a : MonicDegK K A => if Bad a.1 then Y a.1 else 0) ≤
      ((d+B:ℕ):ℝ)^2*((((r+3*B+n:ℕ):ℝ))*((qK K:ℝ)^(t 0))⁻¹+2*(e+((qK K:ℝ)^r)⁻¹)) := by
  classical
  intro Y Bad
  have hrunit (i : Fin 2) : ¬π∣Z.core i*Z.root i := by
    intro dv
    have hrow : π∣Z.b i := dv.trans ⟨Z.g i*Z.root i,by rw [Z.b_eq i];ring⟩
    apply hu
    fin_cases i
    · exact dvd_mul_of_dvd_left hrow _
    · exact dvd_mul_of_dvd_right hrow _
  have hdD := Part42v.raw_cross_degree dr hh (fun i => (⟨Z.b i,hb i,hd i⟩ : MonicDegK K B))
  have he := badRows_density Z.b (fun i => Z.core i*Z.root i) (fun i => Z.core i*Z.reduced i)
    hπ hi dr (hcase.imp And.left And.left) hsp hA hr hT ht (hb 0).ne_zero ((hd 0).trans_lt hB)
    hΔ hrunit hSq
  have hprob : probMonicDegK K A Bad ≤
      (((r+3*B+n:ℕ):ℝ))*((qK K:ℝ)^(t 0))⁻¹+2*(e+((qK K:ℝ)^r)⁻¹) :=
    he.trans (add_le_add (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Nat.div_le_self _ _).trans hdD) (by positivity)) le_rfl)
  have hw := weighted_bad_le (fun a : MonicDegK K A => Bad a.1) (fun a => Y a.1)
    (fun a _ => fieldWeight_bound t Z.b hπ dr hb hd hcase a)
  apply (le_abs_self _).trans (hw.trans ?_)
  rw [card_monicDegK,Nat.cast_pow,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hprob (sq_nonneg _)

/-- The signed arithmetic factor has coefficient one on the local fibre.
All errors from discarded base points have their original two-row weight. -/
theorem field_mu_axis_bound {n A B r d m J cut : ℕ} {h π : K[X]} (Z : RetainedInput K)
    (t : Fin 2→ℕ) (hZ : ∀ i,Z.h i=h) (hπ : π.Monic) (hi : Irreducible π) (dr : π.natDegree=r)
    (hsp : d+m=A) (hA : 0<A) (hr : r≤d) (hT : 1≤t 0) (ht : t 0≤d) (hB : B<t 0)
    (hb : ∀i,(Z.b i).Monic) (hd : ∀i,(Z.b i).natDegree=B)
    (hcase : (A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1))
    (hh : h.natDegree≤n) (hu : ¬π∣Z.b 0*Z.b 1)
    (hΔ : Z.b 1*axisD π (Z.b 0*h)+Z.b 0*axisD π (Z.b 1*h) ≠ 0)
    {e : ℝ} (hSq : ∀ i,probMonicDegK K A (fun a => cut < (sqfullPartK (rows π
      (fun l => Z.core l*Z.root l) (fun l => Z.core l*Z.reduced l) a i)).natDegree) ≤ e)
    (hcert : ∀ a : MonicDegK K A, ¬badRows π h Z.b (fun i=> Z.core i*Z.root i)
      (fun i => Z.core i*Z.reduced i) (t 0) cut a.1 → ∀ p : Fin 2→K[X],
      (∀i,p i∈monicIrredFinsetK K (t i)) → (∀i,p i∣Z.b i*axisD π a.1+axisD π (Z.b i*Z.h i)) →
      Nonempty (AxisCertificate m J π a.1 Z p)) :
    let Y := fieldWeight t π Z.b (fun _ => h)
    |wAvg (fun a : MonicDegK K A => Y a.1*∏ i,(muK (Z.b i*a.1+h):ℝ))| ≤
      (5122*(qK K:ℝ)^(-(J:ℤ)))^((2048:ℝ)⁻¹)*wAvg (fun a : MonicDegK K A => Y a.1)+
        ((d+B:ℕ):ℝ)^2*((((r+3*B+n:ℕ):ℝ))*((qK K:ℝ)^(t 0))⁻¹+2*(e+((qK K:ℝ)^r)⁻¹)) := by
  classical
  intro Y
  let Bad := badRows π h Z.b (fun i=> Z.core i*Z.root i) (fun i=> Z.core i*Z.reduced i) (t 0) cut
  have hroom : π.natDegree+2*m≤A+1 := by rcases hcase with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  have he := field_signed_pair π hi hroom Z t (fun a => Bad a.1) hcert
  have same : Z.h = fun _ => h := funext hZ
  rw [same] at he
  exact he.trans (add_le_add_right (field_bad_cost Z t hπ hi dr hsp hA hr hT ht hB hb hd
    hcase hh hu hΔ hSq) _)

end SuperPolyChar2.Part42y
