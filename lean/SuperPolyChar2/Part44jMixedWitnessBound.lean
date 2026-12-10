import SuperPolyChar2.Part44iCenteredWitnesses
import SuperPolyChar2.Part44hTraceCoefficientEnergy

/-! # The averaged-slope mixed witness error -/
namespace SuperPolyChar2.Part44j
open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part39a Part32a Part44b Part42g Part44h Part44i
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] [CharP F 2]
noncomputable local instance mixedTraceBox (t : ℕ) : Fintype (V F t) := fintypeDegreeLTK F t
noncomputable local instance mixedTraceMonics (A : ℕ) : Fintype (MonicDegK F A) := fintypeMonicDegK F A

set_option maxHeartbeats 950000 in
omit [CharP F 2] in
private theorem restrict_energy (t : ℕ) (f : F[X] × F[X]→F[X] × F[X]→ℝ) :
    (∑ z : ↥(fractions (F:=F) t),∑ w : ↥(fractions (F:=F) t),(f z.1 w.1)^2) ≤
    ((qK F:ℝ)^t)^2*∑ p : ↥(monicIrredFinsetK F t),∑ q : ↥(monicIrredFinsetK F t),
      wAvg (fun v : V F t => wAvg (fun u : V F t => (f (p.1,u.1) (q.1,v.1))^2)) := by
  classical
  have hqpos : 0<(qK F:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=F))
  let P := ↥(monicIrredFinsetK F t)
  have erase_le (g : V F t→ℝ) (hg : ∀ x, 0≤g x) :
      (∑ x ∈ (univ : Finset (V F t)).erase 0,g x) ≤ ∑ x,g x :=
    sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun x _ _ => hg x)
  have all_le (g : F[X] × F[X]→ℝ) (hg : ∀ x,0≤g x) :
      (∑ z : ↥(fractions (F:=F) t),g z.1) ≤ ∑ p : P,∑ u : V F t,g (p.1,u.1) := by
    rw [sum_fractions (F:=F) t (fun p u => g (p,u))]
    exact sum_le_sum fun p _ => erase_le _ (fun _ => hg _)
  have hc : (Fintype.card (V F t):ℝ)=(qK F:ℝ)^t := by
    rw [card_degreeLTK,Nat.cast_pow]
  have hpow : (qK F:ℝ)^t≠0 := by positivity
  let inner (z:F[X] × F[X]) := ∑ q : P,∑ v : V F t,(f z (q.1,v.1))^2
  have ha (z : ↥(fractions (F:=F) t)) :
      (∑ w : ↥(fractions (F:=F) t),(f z.1 w.1)^2) ≤ inner z.1 :=
    all_le (fun w => (f z.1 w)^2) (fun _ => sq_nonneg _)
  have hb := all_le inner (fun z => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  have hle := (sum_le_sum (s := (univ : Finset ↥(fractions (F:=F) t))) (fun z _ => ha z)).trans hb
  apply hle.trans_eq
  dsimp only [inner]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro p _
  rw [Finset.sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro q _
  rw [Finset.sum_comm]
  simp only [wAvg,hc,←Finset.sum_div,div_div]
  field_simp

/-- The error is averaged over the retained slope set. The summands use
the original two prime-divisibility witnesses. -/
noncomputable def mixedError {I : Type*} [Fintype I] (t : ℕ) (b : I→F[X]) (c : I→ℝ)
    (π τ h a : F[X]) : ℝ :=
  (∑ i,(c i*centered t π (b i) h (axisD π a))*centered t τ (b i) h (axisD τ a))/(Fintype.card I)

theorem mixedError_second_moment {A d t : ℕ} (hd : 0<d) (ht : 0<t) {π τ h : F[X]}
    (hπ : π.Monic) (hτ : τ.Monic) (iπ : Irreducible π) (iτ : Irreducible τ) (hne : π≠τ)
    (v w : F[X]) (h₁ : ∀ x : MonicDegK F A, (axisD π x.1-v).degree < (↑d:WithBot ℕ))
    (h₂ : ∀ x : MonicDegK F A, (axisD τ x.1-w).degree < (↑d:WithBot ℕ)) (hh : h≠0)
    {I : Type*} [Fintype I] [Nonempty I] (b : I→F[X]) (inj : Function.Injective b)
    (nb : ∀i,b i≠0) (db : ∀i,(b i).natDegree<t) (c : I→ℝ) (hc : ∀i,|c i|≤1)
    (D : ℕ) (hD : ∀ i j,i≠j → let U := b i*b j*(b i+b j)*h
      max (axisD π U).natDegree (axisD τ U).natDegree / t ≤ D) :
    let P := (Iq F t:ℝ)
    let L := (Fintype.card I:ℝ)
    let M := ((qK F:ℝ)^(2*d)/(qK F:ℝ)^A)*((qK F:ℝ)^(2*t-d))^2
    wAvg (fun a : MonicDegK F A => (mixedError t b c π τ h a.1)^2) ≤
      M / ((qK F:ℝ)^t)^2 * (P^2/L + P*D) := by
  classical
  have hqpos : 0<(qK F:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=F))
  intro P L M
  let Q := (qK F:ℝ)^t
  let C := pairedCoefficient b c π τ h
  let S := ↥(fractions (F:=F) t)
  let χ (z:S) (x:F[X]) := primeSign z.1.1 z.1.2 x
  let a (z w' : S) := C z.1 w'.1*χ z v*χ w' w
  have he (x : MonicDegK F A) : (∑ z : S, (∑ j : S,a z j*χ j (axisD τ x.1-w))*χ z (axisD π x.1-v)) =
      (L*Q^2)*mixedError t b c π τ h x.1 := by
    have hcard : L≠0 := by dsimp [L];exact_mod_cast Fintype.card_ne_zero
    rw [mixedError,show (Fintype.card I:ℝ)=L by rfl]
    have hnorm (u:ℝ) : L*Q^2*(u/L)=Q^2*u := by field_simp
    rw [hnorm]
    rw [centered_pair_fourier ht b nb db c π τ h]
    have hchi (z:S) (o x:F[X]) : χ z o*χ z (x-o)=χ z x := by
      simp [χ,←primeSign_add]
    apply sum_congr rfl
    intro z _
    rw [Finset.sum_mul,Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    change C z.1 j.1*χ z v*χ j w*χ j (axisD τ x.1-w)*χ z (axisD π x.1-v)=_
    rw [show C z.1 j.1*χ z v*χ j w*χ j (axisD τ x.1-w)*χ z (axisD π x.1-v)=
      C z.1 j.1*(χ j w*χ j (axisD τ x.1-w))*(χ z v*χ z (axisD π x.1-v)) by ring,hchi,hchi]
  have hs := frobenius_prime_large_sieve hd hπ hτ iπ iτ hne v w h₁ h₂ (fractions (F:=F) t)
    (fun _ h => (mem_fractions h).1) (fun _ h => (mem_fractions h).2.1)
    (fun _ h => (mem_fractions h).2.2.1) (fun _ h => (mem_fractions h).2.2.2.1)
    (fun _ h => (mem_fractions h).2.2.2.2) a
  change wAvg (fun x : MonicDegK F A => (∑ z:S,(∑ j:S,a z j*χ j (axisD τ x.1-w))*χ z (axisD π x.1-v))^2)
    ≤ M*(∑ z:S,∑ j:S,(a z j)^2) at hs
  have ha (z j:S) : (a z j)^2=(C z.1 j.1)^2 := by simp [a,χ,mul_pow,primeSign_sq]
  simp_rw [he,ha,mul_pow] at hs
  have scale (k:ℝ) (f : MonicDegK F A→ℝ) : wAvg (fun x => k*f x)=k*wAvg f := by
    simp only [wAvg,←Finset.mul_sum,mul_div_assoc]
  rw [scale] at hs
  have hM : 0≤M := by dsimp [M];positivity
  have hQ : 0<Q := by dsimp [Q];positivity
  have hL : 0<L := by dsimp [L];exact_mod_cast Fintype.card_pos
  have henergy := coefficient_energy ht hπ hτ iπ iτ hne hh b inj nb db c hc D hD
  have hen := (restrict_energy t C).trans (mul_le_mul_of_nonneg_left henergy (sq_nonneg _))
  have H := hs.trans (mul_le_mul_of_nonneg_left hen hM)
  change L^2*(Q^2)^2*wAvg (fun x : MonicDegK F A => (mixedError t b c π τ h x.1)^2) ≤
    M*(Q^2*(L*P^2+L^2*P*D)) at H
  have hp : 0<L^2*(Q^2)^2 := by positivity
  rw [←le_div_iff₀' hp] at H
  refine H.trans_eq ?_
  change _ = M/Q^2*(P^2/L+P*D)
  field_simp

end SuperPolyChar2.Part44j
