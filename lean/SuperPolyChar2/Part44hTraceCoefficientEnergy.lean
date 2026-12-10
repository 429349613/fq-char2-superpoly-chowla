import SuperPolyChar2.Part42gPrimePairCount
import SuperPolyChar2.Part44eTraceCollisions

/-! # Energy of the two-prime coefficient array for distinct Frobenius axes -/

namespace SuperPolyChar2.Part44h
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part39a SuperPolyChar2.Part44b
open SuperPolyChar2.Part44e SuperPolyChar2.Part42g
open scoped Classical

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]
noncomputable local instance (t : ℕ) : Fintype (degreeLT F t) := fintypeDegreeLTK F t

private theorem four_sums {P I : Type*} [Fintype P] [Fintype I] (f : P→P→I→I→ℝ) :
    (∑ p,∑ q,∑ i,∑ j,f p q i j) = ∑ i,∑ j,∑ p,∑ q,f p q i j := by
  calc _ = ∑ p,∑ i,∑ j,∑ q,f p q i j := by
             apply sum_congr rfl
             intro p _
             rw [sum_comm]
             exact sum_congr rfl fun i _ => sum_comm
       _ = _ := by
             rw [sum_comm]
             exact sum_congr rfl fun i _ => sum_comm

omit [Fintype F] [CharP F 2] in
theorem prime_hits (P : Finset F[X]) (R : F[X]→Prop) [DecidablePred R] :
    (∑ p : ↥P, (if R p.1 then 1 else 0 : ℝ)) = ((P.filter R).card:ℝ) := by
  rw [Finset.sum_coe_sort P (fun p => if R p then (1:ℝ) else 0),←Finset.sum_filter]
  simp

/-- Complete numerator sums bound the two-prime coefficient energy. The
diagonal costs exactly one copy of the slope count, and the remaining pairs
lose only one prime count times the number of degree-t divisors of a
nonzero conductor. Completely arbitrary signed 1-bounded weights are allowed. -/
theorem coefficient_energy {t : ℕ} (ht : 0<t) {π τ h : F[X]}
    (hπ : π.Monic) (hτ : τ.Monic) (iπ : Irreducible π) (iτ : Irreducible τ) (hne : π≠τ)
    (hh : h≠0) {I : Type*} [Fintype I] (b : I→F[X]) (inj : Function.Injective b)
    (nb : ∀ i,b i≠0) (db : ∀ i,(b i).natDegree<t) (c : I→ℝ) (hc : ∀ i,|c i|≤1)
    (D : ℕ) (hD : ∀ i j, i≠j →
      let U := b i*b j*(b i+b j)*h
      max (axisD π U).natDegree (axisD τ U).natDegree / t ≤ D) :
    let P := monicIrredFinsetK F t
    let R (a p : F[X]) (i:I) := residue p (b i) (axisD a (b i*h))
    (∑ p : ↥P,∑ q : ↥P, wAvg (fun v : degreeLT F t => wAvg (fun u : degreeLT F t =>
      (∑ i, (c i*primeSign q.1 v.1 (R τ q.1 i))*primeSign p.1 u.1 (R π p.1 i))^2))) ≤
      (Fintype.card I:ℝ)*P.card^2 + (Fintype.card I:ℝ)^2*P.card*D := by
  classical
  intro P R
  have hp (p : ↥P) := mem_monicIrredFinsetK_iff.mp p.2
  let Hit (a:F[X]) (i j:I) := (P.filter (fun p => p ∣ R a p i+R a p j)).card
  have expand (p q : ↥P) := joint_residue_parseval (hp p).1 (hp q).1 (hp p).2.2
    (hp q).2.2 ht ht (R π p.1) (R τ q.1) c
  simp_rw [expand]
  rw [four_sums]
  have hits (i j:I) :
      (∑ p : ↥P,∑ q : ↥P, (c i*c j)*((if p.1∣R π p.1 i+R π p.1 j then 1 else 0)*
        (if q.1∣R τ q.1 i+R τ q.1 j then 1 else 0))) =
      (c i*c j)*((Hit π i j:ℝ)*(Hit τ i j:ℝ)) := by
    let A (a p : F[X]) : ℝ := if p∣R a p i+R a p j then 1 else 0
    have ha (a : F[X]) : (∑ p : ↥P,A a p.1)=(Hit a i j:ℝ) :=
      prime_hits P (fun p => p∣R a p i+R a p j)
    change (∑ p : ↥P,∑ q : ↥P,(c i*c j)*(A π p.1*A τ q.1)) = _
    calc _ = ∑ p : ↥P,((c i*c j)*A π p.1)*(∑ q : ↥P,A τ q.1) := by
                apply sum_congr rfl
                intro p _
                rw [Finset.mul_sum]
                exact sum_congr rfl fun q _ => (mul_assoc ..).symm
         _ = _ := by rw [←Finset.sum_mul,←Finset.mul_sum,ha,ha,mul_assoc]
  simp_rw [hits]
  have term (i j:I) : c i*c j*((Hit π i j:ℝ)*(Hit τ i j:ℝ)) ≤
      (if i=j then (P.card:ℝ)^2 else 0) + P.card*(D:ℝ) := by
    have cw : c i*c j≤1 := (le_abs_self _).trans (by rw [abs_mul]; nlinarith [hc i,hc j,abs_nonneg (c i),abs_nonneg (c j),mul_le_mul (hc i) (hc j) (abs_nonneg _) (by norm_num)])
    have hcc := mul_le_mul_of_nonneg_right cw (show 0≤(Hit π i j:ℝ)*(Hit τ i j:ℝ) by positivity)
    rw [one_mul] at hcc
    refine hcc.trans ?_
    by_cases eq : i=j
    · rw [ite_eq_left eq]
      have bound (a:F[X]) : Hit a i j≤P.card := card_le_card (filter_subset _ _)
      have hb : (Hit π i j:ℝ)*(Hit τ i j:ℝ)≤(P.card:ℝ)^2 := by
        rw [sq]
        exact_mod_cast Nat.mul_le_mul (bound π) (bound τ)
      exact hb.trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right eq,zero_add]
      have hc' := joint_prime_count ht hπ hτ iπ iτ hne (nb i) (nb j) (inj.ne eq) hh (db i) (db j)
      exact_mod_cast hc'.trans (Nat.mul_le_mul_left P.card (hD i j eq))
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => term i j).trans_eq ?_
  simp [Finset.sum_add_distrib,sq]
  ring

end SuperPolyChar2.Part44h
