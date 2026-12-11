import SuperPolyChar2.Part52WeightedTypeIExpansion
import SuperPolyChar2.Part52TypeIPrimeScale

/-! # Both actual two-weight Type I sums at the rough-prime scale -/
namespace SuperPolyChar2.Part52WeightedTypeIAtScale

open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part46j2 Part47a Part49c
open Part52JointUnmarkedTypeI Part52JointMarkedTypeI Part52WeightedTypeIExpansion Part52TypeIPrimeScale
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The actual product of both divisor weights is negligible against
the rough-prime population when their combined support is sublinear. -/
theorem unmarked_sieve_scale {f : K[X]→ℤ} (ap : ElementaryAP f)
    (S T : ℕ→Finset K[X]) (u v : ℕ→K[X]→ℝ)
    (l z : ℕ→ℕ) (h : K[X]) (zn : ∀ᶠ n in atTop,z n≤n)
    (sub : Tendsto (fun n : ℕ => (l n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    (card : ∀ᶠ n in atTop, (S n).card*(T n).card≤(qK K)^(l n))
    (hw : ∀ᶠ n in atTop, ∀ d∈S n, ∀ c∈T n,
        d.Monic ∧ c.Monic ∧ IsCoprime c h ∧ |u n d*v n c|≤1) :
    Tendsto (fun n => |∑ F∈monics K n,
      divisorWeight (S n) (u n) (F-h)*divisorWeight (T n) (v n) F*(f F:ℝ)| *
      (z n:ℝ)/(Iq K n:ℝ)) atTop (𝓝 0) := by
  let E (n : ℕ) := |∑ i∈(S n ×ˢ T n),
      (u n i.1*v n i.2)*(jointRow f n i.1 i.2 h:ℝ)|
  have c : ∀ᶠ n in atTop, ((S n ×ˢ T n)).card≤(qK K)^(l n) :=
    card.mono fun n h => by simpa only [card_product] using h
  have m : ∀ᶠ n in atTop, ∀ i∈(S n ×ˢ T n),
      i.1.Monic ∧ i.2.Monic ∧ IsCoprime i.2 h ∧ |u n i.1*v n i.2|≤1 :=
    hw.mono fun n hh i hi => hh i.1 (mem_product.mp hi).1 i.2 (mem_product.mp hi).2
  have P := prime_scale E z (Eventually.of_forall fun _ => abs_nonneg _) zn
    (unmarked_rapid ap 2 (fun n => (S n ×ˢ T n)) l h (fun n i => u n i.1*v n i.2) sub c m)
  simpa only [E,Finset.sum_product,←unmarked_expansion] using P

/-- The actual product of the input and output weights in the marked
Type I term, averaged over the admitted long-mark degrees. -/
theorem marked_sieve_scale (f : K[X]→ℤ) (hf : f=muK ∨ f=lambdaK)
    (Ds : ℕ→Finset ℕ) (S T : ℕ→ℕ→Finset K[X]) (u v : ℕ→ℕ→K[X]→ℝ)
    (l H z : ℕ→ℕ) {h : K[X]} (h0 : h≠0)
    (zn : ∀ᶠ n in atTop,z n≤n) (DsN : ∀ᶠ n in atTop, Ds n⊆range (n+1))
    (schedule : ∀ᶠ n in atTop, ∀ D∈Ds n,
      h.natDegree<D ∧ l n<D ∧ (S n D).card*(T n D).card≤(qK K)^(l n) ∧
      D+l n+bvMargin (qK K) n+H n≤n/2 ∧
      200*l n≤n ∧ 3*n≤500*D ∧ 1000*bvMargin (qK K) n≤n)
    (support : ∀ᶠ n in atTop, ∀ D∈Ds n, ∀ d∈S n D, ∀ c∈T n D,
       d.Monic ∧ c.Monic ∧ IsCoprime c h ∧
       d.natDegree+c.natDegree≤l n ∧ h.natDegree+c.natDegree≤H n ∧ |u n D d*v n D c|≤1)
    (cop : ∀ᶠ n in atTop, ∀ D∈Ds n, ∀ P∈monicIrredFinsetK K D, ∀ d∈S n D, IsCoprime P d) :
    Tendsto (fun n => |∑ D∈Ds n,∑ P∈monicIrredFinsetK K D,∑ F∈monics K n,
      if P∣F-h then divisorWeight (S n D) (u n D) (F-h)*
        divisorWeight (T n D) (v n D) F*(f F:ℝ) else 0| *
      (z n:ℝ)/(Iq K n:ℝ)) atTop (𝓝 0) := by
  let E (n : ℕ) := |∑ D∈Ds n,∑ P∈monicIrredFinsetK K D,∑ F∈monics K n,
      if P∣F-h then divisorWeight (S n D) (u n D) (F-h)*
        divisorWeight (T n D) (v n D) F*(f F:ℝ) else 0|
  have schedule' : ∀ᶠ n in atTop, ∀ D∈Ds n,
      h.natDegree<D ∧ l n<D ∧ ((S n D ×ˢ T n D)).card≤(qK K)^(l n) ∧
      D+l n+bvMargin (qK K) n+H n≤n/2 ∧
      200*l n≤n ∧ 3*n≤500*D ∧ 1000*bvMargin (qK K) n≤n := by
    simpa only [card_product] using schedule
  have support' : ∀ᶠ n in atTop, ∀ D∈Ds n, ∀ i∈(S n D ×ˢ T n D),
       i.1.Monic ∧ i.2.Monic ∧ IsCoprime i.2 h ∧
       i.1.natDegree+i.2.natDegree≤l n ∧ h.natDegree+i.2.natDegree≤H n ∧
       |u n D i.1*v n D i.2|≤1 :=
    support.mono fun n hh D hd i hi => hh D hd i.1 (mem_product.mp hi).1 i.2 (mem_product.mp hi).2
  have L := marked_degree_sum_rapid Ds (fun n D => (S n D ×ˢ T n D)) l H h
    (fun n D i => u n D i.1*v n D i.2) f hf h0 DsN schedule' support'
  apply marked_power_to_rough E z (Eventually.of_forall fun _ => abs_nonneg _) zn
  filter_upwards [L,cop] with n B hn
  have e : E n =
      |∑ D∈Ds n,∑ P∈monicIrredFinsetK K D,∑ i∈(S n D ×ˢ T n D),
        (u n D i.1*v n D i.2)*(progressionSum n (P*i.1) h (fun F => if i.2∣F then f F else 0):ℝ)| := by
    unfold E
    congr 1
    apply sum_congr rfl
    intro D hD
    apply sum_congr rfl
    intro P hP
    rw [Finset.sum_product]
    exact marked_expansion n P h (S n D) (T n D) (u n D) (v n D) f (hn D hD P hP)
  exact e ▸ B

end SuperPolyChar2.Part52WeightedTypeIAtScale
#print axioms SuperPolyChar2.Part52WeightedTypeIAtScale.unmarked_sieve_scale
#print axioms SuperPolyChar2.Part52WeightedTypeIAtScale.marked_sieve_scale
