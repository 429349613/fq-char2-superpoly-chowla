import SuperPolyChar2.Part63S94CornerBalanced
import SuperPolyChar2.Part53AdditiveVaughanArithmetic

/-!
# The genuine balanced Heath-Brown triples at the S94 corner

The product-fibre coefficient retains both signs and both original
degree cuts. Only its uniform norm uses the divisor bound. Rotation, not
a further Cauchy inequality or a pointwise estimate over E, supplies the
balanced index. The equality boundary 4s = 3i may also be assigned here.
-/
namespace SuperPolyChar2.Part63.S94Corner
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C Part36b1b Part46f Part46h1 Part53AdditiveVaughanArithmetic
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
set_option maxHeartbeats 900000

def pairFiber (a b : ℕ) (U : K[X]) : Finset (K[X] × K[X]) :=
  ((monics K a) ×ˢ (monics K b)).filter fun p => p.1*p.2=U

def pairWeight (a b : ℕ) (g k : K[X] → ℝ) (U : K[X]) : ℝ :=
  ∑ p ∈ pairFiber a b U, g p.1 * k p.2

theorem pairWeight_fold (a b : ℕ) (g k F : K[X] → ℝ) :
    (∑ U ∈ monics K (a+b), pairWeight a b g k U * F U) =
      ∑ P ∈ monics K a, ∑ Q ∈ monics K b, g P * k Q * F (P*Q) := by
  have hmaps : Set.MapsTo (fun p : K[X] × K[X] => p.1*p.2)
      ↑((monics K a) ×ˢ (monics K b)) ↑(monics K (a+b)) := by
    intro p hp
    obtain ⟨hP, hQ⟩ := mem_product.mp hp
    obtain ⟨Pm, Pd⟩ := mem_monic_layer.mp hP
    obtain ⟨Qm, Qd⟩ := mem_monic_layer.mp hQ
    exact mem_monic_layer.mpr ⟨Pm.mul Qm,by rw [Pm.natDegree_mul Qm,Pd,Qd]⟩
  rw [← sum_product' (monics K a) (monics K b) (fun P Q => g P * k Q * F (P*Q))]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl (fun U _ => ?_)
  rw [pairWeight, sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

theorem pairWeight_bound {a b : ℕ} {g k : K[X] → ℝ} {U : K[X]}
    (hg : ∀ P ∈ monics K a, |g P| ≤ 1) (hk : ∀ Q ∈ monics K b, |k Q| ≤ 1)
    (hU : U ∈ monics K (a+b)) :
    |pairWeight a b g k U| ≤ (reciprocalDivisorMaximum K (a+b) : ℝ) := by
  obtain ⟨um,ud⟩ := mem_monic_layer.mp hU
  let _ := reciprocal_divisors_finite um.ne_zero
  let code : ↥(pairFiber a b U) → {d : K[X] // d ∣ U} :=
    fun p => ⟨p.val.1, p.val.2, (mem_filter.mp p.property).2.symm⟩
  have inj : Function.Injective code := by
    intro p q h
    have e : p.val.1=q.val.1 := congrArg Subtype.val h
    have pm := (mem_monic_layer.mp (mem_product.mp (mem_filter.mp p.property).1).1).1
    exact Subtype.ext (Prod.ext e (mul_left_cancel₀ pm.ne_zero
      ((mem_filter.mp p.property).2.trans (by rw [e];exact (mem_filter.mp q.property).2.symm))))
  have hc : (pairFiber a b U).card ≤ reciprocalDivisorCount U := by
    simpa only [reciprocalDivisorCount,Nat.card_eq_fintype_card,Fintype.card_coe]
      using Nat.card_le_card_of_injective code inj
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (b := ∑ _p ∈ pairFiber a b U, (1:ℝ)) ?_)
  · apply sum_le_sum
    intro p hp
    obtain ⟨P,Q⟩ := mem_product.mp (mem_filter.mp hp).1
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hg _ P) (abs_nonneg _)).trans
      (by rw [one_mul]; exact hk _ Q)
  · rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hc.trans (reciprocal_count_le_maximum um.ne_zero ud.le)

variable [CharP K 2]

omit [Fintype K] [CharP K 2] in
private theorem cut_le (i : ℕ) (P : K[X]) :
    |(cutWeight (i/2) muK P:ℝ)| ≤ 1 := by
  unfold cutWeight
  split
  · exact_mod_cast abs_muK_le_one P
  · norm_num

/-- Actual h-coprimality gate on the product, before cutting into blocks. -/
def gated (E η h D : K[X]) : ℝ :=
  if IsCoprime D h then
    if em : E.Monic then rowPhase em (AdjoinRoot.mk E η) D else 0
  else 0

def tri (E η h : K[X]) (v a b : ℕ) (f g k : K[X] → ℝ) : ℝ :=
  ∑ V ∈ monics K v, ∑ P ∈ monics K a, ∑ Q ∈ monics K b,
    f V * g P * k Q * gated E η h ((P*Q)*V)

/-- Cyclic rotation sends any chosen degree to the singleton side. -/
theorem tri_rotate (E η h : K[X]) (v a b : ℕ) (f g k : K[X] → ℝ) :
    tri E η h v a b f g k = tri E η h a b v g k f := by
  unfold tri
  rw [sum_comm]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => sum_congr rfl fun V _ => ?_
  rw [show P*Q*V = Q*V*P by ring]
  ring

def sift (h : K[X]) (f : K[X] → ℝ) (x : K[X]) : ℝ :=
  if IsCoprime x h then f x else 0

omit [Fintype K] [CharP K 2] in
private theorem sift_le {h x : K[X]} {C : ℝ} {f : K[X] → ℝ}
    (hf : |f x| ≤ C) : |sift h f x| ≤ C := by
  unfold sift
  split
  · exact hf
  · rw [abs_zero]
    exact (abs_nonneg _).trans hf

theorem tri_fold (E η h : K[X]) (v a b : ℕ) (f g k : K[X] → ℝ) :
    tri E η h v a b f g k =
      rowSum E η (a+b) v (fun _ => sift h f) (fun _ => sift h (pairWeight a b g k)) := by
  by_cases em : E.Monic
  · rw [rowSum, dite_eq_left em, tri]
    refine sum_congr rfl fun V _ => ?_
    have eq (U : K[X]) :
        sift h f V * (sift h (pairWeight a b g k) U *
          rowPhase em (AdjoinRoot.mk E η) (U*V)) =
        pairWeight a b g k U * (f V * gated E η h (U*V)) := by
      by_cases hv : IsCoprime V h
      · by_cases hu : IsCoprime U h
        · simp only [sift, gated, ite_eq_left hv, ite_eq_left hu,
            ite_eq_left (hu.mul_left hv), dite_eq_left em]; ring
        · have hh : ¬IsCoprime (U*V) h := fun t => hu t.of_mul_left_left
          simp only [sift,gated,ite_eq_right hu,ite_eq_right hh,mul_zero,zero_mul]
      · have hh : ¬IsCoprime (U*V) h := fun t => hv t.of_mul_left_right
        simp only [sift,gated,ite_eq_right hv,ite_eq_right hh,mul_zero,zero_mul]
    rw [mul_sum]
    refine Eq.trans ?_ (sum_congr rfl (fun U _ => (eq U).symm))
    rw [pairWeight_fold a b g k (fun U => f V * gated E η h (U*V))]
    exact sum_congr rfl fun P _ => sum_congr rfl fun Q _ => by ring
  · simp only [tri,gated,dite_eq_right em,ite_self,mul_zero,sum_const_zero,rowSum]

/-- Real m*m*1 cell in the truncated Heath-Brown expansion, still with
its single global coprimality gate. -/
def triple (E η h : K[X]) (i a b s : ℕ) : ℝ :=
  let m := cutWeight (i/2) (muK (K:=K))
  ∑ Z ∈ monics K s, ∑ P ∈ monics K a, ∑ Q ∈ monics K b,
    (m P:ℝ) * (m Q:ℝ) * gated E η h ((P*Q)*Z)

theorem balanced_tri (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∀ᶠ n : ℕ in atTop, ∀ {i j v a b : ℕ} {η : K[X]} (S : Finset K[X]) (h : K[X])
      (f g k : K[X] → ℝ),
    (∀ E ∈ S, E.Monic ∧ E.natDegree = j) →
    η ≠ 0 → η.natDegree ≤ 2*n →
    499*n ≤ 1000*i → 1000*i ≤ 501*n →
    499*n ≤ 1000*j → 1000*j ≤ 501*n →
    a+b+v=i → i ≤ 4*v → 4*v ≤ 3*i →
    (∀ V ∈ monics K v, |f V| ≤ 1) → (∀ P ∈ monics K a, |g P| ≤ 1) →
    (∀ Q ∈ monics K b, |k Q| ≤ 1) →
    (∑ E ∈ S, |tri E η h v a b f g k|) ≤ (qK K : ℝ)^(i+j-305*(n/10000)) := by
  filter_upwards [balanced_case K,
    divisor_maximum_eventually K (ε := 1/20000) (by norm_num), eventually_ge_atTop 20000]
    with n hn hn' hn₀
  intro i j v a b η S h f g k hS hη hdeg hi hi' hj hj' he hv hv' hf hg hk
  let m := n/10000
  have hq : 1 ≤ (qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  have hm : (1/20000:ℝ) * n ≤ m := by
    have : (n:ℝ) ≤ 20000 * m := by exact_mod_cast (show n ≤ 20000*m by unfold m; omega)
    linarith
  have hD : (reciprocalDivisorMaximum K (a+b):ℝ) ≤ (qK K:ℝ)^m :=
    (hn' (a+b) (by omega)).trans (by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hq hm)
  have hb := hn (u:=a+b) (v:=v) (C:=1) (B:=(qK K:ℝ)^m) S
    (fun _ => sift h f) (fun _ => sift h (pairWeight a b g k)) hS hη hdeg
    (by omega) (by omega) hj hj' (by omega) (by omega) (by positivity) (by positivity)
    (fun _ _ y hy => sift_le (hf y hy))
    (fun _ _ x hx => sift_le ((pairWeight_bound hg hk hx).trans hD))
  simp only [tri_fold]
  apply hb.trans
  rw [one_mul, ←pow_add, show m + (a+b+v+j-306*(n/10000)) = i+j-305*(n/10000)
    by unfold m; omega]

/-- Joint estimate on the true HB triple for every non-long cofactor.
The cutoff cases are proved zero, including if a exceeds the original i/2
rather than estimated by a fictitious weight on longer factors. -/
theorem balanced_triple (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∀ᶠ n : ℕ in atTop, ∀ {i j a b s : ℕ} {η : K[X]} (S : Finset K[X]) (h : K[X]),
    (∀ E ∈ S, E.Monic ∧ E.natDegree = j) →
    η ≠ 0 → η.natDegree ≤ 2*n →
    499*n ≤ 1000*i → 1000*i ≤ 501*n →
    499*n ≤ 1000*j → 1000*j ≤ 501*n →
    a+b+s=i → 4*s ≤ 3*i →
    (∑ E ∈ S, |triple E η h i a b s|) ≤ (qK K : ℝ)^(i+j-305*(n/10000)) := by
  filter_upwards [balanced_tri K] with n hn
  intro i j a b s η S h hS hη hdeg hi hi' hj hj' he hs
  let m := fun P : K[X] => (cutWeight (i/2) muK P:ℝ)
  let d := fun _ : K[X] => (1:ℝ)
  have hm (r : ℕ) : ∀ P ∈ monics K r, |m P| ≤ 1 := fun P _ => cut_le i P
  have hd : ∀ Z ∈ monics K s, |d Z| ≤ 1 := by simp [d]
  have eq (E : K[X]) : triple E η h i a b s = tri E η h s a b d m m := by
    simp only [triple,tri,m,d,one_mul]
  have tooLong {r : ℕ} (hr : i/2 < r) (P : K[X]) (hp : P ∈ monics K r) : m P = 0 := by
    simp only [m,cutWeight,(mem_monic_layer.mp hp).2,ite_eq_right (not_le.mpr hr),Int.cast_zero]
  by_cases h₁ : i/2 < a ∨ i/2 < b
  · have hz (E : K[X]) : tri E η h s a b d m m = 0 := by
      refine sum_eq_zero (fun Z _ => sum_eq_zero (fun P hp => sum_eq_zero (fun Q hq => ?_)))
      rcases h₁ with h₁ | h₁
      · rw [tooLong h₁ P hp,mul_zero,zero_mul,zero_mul]
      · rw [tooLong h₁ Q hq,mul_zero,zero_mul]
    simp only [eq,hz,abs_zero,sum_const_zero]
    positivity
  simp only [eq]
  by_cases h₂ : i ≤ 4*s
  · exact hn S h d m m hS hη hdeg hi hi' hj hj' he h₂ hs hd (hm a) (hm b)
  simp only [tri_rotate _ _ _ s a b d m m]
  by_cases h₃ : i ≤ 4*a
  · exact hn S h m m d hS hη hdeg hi hi' hj hj' (by omega) h₃ (by omega)
      (hm a) (hm b) hd
  simp only [tri_rotate _ _ _ a b s m m d]
  exact hn S h m d m hS hη hdeg hi hi' hj hj' (by omega) (by omega) (by omega)
    (hm b) hd (hm a)
end
end SuperPolyChar2.Part63.S94Corner
