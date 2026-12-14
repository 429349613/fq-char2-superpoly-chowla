import SuperPolyChar2.Part63EvenPrimePhase

/-! Exact CRT factorization of the actual absolute-trace Laurent phase
over a fixed finite field of characteristic two. The local prime estimate
is already in EvenPrimePhase; this module handles two coprime factors. -/

namespace SuperPolyChar2.Part63

open Polynomial Finset Part56KloostermanCRT
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

private theorem even_quotient_cancel_factor {A B : K[X]} (ha : A.Monic) (hb : B.Monic)
    (x : K[X]) : (B*x)/ₘ(A*B) = x/ₘA := by
  classical
  let r := x %ₘ A
  let q := x /ₘ A
  have xeq : B*x=B*r+(A*B)*q := by
    have e : r+A*q=x := modByMonic_add_div x A
    rw [←e]
    ring
  have low : (B*r).degree < (A*B).degree := by
    by_cases rz : r=0
    · rw [rz,mul_zero,degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr (ha.mul hb).ne_zero)
    · rw [degree_mul,degree_mul]
      have rdeg := degree_modByMonic_lt x ha
      have H : B.degree+r.degree < B.degree+A.degree := by
        rw [degree_eq_natDegree hb.ne_zero,degree_eq_natDegree rz,degree_eq_natDegree ha.ne_zero]
        rw [degree_eq_natDegree rz,degree_eq_natDegree ha.ne_zero] at rdeg
        have hR : r.natDegree<A.natDegree := by exact_mod_cast rdeg
        exact_mod_cast Nat.add_lt_add_left hR B.natDegree
      simpa only [add_comm A.degree B.degree] using H
  rw [xeq,add_divByMonic,(divByMonic_eq_zero_iff (ha.mul hb)).mpr low,
    mul_divByMonic_cancel_left _ (ha.mul hb),zero_add]

def evenResidueCRT {A B : K[X]} (h : IsCoprime A B) :
    AdjoinRoot (A*B) ≃+* AdjoinRoot A × AdjoinRoot B :=
  (Ideal.quotEquivOfEq (Ideal.span_singleton_mul_span_singleton A B).symm).trans
    (Ideal.quotientMulEquivQuotientProd (Ideal.span {A}) (Ideal.span {B})
      ((Ideal.isCoprime_span_singleton_iff A B).mpr h))

private theorem even_quot_crt_mk (A B : Ideal K[X]) (h : IsCoprime A B) (x : K[X]) :
    Ideal.quotientMulEquivQuotientProd A B h (Ideal.Quotient.mk (A*B) x) =
      (Ideal.Quotient.mk A x,Ideal.Quotient.mk B x) := by
  apply Prod.ext
  · rw [Ideal.quotientMulEquivQuotientProd_fst]; rfl
  · rw [Ideal.quotientMulEquivQuotientProd_snd]; rfl

set_option maxHeartbeats 600000 in
@[simp] theorem evenResidueCRT_mk {A B : K[X]} (h : IsCoprime A B) (x : K[X]) :
    evenResidueCRT h (AdjoinRoot.mk (A*B) x)=(AdjoinRoot.mk A x,AdjoinRoot.mk B x) :=
  let c := (Ideal.isCoprime_span_singleton_iff A B).mpr h
  (congrArg (Ideal.quotientMulEquivQuotientProd (Ideal.span {A}) (Ideal.span {B}) c)
    (Ideal.quotEquivOfEq_mk (Ideal.span_singleton_mul_span_singleton A B).symm x)).trans
      (even_quot_crt_mk (Ideal.span {A}) (Ideal.span {B}) c x)

variable [CharP K 2]

theorem even_laurent_phase_add {A : K[X]} (ha : A.Monic) (x y : AdjoinRoot A) :
    evenPrimePhase ha (x+y) = evenPrimePhase ha x * evenPrimePhase ha y := by
  unfold evenPrimePhase
  rw [map_add, (binaryTraceChar ℝ).map_add_eq_mul]

theorem even_laurent_phase_embed {A B : K[X]} (ha : A.Monic) (hb : B.Monic)
    (hA : 0 < A.natDegree) (hB : 0 < B.natDegree) (u : K[X]) :
    evenPrimePhase (ha.mul hb) (AdjoinRoot.mk (A*B) (B*u)) =
      evenPrimePhase ha (AdjoinRoot.mk A u) := by
  have hAB : 0 < (A*B).natDegree := by rw [ha.natDegree_mul hb]; omega
  rw [even_prime_phase_laurent _ hAB, even_prime_phase_laurent _ hA,
    show X*(B*u)=B*(X*u) by ring, even_quotient_cancel_factor ha hb]

theorem even_laurent_phase_crt {A B : K[X]} (ha : A.Monic) (hb : B.Monic)
    (hA : 0 < A.natDegree) (hB : 0 < B.natDegree) (cop : IsCoprime A B)
    {s t : K[X]} (bez : s*A+t*B=1) (x : AdjoinRoot (A*B)) :
    evenPrimePhase (ha.mul hb) x =
      evenPrimePhase ha (AdjoinRoot.mk A t * (evenResidueCRT cop x).1) *
      evenPrimePhase hb (AdjoinRoot.mk B s * (evenResidueCRT cop x).2) := by
  obtain ⟨z,rfl⟩ := AdjoinRoot.mk_surjective x
  have E : B*(t*z)+A*(s*z)=z := by linear_combination (z*bez)
  rw [evenResidueCRT_mk, ← map_mul, ← map_mul]
  calc
    _ = evenPrimePhase (ha.mul hb)
          (AdjoinRoot.mk (A*B) (B*(t*z)) + AdjoinRoot.mk (A*B) (A*(s*z))) := by
        rw [← map_add, E]
    _ = evenPrimePhase ha (AdjoinRoot.mk A (t*z)) *
        evenPrimePhase hb (AdjoinRoot.mk B (s*z)) := by
      rw [even_laurent_phase_add, even_laurent_phase_embed ha hb hA hB]
      have h2 := even_laurent_phase_embed hb ha hB hA (s*z)
      have hswap : ∀ (P : K[X]) (hp : P.Monic),
          evenPrimePhase hp (AdjoinRoot.mk P (A*(s*z))) = evenPrimePhase hb (AdjoinRoot.mk B (s*z)) →
          ∀ (Q : K[X]) (hPQ : P = Q) (hq : Q.Monic),
          evenPrimePhase hq (AdjoinRoot.mk Q (A*(s*z))) = evenPrimePhase hb (AdjoinRoot.mk B (s*z)) := by
        intro P hp hp' Q hPQ hq
        subst Q
        exact hp'
      rw [hswap (B*A) (hb.mul ha) h2 (A*B) (mul_comm B A) (ha.mul hb)]

theorem even_laurent_complete_crt {A B : K[X]} (ha : A.Monic) (hb : B.Monic)
    (hA : 0 < A.natDegree) (hB : 0 < B.natDegree) (cop : IsCoprime A B)
    [Fintype (AdjoinRoot (A*B))ˣ] [Fintype (AdjoinRoot A)ˣ] [Fintype (AdjoinRoot B)ˣ]
    {s t : K[X]} (bez : s*A+t*B=1) (a b : AdjoinRoot (A*B)) :
    complete (evenPrimePhase (ha.mul hb)) a b =
      complete (evenPrimePhase ha)
        (AdjoinRoot.mk A t*(evenResidueCRT cop a).1) (AdjoinRoot.mk A t*(evenResidueCRT cop b).1) *
      complete (evenPrimePhase hb)
        (AdjoinRoot.mk B s*(evenResidueCRT cop a).2) (AdjoinRoot.mk B s*(evenResidueCRT cop b).2) := by
  calc
    _ = complete (fun x => evenPrimePhase ha (AdjoinRoot.mk A t*(evenResidueCRT cop x).1) *
        evenPrimePhase hb (AdjoinRoot.mk B s*(evenResidueCRT cop x).2)) a b := by
      unfold complete
      apply sum_congr rfl
      intro u _
      exact even_laurent_phase_crt ha hb hA hB cop bez _
    _ = _ := by
      rw [complete_crt (evenResidueCRT cop) (fun x=>evenPrimePhase ha (AdjoinRoot.mk A t*x))
        (fun x=>evenPrimePhase hb (AdjoinRoot.mk B s*x))]
      unfold complete
      simp only [mul_add,mul_assoc]

end
end SuperPolyChar2.Part63