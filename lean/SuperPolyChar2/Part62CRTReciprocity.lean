import SuperPolyChar2.Part62CRTPhase
import SuperPolyChar2.Part62Kernel

/-! # Reciprocity for the binary inverse phase -/

namespace SuperPolyChar2.Part62
open Polynomial Part42c Part53FiniteGaussBinary Part53FiniteGaussCRT
open scoped Classical Topology
noncomputable section

/-- Reciprocity holds for the two full moduli. No decomposition into
prime powers is needed. The numerator degree removes the infinity term. -/
theorem crt_reciprocal {A B C : Pol} (ha : A.Monic) (hb : B.Monic) (hab : IsCoprime A B)
    (hc : C.natDegree + 1 < (A*B).natDegree) :
    primeSign A 1 (C*modInv B A) = primeSign B 1 (C*modInv A B) := by
  let v := C * modInv B A
  let w := C * modInv A B
  have lift : AdjoinRoot.mk (A*B) (B*v+A*w) = AdjoinRoot.mk (A*B) C := by
    apply AdjoinRoot.mk_eq_mk.mpr
    apply hab.mul_dvd
    · rw [← AdjoinRoot.mk_eq_mk, map_add, map_mul _ B v, map_mul _ A w, AdjoinRoot.mk_self,
        zero_mul, add_zero]
      rw [show v=C*modInv B A from rfl, map_mul _ C (modInv B A), mul_left_comm, modInv_mk ha hab.symm, mul_one]
    · rw [← AdjoinRoot.mk_eq_mk, map_add, map_mul _ B v, map_mul _ A w, AdjoinRoot.mk_self,
        zero_mul, zero_add]
      rw [show w=C*modInv A B from rfl, map_mul _ C (modInv A B), mul_left_comm, modInv_mk hb hab, mul_one]
  have prod := phase_two_factors ha hb v w
  rw [lift, phase_mk (ha.mul hb), crt_sign_low (ha.mul hb) hc, phase_mk ha, phase_mk hb] at prod
  calc
    primeSign A 1 v = primeSign A 1 v * (primeSign B 1 w)^2 := by
      rw [Part42i.primeSign_sq, mul_one]
    _ = primeSign A 1 v * primeSign B 1 w * primeSign B 1 w := by rw [sq, mul_assoc]
    _ = primeSign B 1 w := by rw [← prod, one_mul]

/-- Extracting the second modulus from the joint representative
only uses polynomial cancellation, even in the presence of overlap. -/
theorem crt_representative_sign {P Q M W s t : Pol}
    (hp : P.Monic) (hq : Q.Monic) (hm : M.Monic) (hpm : IsCoprime P M)
    (hw : W.natDegree < P.natDegree) (hs : s.natDegree < Q.natDegree)
    (ht : t.natDegree < M.natDegree) :
    primeSign (P*Q) W (s + Q*(t*modInv M P)) = invSign M (W*t) P := by
  have low : (W*s).natDegree+1 < (P*Q).natDegree := by
    rw [hp.natDegree_mul hq]
    have h := natDegree_mul_le (p:=W) (q:=s)
    omega
  have low' : (W*t).natDegree+1 < (P*M).natDegree := by
    rw [hp.natDegree_mul hm]
    have h := natDegree_mul_le (p:=W) (q:=t)
    omega
  rw [crt_sign_product, mul_add, primeSign_add, crt_sign_low (hp.mul hq) low, one_mul,
    show W*(Q*(t*modInv M P))=Q*(W*t*modInv M P) by ring,
    phase_embed hp hq, crt_reciprocal hp hm hpm low',
    invSign, Part54CBinaryFourier.phaseR, phase_mk hm]

end
end SuperPolyChar2.Part62
