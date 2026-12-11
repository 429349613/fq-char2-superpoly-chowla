import SuperPolyChar2.Part53FiniteGaussBinary

/-! # Rational residue phase under the CRT embedding -/
namespace SuperPolyChar2.Part53FiniteGaussCRT
open Polynomial Part42c Part42b Part53FiniteGaussBinary
open scoped Classical
noncomputable section

private theorem quotient_cancel_factor {A B : F[X]} (ha : A.Monic) (hb : B.Monic)
    (x : F[X]) : (B*x)/ₘ(A*B) = x/ₘA := by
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

/-- Embedding a residue supported on one CRT factor preserves its
actual rational Laurent residue phase. No coprimality is needed
for this identity itself. -/
theorem phase_embed {A B : F[X]} (ha : A.Monic) (hb : B.Monic) (s : F[X]) :
    primeSign (A*B) 1 (B*s)=primeSign A 1 s := by
  unfold primeSign frequencyWord
  simp only [pow_one,one_mul]
  rw [show X*(B*s)=B*(X*s) by ring,quotient_cancel_factor ha hb]

/-- Exact rational phase of an element displayed in CRT coordinates
B*s + A*t. At coprime A and B these coordinates correspond to the
usual inverse-complement factors in the additive characters. -/
theorem phase_two_factors {A B : F[X]} (ha : A.Monic) (hb : B.Monic) (s t : F[X]) :
    phase (AdjoinRoot.mk (A*B) (B*s+A*t)) =
      phase (AdjoinRoot.mk A s)*phase (AdjoinRoot.mk B t) := by
  rw [phase_mk (ha.mul hb),primeSign_add,phase_embed ha hb,phase_mk ha,phase_mk hb]
  rw [mul_comm A B,phase_embed hb ha]

end
end SuperPolyChar2.Part53FiniteGaussCRT
#print axioms SuperPolyChar2.Part53FiniteGaussCRT.phase_two_factors