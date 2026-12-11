import SuperPolyChar2.Part50CompanionTrace

/-! # The scalar sign in the mod-eight infinity norm -/

namespace SuperPolyChar2.Part50Mod8SignNormalization

open Polynomial
open SuperPolyChar2.Part50Mod8Hensel
open SuperPolyChar2.Part50InfinityBridge
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A

/-- Combining the scalar from the odd reciprocal factor with the signed
discriminant sign leaves exactly the fourth coefficient from half the degree. -/
theorem signed_reciprocal_scalar {R : Type*} [CommRing R] (h8 : (8:R)=0)
    (m l : ℕ) (hl : Odd l) :
    (-1:R)^m*(1-2*(m:R))^l = 1+4*((m/2:ℕ):R) := by
  let c : R := 1-2*(m:R)
  have hc : c^2=1 := by
    change (1-2*(m:R))^2=1
    by_cases h : m % 2 = 0
    · have hm : m=2*(m/2) := by omega
      have hcast := congrArg (fun n : ℕ => (n:R)) hm
      push_cast at hcast
      rw [hcast]
      linear_combination (2*((m/2:ℕ):R)^2-((m/2:ℕ):R))*h8
    · have hm : m=2*(m/2)+1 := by omega
      have hcast := congrArg (fun n : ℕ => (n:R)) hm
      push_cast at hcast
      rw [hcast]
      linear_combination (2*((m/2:ℕ):R)^2+((m/2:ℕ):R))*h8
  have hcl : c^l=c := by
    obtain ⟨i,hi⟩ := hl
    rw [hi,pow_add,pow_mul,hc,one_pow,pow_one,one_mul]
  change (-1:R)^m*c^l=_
  rw [hcl]
  by_cases h : m % 2=0
  · have hm : m=2*(m/2) := by omega
    have hp : (-1:R)^m=1 := by
      conv_lhs => rw [hm,pow_mul,neg_one_sq,one_pow]
    have hcast := congrArg (fun n : ℕ => (n:R)) hm
    push_cast at hcast
    rw [hp,one_mul]
    dsimp [c]
    rw [hcast]
    linear_combination -((m/2:ℕ):R)*h8
  · have hm : m=2*(m/2)+1 := by omega
    have hp : (-1:R)^m=-1 := by
      conv_lhs => rw [hm,pow_add,pow_mul,neg_one_sq,one_pow,pow_one,one_mul]
    have hcast := congrArg (fun n : ℕ => (n:R)) hm
    push_cast at hcast
    rw [hp]
    dsimp [c]
    rw [hcast]
    ring

private theorem choose_double_even (m k : ℕ) :
    ((2*m).choose (2*k) : ZMod 2) = (m.choose k : ZMod 2) := by
  have ht : (2 : (ZMod 2)[X])=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (C : ZMod 2 →+* _)
      (CharTwo.two_eq_zero : (2:ZMod 2)=0)
  have hs : (1+X : (ZMod 2)[X])^2=1+X^2 := by linear_combination X*ht
  have hp : (1+X : (ZMod 2)[X])^(2*m)=expand (ZMod 2) 2 ((1+X)^m) := by
    rw [pow_mul,hs,map_pow,map_add,map_one,expand_X]
  have h := congrArg (fun f : (ZMod 2)[X] => f.coeff (2*k)) hp
  rwa [coeff_one_add_X_pow,coeff_expand_mul' (by decide : 0 < 2),coeff_one_add_X_pow] at h

private theorem choose_double_three (m : ℕ) : ((2*m).choose 3 : ZMod 2)=0 := by
  have ht : (2 : (ZMod 2)[X])=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (C : ZMod 2 →+* _)
      (CharTwo.two_eq_zero : (2:ZMod 2)=0)
  have hs : (1+X : (ZMod 2)[X])^2=1+X^2 := by linear_combination X*ht
  have hp : (1+X : (ZMod 2)[X])^(2*m)=expand (ZMod 2) 2 ((1+X)^m) := by
    rw [pow_mul,hs,map_pow,map_add,map_one,expand_X]
  have h := congrArg (fun f : (ZMod 2)[X] => f.coeff 3) hp
  rwa [coeff_one_add_X_pow,coeff_expand (by decide : 0 < 2),ite_eq_right (by decide : ¬ 2 ∣ 3)] at h

theorem cnConst_even (m : ℕ) :
    cnConst (2*m) = (m:ZMod 2)+((m/2:ℕ):ZMod 2) := by
  have h₂ := choose_double_even m 1
  rw [Nat.mul_one,Nat.choose_one_right] at h₂
  have h₄ := choose_double_even m 2
  change ((2*m).choose 4 : ZMod 2)=(m.choose 2 : ZMod 2) at h₄
  have hc : (m.choose 2 : ZMod 2)=((m/2:ℕ):ZMod 2) := by
    by_cases hm : m%2=0
    · have h : m=2*(m/2) := by omega
      conv_lhs => rw [h]
      exact (choose_double_even (m/2) 1).trans (by rw [Nat.choose_one_right])
    · have h : m=2*(m/2)+1 := by omega
      have h₁ := choose_double_even (m/2) 1
      rw [Nat.mul_one,Nat.choose_one_right] at h₁
      conv_lhs => rw [h,Nat.choose_succ_succ,Nat.cast_add,h₁,Nat.choose_one_right,Nat.cast_mul]
      have htwo : ((2:ℕ):ZMod 2)=0 := by decide
      rw [htwo,zero_mul,zero_add]
  unfold cnConst
  rw [Nat.cast_add,Nat.cast_add,h₂,choose_double_three,h₄,hc,add_zero]

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] in
private theorem cnConst_even_trace (m : ℕ) :
    (if cnConst (2*m)=1 then trK (1:K) else 0) = trK ((m:K)+((m/2:ℕ):K)) := by
  let j : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  have h (z : ZMod 2) : (if z=1 then trK (1:K) else 0)=trK (j z) := by
    have hz : z=0 ∨ z=1 := by revert z; decide
    rcases hz with rfl | rfl
    · simp [show (0:ZMod 2)≠1 by decide]
    · simp
  rw [h,cnConst_even,map_add,map_natCast,map_natCast]

/-- The arithmetic infinity sign is the trace of the same residue as the
signed literal norm, after adding the scalar's fourth coefficient. -/
theorem infinity_arithmetic_sign (E D : K[X]) (m d e : ℕ)
    (hE : E ≠ 0) (hD : D ≠ 0) (hm : E.natDegree=m) (hd : D.natDegree=d)
    (hrel : m=d+e+1) :
    Char2Chowla.Part27a2B.infSignK E D =
      Char2Chowla.Part1.signZ2 (trK (evenInfinityResidue e E.reverse D.reverse +
        (m:K)*oddInfinityResidue e E.reverse D.reverse + (m:K)*(d:K) +
        ((m/2:ℕ):K))) := by
  have hg : (E^2+X*D^2).natDegree=2*m := by
    have he : (E^2).natDegree=2*m := by rw [natDegree_pow',hm]; exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hE)
    have hD' : (D^2).natDegree=2*d := by rw [natDegree_pow',hd]; exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hD)
    have hx : (X*D^2).natDegree=1+2*d := by
      rw [natDegree_mul X_ne_zero (pow_ne_zero _ hD),natDegree_X,hD']
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hx,he]; omega),he]
  rw [infSignK_eq_explicit E D m d e hE hD hm hd hrel]
  rw [hg,cnConst_even_trace, Nat.cast_mul]
  have h2Z : ((2:ℕ):ZMod 2)=0 := by decide
  rw [h2Z,zero_mul,zero_add,← map_add]
  congr 2
  have h2K : (2:K)=0 := CharTwo.two_eq_zero
  linear_combination (m:K)*h2K

omit [Fintype K] in
/-- Over the length-three Witt ring the sign correction adds half the
degree to the normalized local fourth coefficient. -/
theorem signed_w3_local_scalar (m l : ℕ) (hl : Odd l) (s : W3 K) :
    (-1:W3 K)^m*(1-2*(m:W3 K))^l*(1+4*s) =
      1+4*(s+((m/2:ℕ):W3 K)) := by
  rw [signed_reciprocal_scalar (w3_eight_eq_zero K) m l hl]
  linear_combination (2*((m/2:ℕ):W3 K)*s)*(w3_eight_eq_zero K)

/-- The normalized signed infinity norm and the arithmetic infinity sign
share the same fourth-coefficient bit. This is a local statement; it
does not require a global resultant factorization. -/
theorem w3_signed_infinity_norm_phase (E D : (W3 K)[X]) (m d e : ℕ) (hrel : m=d+e+1)
    (hE : E.natDegree ≤ m) (hD : D.natDegree ≤ d)
    (hEr : (E.map (w3Residue K)).natDegree=m)
    (hDr : (D.map (w3Residue K)).natDegree=d)
    (hE0 : E.map (w3Residue K) ≠ 0) (hD0 : D.map (w3Residue K) ≠ 0) :
    let rho := w3Residue K
    let g := E^2+X*D^2
    ∃ F H : (W3 K)[X], F.Monic ∧ F.map rho=X^(2*e+1) ∧
      g.derivative.reflect (2*m-1)=F*H ∧
      ∃ s : W3 K,
        Char2Chowla.Part27a2B.infSignK (E.map rho) (D.map rho) =
          Char2Chowla.Part1.signZ2 (trK (rho s)) ∧
        (-1:W3 K)^m * Algebra.norm (W3 K) (AdjoinRoot.mk F (g.reflect (2*m))) =
          (Algebra.norm (W3 K) (AdjoinRoot.mk F (E.reflect m)))^2*(1+4*s) := by
  intro rho g
  obtain ⟨F,H,hF,hFr,hfact,s,hs,hn⟩ :=
    SuperPolyChar2.Part50CompanionTrace.w3_infinity_norm_phase E D m d e hrel hE hD hEr hDr hE0 hD0
  refine ⟨F,H,hF,hFr,hfact,s+((m/2:ℕ):W3 K),?_,?_⟩
  · change rho s = _ at hs
    have hsr : rho (s+((m/2:ℕ):W3 K)) = rho s+((m/2:ℕ):K) := by
      rw [map_add,map_natCast]
    rw [infinity_arithmetic_sign (E.map rho) (D.map rho) m d e hE0 hD0 hEr hDr hrel,hsr,hs]
  · rw [hn]
    let u := (Algebra.norm (W3 K) (AdjoinRoot.mk F (E.reflect m)))^2
    let v := (1-2*(m:W3 K))^(2*e+1)
    have hl : Odd (2*e+1) := ⟨e,rfl⟩
    calc
      (-1:W3 K)^m*(u*v*(1+4*s)) = u*((-1:W3 K)^m*v*(1+4*s)) := by ring
      _ = _ := by rw [signed_w3_local_scalar m (2*e+1) hl s]

end SuperPolyChar2.Part50Mod8SignNormalization
