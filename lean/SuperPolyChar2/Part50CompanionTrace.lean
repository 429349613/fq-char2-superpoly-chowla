import SuperPolyChar2.Part50Mod8NormBridge
import SuperPolyChar2.Part50FiniteBridge
import SuperPolyChar2.Part50InfinityBridge

/-! # Multiplication traces in the monic quotient -/

namespace SuperPolyChar2.Part50CompanionTrace

open Polynomial
open scoped Matrix

variable {R : Type*} [CommRing R]

theorem leftMulMatrix_root_eq_companion (f : R[X]) (hf : f.Monic) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hf) (AdjoinRoot.mk f X) =
      Char2Chowla.Part11.companionMat f := by
  classical
  nontriviality R
  ext i j
  rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  change (AdjoinRoot.powerBasisAux' hf).repr
    (AdjoinRoot.mk f X * (AdjoinRoot.powerBasisAux' hf) j) i = _
  have hb : (AdjoinRoot.powerBasisAux' hf) j = AdjoinRoot.mk f (X ^ (j : ℕ)) := by
    have h := (AdjoinRoot.powerBasis' hf).basis_eq_pow j
    change _ = AdjoinRoot.mk f X ^ (j : ℕ) at h
    rw [← map_pow] at h
    exact h
  rw [hb, ← map_mul, ← pow_succ', AdjoinRoot.powerBasisAux'_repr_apply_to_fun,
    AdjoinRoot.modByMonicHom_mk, Char2Chowla.Part11.companionMat_apply_ite]
  by_cases hj : (j : ℕ) + 1 = f.natDegree
  · have hi : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
    have hj' : (j : ℕ) = f.natDegree - 1 := by omega
    have hd : X ^ f.natDegree %ₘ f = X ^ f.natDegree - f := by
      have hlt : (X ^ f.natDegree - f).degree < f.degree := by
        apply degree_sub_lt_right _ hf.ne_zero
        · simp [hf.leadingCoeff]
        · rw [degree_X_pow, degree_eq_natDegree hf.ne_zero]
      conv_lhs => rw [show (X ^ f.natDegree : R[X]) = (X ^ f.natDegree - f) + f by ring]
      have hh := (modByMonic_eq_self_iff hf).mpr hlt
      rw [add_modByMonic, modByMonic_self, add_zero, hh]
      exact hf
    rw [hj, hd, ite_eq_right (by omega), ite_eq_left hj', coeff_sub, coeff_X_pow, ite_eq_right (by omega),
      zero_sub]
  · have hlt : (j : ℕ) + 1 < f.natDegree := by omega
    have hj' : (j : ℕ) ≠ f.natDegree - 1 := by omega
    have hh : (X ^ ((j : ℕ) + 1) : R[X]) %ₘ f = X ^ ((j : ℕ) + 1) := by
      apply (modByMonic_eq_self_iff hf).mpr
      rw [degree_X_pow, degree_eq_natDegree hf.ne_zero]
      exact_mod_cast hlt
    rw [hh]
    by_cases hi : (i : ℕ) = (j : ℕ) + 1 <;> simp [coeff_X_pow, hi, hj']

theorem leftMulMatrix_mk_eq_aeval (f h : R[X]) (hf : f.Monic) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hf) (AdjoinRoot.mk f h) =
      Polynomial.aeval (Char2Chowla.Part11.companionMat f) h := by
  let b := AdjoinRoot.powerBasisAux' hf
  have hm : (AdjoinRoot.mk f : R[X] →+* AdjoinRoot f) =
      (Polynomial.aeval (AdjoinRoot.mk f X)).toRingHom := by
    ext r <;> simp [AdjoinRoot.algebraMap_eq]
  rw [hm, ← leftMulMatrix_root_eq_companion f hf]
  exact (Polynomial.aeval_algHom_apply (Algebra.leftMulMatrix b) _ _).symm

theorem quotient_trace_eq_residue (f h : R[X]) (hf : f.Monic)
    (hdeg : 1 ≤ f.natDegree) :
    Matrix.trace (Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hf) (AdjoinRoot.mk f h)) =
      ((h * f.derivative) %ₘ f).coeff (f.natDegree - 1) := by
  rw [leftMulMatrix_mk_eq_aeval f h hf, Char2Chowla.Part11.euler_trace_formula_companion hf hdeg,
    mul_comm h]

/-- Algebraic normalization of the reciprocal quotient. Here w is the
reversed lower-degree term divided by the square of the leading term.
The scalar 1-2m is retained, including for odd m. -/
theorem reciprocal_normalization (m d y z w : R) (h8 : (8:R)=0)
    (h : (1+2*d-2*z)*w = -2*(m-y)) :
    1+w = (1-2*m)*(1+2*y+4*(m*y+(m-y)*(d-z))) := by
  linear_combination (1-2*(d-z)+4*(d-z)^2)*h +
    (-(d-z)^3*w-(d-z)^2*(m-y)+m*(m*y+(m-y)*(d-z)))*h8

theorem reflect_derivative_ring (f : R[X]) (m : ℕ) (hm : f.natDegree ≤ m) :
    f.derivative.reflect (m-1) =
      C (m : R)*f.reflect m - X*(f.reflect m).derivative := by
  ext n
  by_cases hn : n < m
  · have h1 : n ≤ m-1 := by omega
    have h2 : n ≤ m := by omega
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le h1, Polynomial.coeff_derivative,
      coeff_sub, coeff_C_mul, Polynomial.coeff_reflect, Polynomial.revAt_le h2]
    have hmul : (X * (reflect m f).derivative).coeff n =
        (n : R) * f.coeff (m-n) := by
      cases n with
      | zero => simp
      | succ n =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_reflect,
          Polynomial.revAt_le (by omega), Nat.cast_succ]
        ring
    have hh : (((m-1-n : ℕ) : R) + 1) = (m:R) - (n:R) := by
      rw [← Nat.cast_succ, show (m-1-n).succ = m-n by omega, Nat.cast_sub h2]
    rw [hmul, hh, show m-1-n+1=m-n by omega]
    ring
  · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt hn) with heq | hgt
    · subst n
      have hD : (f.derivative.reflect (m-1)).coeff m = 0 := by
        by_cases hm0 : m=0
        · subst m
          have hfc : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hm
          rw [hfc, Polynomial.derivative_C, Polynomial.reflect_zero, coeff_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_reflect_le.trans
            (max_le le_rfl ((Polynomial.natDegree_derivative_le f).trans (by omega)))).trans_lt (by omega))
      rw [hD, coeff_sub, coeff_C_mul, Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self]
      cases m with
      | zero => simp
      | succ m =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_reflect,
          Polynomial.revAt_le le_rfl, Nat.sub_self, Nat.cast_succ]
        ring
    · have hD : (f.derivative.reflect (m-1)).coeff n = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_reflect_le.trans
          (max_le le_rfl ((Polynomial.natDegree_derivative_le f).trans (by omega)))).trans_lt (by omega))
      have hF : (f.reflect m).natDegree ≤ m := Polynomial.natDegree_reflect_le.trans (max_le le_rfl hm)
      have hR : (f.reflect m).coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hmul : (X * (reflect m f).derivative).coeff n = 0 := by
        cases n with
        | zero => simp
        | succ n => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, hR, zero_mul]
      rw [hD, coeff_sub, coeff_C_mul, hR, hmul, mul_zero, sub_zero]



/-- Reciprocal identities before reduction, with the odd reciprocal
length determined by the original two degree bounds. -/
theorem reflected_split_exact (E D : R[X]) (m d e : ℕ)
    (hm : E.natDegree ≤ m) (hd : D.natDegree ≤ d) (hrel : m=d+e+1) :
    let r := E.reflect m
    let q := D.reflect d
    let l := 2*e+1
    let g := E^2 + X*D^2
    g.reflect (2*m) = r^2+X^l*q^2 ∧ g.derivative.reflect (2*m-1) =
      X^l*q^2+C 2*(C (m:R)*r^2-X*r*r.derivative+
        X^l*(C (d:R)*q^2-X*q*q.derivative)) := by
  intro r q l g
  have hlen : 2*m=(l+1)+(d+d) := by dsimp [l]; omega
  have hEd : (E^2).natDegree ≤ m+m := by simpa only [pow_two] using natDegree_mul_le_of_le hm hm
  have hDd : (D^2).natDegree ≤ d+d := by simpa only [pow_two] using natDegree_mul_le_of_le hd hd
  have hX : (X:R[X]).natDegree ≤ l+1 := natDegree_X_le.trans (by omega)
  have hGd : g.natDegree ≤ 2*m := by
    apply natDegree_add_le_of_degree_le
    · omega
    · exact (natDegree_mul_le_of_le hX hDd).trans (by omega)
  have hEr : (E^2).reflect (m+m)=r^2 := by
    simpa only [pow_two] using reflect_mul E E hm hm
  have hDr : (D^2).reflect (d+d)=q^2 := by
    simpa only [pow_two] using reflect_mul D D hd hd
  have hXr : (X:R[X]).reflect (l+1)=X^l := by
    calc
      (X:R[X]).reflect (l+1) = ((X:R[X])^1).reflect (l+1) := by rw [pow_one]
      _ = X^l := by rw [reflect_monomial,revAt_le (by omega),Nat.add_sub_cancel]
  have hgr : g.reflect (2*m)=r^2+X^l*q^2 := by
    dsimp [g]
    rw [reflect_add, show 2*m=m+m by omega, hEr, ← show 2*m=m+m by omega,
      hlen, reflect_mul _ _ hX hDd, hXr,hDr]
  refine ⟨hgr,?_⟩
  rw [reflect_derivative_ring g (2*m) hGd, hgr, derivative_add, derivative_mul, derivative_pow,
    derivative_pow, derivative_pow, derivative_X, mul_one, Nat.cast_mul, Nat.cast_ofNat,map_mul]
  have hx : X*(X:R[X])^(l-1)=X^l := by
    rw [← pow_succ',Nat.sub_add_cancel (by dsimp [l]; omega : 1≤l)]
  have hxterm : X*(C (l:R)*X^(l-1)*q^2)=C (l:R)*X^l*q^2 := by
    calc
      _ = C (l:R)*(X*X^(l-1))*q^2 := by ring
      _ = _ := by rw [hx]
  simp only [mul_add,hxterm]
  rw [show ((l:ℕ):R)=2*(e:R)+1 by
    dsimp [l]; push_cast; ring, show (m:R)=(d:R)+(e:R)+1 by rw [hrel,Nat.cast_add,Nat.cast_add,Nat.cast_one]]
  simp only [map_add,map_mul,map_one,Nat.reduceSub,pow_one]
  rw [show (C (2:R):R[X])=2 by rw [map_ofNat]]
  ring

section Witt

open SuperPolyChar2.Part50Mod8Hensel
open SuperPolyChar2.Part50Mod8NormBridge
open SuperPolyChar2.Part50FiniteBridge
open Char2Chowla.Part27a2A

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] in
/-- The zero-carry readout of the actual quotient norm, with the divided
derivative of the lifted monic factor. -/
theorem w3_norm_dividedEuler (F P A₁ A₂ t : (W3 K)[X]) (e : ℕ)
    (hF : F.Monic) (hdeg : 1 ≤ F.natDegree)
    (hfac : F=P^(2*e)+C 2*A₁+C 4*A₂) :
    let rho := w3Residue K
    let U := C (e:K)*(P.map rho)^(2*e-1)*(P.map rho).derivative+
      (A₁.map rho).derivative
    ∃ s : W3 K, (Algebra.norm (W3 K) (1 - 2 * AdjoinRoot.mk F t)) = 1 + 4*s ∧
      rho s = resInfK (((t.map rho)+(t.map rho)^2)*U) ((P.map rho)^(2*e)) := by
  intro rho U
  let M := Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hF) (-AdjoinRoot.mk F t)
  obtain ⟨a,ha,har⟩ := finiteHensel_dividedEulerTrace rho F P A₁ A₂ (-t) e hF hdeg hfac
  obtain ⟨b,hb,hbr⟩ := finiteHensel_dividedEulerTrace rho F P A₁ A₂ ((-t)^2) e hF hdeg hfac
  have ha' : M.trace = 2*a := by
    simpa only [M, ← map_neg, leftMulMatrix_mk_eq_aeval F _ hF] using ha
  have hb' : (M*M).trace = 2*b := by
    simpa only [M, ← map_neg, ← map_mul, ← pow_two, leftMulMatrix_mk_eq_aeval F _ hF]
      using (by rw [map_pow] at hb; exact hb :
        (Polynomial.aeval (Char2Chowla.Part11.companionMat F) (-t)^2).trace = 2*b)
  refine ⟨a-b, ?_, ?_⟩
  · rw [norm_one_sub_two F hF _ (w3_eight_eq_zero K)]
    exact (det_one_add_two_mul M (w3_eight_eq_zero K)).symm.trans
      (det_zero_carry M (w3_eight_eq_zero K) a b ha' hb')
  have hneg (p : K[X]) : -p = p := by
    have h2 : (2 : K[X]) = 0 := by
      rw [← map_ofNat C, CharTwo.two_eq_zero, map_zero]
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← two_mul, h2, zero_mul]
  have hsub (x y : K) : x-y=x+y := by
    have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
    have hy : -y = y := neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, h2, zero_mul])
    rw [sub_eq_add_neg, hy]
  rw [map_sub, har, hbr]
  simp only [Polynomial.map_neg, Polynomial.map_pow, hneg, hsub, add_mul, resInfK_add_left, U]

omit [Fintype K] in
private theorem derivative_derivative_charTwo (p : K[X]) : p.derivative.derivative=0 := by
  ext n
  rw [coeff_derivative, coeff_derivative, coeff_zero, mul_assoc]
  simp only [← Nat.cast_succ]
  have h2K : (2 : K) = 0 := CharTwo.two_eq_zero
  by_cases h : n % 2 = 0
  · have hn : n+1+1=2*(n/2+1) := by omega
    have hz : ((n+1+1 : ℕ) : K)=0 := by
      rw [hn, Nat.cast_mul, Nat.cast_ofNat, h2K, zero_mul]
    rw [hz, zero_mul, mul_zero]
  · have hn : n+1=2*(n/2+1) := by omega
    have hz : ((n+1 : ℕ) : K)=0 := by
      rw [hn, Nat.cast_mul, Nat.cast_ofNat, h2K, zero_mul]
    rw [hz, mul_zero, mul_zero]

omit [Fintype K] in
private theorem finite_factor_divided_derivative (r q E A B b : K[X])
    (hAB : q^2*A+r^2*B=E*E.derivative+X*(r*q)*(r*q).derivative)
    (hb : r^2 ∣ q*b-1) :
    AdjoinRoot.mk (r^2) A.derivative =
      AdjoinRoot.mk (r^2) (b^2*(E.derivative^2+(r*q)*(r*q).derivative+
        X*(r*q).derivative^2)) := by
  let D := r*q
  let m := AdjoinRoot.mk (r^2)
  have h2 : (2 : K[X]) = 0 := by
    rw [← map_ofNat C, CharTwo.two_eq_zero, map_zero]
  have hsd (p : K[X]) : (p^2).derivative = 0 := by
    rw [derivative_pow, Nat.cast_ofNat, map_ofNat, h2, zero_mul, zero_mul]
  have h := congrArg (fun p : K[X] => m p.derivative) hAB
  change m ((q^2*A+r^2*B).derivative) =
    m ((E*E.derivative+X*D*D.derivative).derivative) at h
  have hm0 : m (r^2) = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
  have hmb0 : m (q*b-1) = 0 := AdjoinRoot.mk_eq_zero.mpr hb
  have hmb : m q*m b=1 := by
    rw [map_sub,map_mul,map_one,sub_eq_zero] at hmb0
    exact hmb0
  simp only [map_add, derivative_mul, hsd, derivative_derivative_charTwo, zero_mul, zero_add,
    mul_zero, add_zero, derivative_X, one_mul, add_mul,
    map_mul, hm0] at h
  rw [map_pow] at h
  have h' := congrArg (fun x : AdjoinRoot (r^2) => (m b)^2*x) h
  rw [← mul_assoc, ← mul_pow, mul_comm (m b), hmb, one_pow, one_mul] at h'
  simpa only [D, map_mul, map_add, map_pow, pow_two, mul_assoc, add_assoc] using h'

/-- The literal normalized mod-eight norm at the Hensel lift of a finite
prime power has fourth coefficient given by the explicit finite residue. -/
theorem w3_finite_primePower_norm_phase (E P Q : (W3 K)[X]) (e : ℕ)
    (hP : P.Monic) (he : 0 < e) (hPdeg : 1 ≤ P.natDegree)
    (hPQ : IsCoprime (P.map (w3Residue K)) (Q.map (w3Residue K)))
    (hEP : IsCoprime (E.map (w3Residue K)) (P.map (w3Residue K)))
    (b : K[X]) (hb : ((P.map (w3Residue K))^e)^2 ∣ Q.map (w3Residue K)*b-1) :
    let rho := w3Residue K
    let G := E^2+X*(P^e*Q)^2
    ∃ F H : (W3 K)[X], F.Monic ∧ F.map rho=(P.map rho)^(2*e) ∧
      derivative G=F*H ∧ ∃ a : K[X], ((P.map rho)^e)^2 ∣ E.map rho*a-1 ∧
      ∃ s : W3 K, rho s = finiteZeroCarryResidue ((P.map rho)^e) (Q.map rho) (E.map rho) a b ∧
        Algebra.norm (W3 K) (AdjoinRoot.mk F G) =
          (Algebra.norm (W3 K) (AdjoinRoot.mk F E))^2*(1+4*s) := by
  intro rho G
  let D := P^e*Q
  let r := (P.map rho)^e
  let q := Q.map rho
  let v := E.map rho
  obtain ⟨A₁,A₂,B₁,B₂,_,_,hF,hGH,hAB⟩ :=
    w3_finite_derivative_first_correction K E P Q e hP hPQ
  let F := P^(2*e)+(C (2:W3 K)*A₁+C (4:W3 K)*A₂)
  let H := Q^2+(C (2:W3 K)*B₁+C (4:W3 K)*B₂)
  change F.Monic at hF
  change derivative G=F*H at hGH
  have h2 : rho (2:W3 K)=0 := by rw [map_ofNat]; exact CharTwo.two_eq_zero
  have h4 : rho (4:W3 K)=0 := by
    rw [show (4:W3 K)=2*2 by ring,map_mul,h2,zero_mul]
  have hFmap : F.map rho=(P.map rho)^(2*e) := by
    simp only [F, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C,
      h2,h4,C_0,zero_mul,add_zero]
  have hr2 : r^2=(P.map rho)^(2*e) := by rw [Nat.mul_comm, pow_mul]
  have hdeg : 1 ≤ F.natDegree := by
    rw [← hF.natDegree_map rho, hFmap, (hP.map rho).natDegree_pow, hP.natDegree_map rho]
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have hcop : IsCoprime (E.map rho) (F.map rho) := by
    rw [hFmap]
    exact hEP.pow_right
  obtain ⟨u,hu⟩ := w3_quotient_inverse K F E hcop
  obtain ⟨U,rfl⟩ := (AdjoinRoot.mk_surjective (g:=F)) u
  let a := U.map rho
  have hau : F ∣ E*U-1 := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [map_sub,map_mul,map_one,hu,sub_self]
  have ha : r^2 ∣ v*a-1 := by
    rw [hr2, ← hFmap]
    simpa only [v,a,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_one] using
      Polynomial.map_dvd rho hau
  let t := X*E.derivative*U+X^2*D*D.derivative*U^2
  have ht : correction F E D (AdjoinRoot.mk F U)=AdjoinRoot.mk F t := by
    simp only [correction,t,map_add,map_mul,map_pow]
  obtain ⟨s,hs,hsr⟩ := w3_norm_dividedEuler F P A₁ A₂ t e hF hdeg (by dsimp [F]; ring)
  refine ⟨F,H,hF,hFmap,hGH,a,ha,s,?_,?_⟩
  · have hD : D.map rho=r*q := by simp only [D,r,q,Polynomial.map_mul,Polynomial.map_pow]
    have htmap : t.map rho = X*v.derivative*a+X^2*(r*q)*(r*q).derivative*a^2 := by
      simp only [t,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow, map_X,
        ← derivative_map, hD,v,a]
    have hAB' : q^2*A₁.map rho+r^2*B₁.map rho=v*v.derivative+X*(r*q)*(r*q).derivative := by
      change q^2*A₁.map rho+(P.map rho)^(2*e)*B₁.map rho=
        (E*E.derivative+X*D*D.derivative).map rho at hAB
      simpa only [v,hr2,Polynomial.map_mul,Polynomial.map_add,map_X,
        ← derivative_map,hD] using hAB
    rw [htmap, ← hr2, ← show r*r.derivative =
      C (e:K)*(P.map rho)^(2*e-1)*(P.map rho).derivative by
        simpa only [r,C_eq_natCast] using primePower_derivative_factor (P.map rho) e he] at hsr
    let y := X*v.derivative*a+X^2*(r*q)*(r*q).derivative*a^2
    change rho s = resInfK ((y+y^2)*(r*r.derivative+(A₁.map rho).derivative)) (r^2) at hsr
    rw [hsr]
    change _ = resInfK ((y+y^2)*(r*r.derivative+b^2*(v.derivative^2+
      (r*q)*(r*q).derivative+X*(r*q).derivative^2))) (r^2)
    apply resInfK_eq_of_dvd_sub
    apply AdjoinRoot.mk_eq_zero.mp
    rw [map_sub, sub_eq_zero]
    have hl := finite_factor_divided_derivative r q v _ _ b hAB' hb
    simp only [map_mul,map_add,map_pow] at hl ⊢
    rw [hl]
  · have hd : F ∣ derivative (E^2+X*D^2) := ⟨H,hGH⟩
    change Algebra.norm (W3 K) (AdjoinRoot.mk F (E^2+X*D^2)) = _
    rw [norm_split_eq_mul_correction F E D hF hd _ hu, ht, hs]

omit [Fintype K] in
/-- The half trace at an odd-length reciprocal factor. The chosen
multiplication polynomial has zero constant term, i.e. it is X times V. -/
theorem w3_reciprocal_divided_trace (F A B V : (W3 K)[X]) (l : ℕ)
    (hF : F.Monic) (hdeg : F.natDegree = l) (hl : 0 < l)
    (hfac : F = X^l+C 2*A+C 4*B) :
    let rho := w3Residue K
    ∃ a : W3 K,
      Matrix.trace (Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hF)
        (AdjoinRoot.mk F (X*V))) = 2*a ∧
      rho a = (((V.map rho)*(X*(A.map rho).derivative-
        C (l:K)*A.map rho)) %ₘ X^l).coeff (l-1) := by
  intro rho
  let U := V*(X*A.derivative-C (l:W3 K)*A)+C 2*V*(X*B.derivative-C (l:W3 K)*B)
  have hx : X*(X: (W3 K)[X])^(l-1)=X^l := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ l)]
  have hd : derivative F = C (l:W3 K)*X^(l-1)+C 2*A.derivative+C 4*B.derivative := by
    simp only [hfac, derivative_add, derivative_pow, derivative_mul, derivative_C, zero_mul,
      zero_add, derivative_X,mul_one]
  have heq : (X*V)*derivative F = (C (l:W3 K)*V)*F + C 2*U := by
    rw [hd,hfac]
    rw [show (4:W3 K)=2*2 by ring, map_mul]
    dsimp [U]
    have hh : (X*V)*(C (l:W3 K)*X^(l-1))=C (l:W3 K)*V*X^l := by
      rw [← hx]
      ring
    rw [mul_add,mul_add,hh]
    ring
  have h2 : rho (2:W3 K)=0 := by rw [map_ofNat]; exact CharTwo.two_eq_zero
  have h4 : rho (4:W3 K)=0 := by
    rw [show (4:W3 K)=2*2 by ring,map_mul,h2,zero_mul]
  have hfm : F.map rho = X^l := by
    rw [hfac]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      map_X,map_C,h2,h4,C_0,zero_mul,add_zero]
  have hu : U.map rho = (V.map rho)*(X*(A.map rho).derivative-C (l:K)*A.map rho) := by
    simp only [U,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_add,
      map_X,map_C,map_natCast,← derivative_map,h2,C_0,zero_mul,add_zero]
    rw [← C_eq_natCast, map_C, map_natCast, C_eq_natCast]
  refine ⟨(U %ₘ F).coeff (l-1), ?_, ?_⟩
  · have hn : 1 ≤ F.natDegree := by omega
    rw [quotient_trace_eq_residue F (X*V) hF hn, heq,
      ← Char2Chowla.Part11.resInf_eq_coeff hn, Char2Chowla.Part11.resInf_add]
    have hz : Char2Chowla.Part11.resInf ((C (l:W3 K)*V)*F) F = 0 := by
      rw [Char2Chowla.Part11.resInf_eq_coeff hn,
        (modByMonic_eq_zero_iff_dvd hF).mpr (dvd_mul_left _ _), coeff_zero]
    rw [hz,zero_add,← Polynomial.smul_eq_C_mul, Char2Chowla.Part11.resInf_smul,
      Char2Chowla.Part11.resInf_eq_coeff hn,hdeg]
  · rw [← coeff_map, Polynomial.map_modByMonic rho hF, hu,hfm]

omit [Fintype K] in
/-- Adding four times a multiplication operator contributes its ordinary
trace to the fourth coefficient, without changing the zero-carry halves. -/
theorem w3_norm_one_add_two_add_four (F : (W3 K)[X]) (hF : F.Monic)
    (y z : AdjoinRoot F)
    (a b : W3 K)
    (ha : (Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hF) y).trace = 2*a)
    (hb : ((Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hF) y)^2).trace = 2*b) :
    Algebra.norm (W3 K) (1+2*y+4*z) =
      1+4*(a-b+(Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hF) z).trace) := by
  let M := Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hF) y
  let N := Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hF) z
  have h8 := w3_eight_eq_zero K
  have h8A : (8 : AdjoinRoot F)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.of F) h8
  have hy : Algebra.norm (W3 K) (1+2*y)=1+4*(a-b) := by
    have h := norm_one_sub_two F hF (-y) h8
    rw [neg_neg, mul_neg, sub_neg_eq_add] at h
    exact h.trans ((det_one_add_two_mul M h8).symm.trans
      (det_zero_carry M h8 a b ha (by simpa only [pow_two] using hb)))
  have hz : Algebra.norm (W3 K) (1+4*z)=1+4*N.trace := by
    let B := (2:W3 K) • N
    have hB : B.trace=2*N.trace := Matrix.trace_smul _ _
    have hBB : (B*B).trace=2*(2*(N*N).trace) := by
      simp only [B,smul_mul_smul_comm,Matrix.trace_smul,smul_eq_mul]
      ring
    have h := det_zero_carry B h8 N.trace (2*(N*N).trace) hB hBB
    have h4 : (4:AdjoinRoot F)=2*2 := by ring
    have hm := norm_one_sub_two F hF (-(2*z)) h8
    rw [neg_neg,mul_neg,sub_neg_eq_add,← mul_assoc,← h4] at hm
    have hm' : Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hF) (2*z)=B := by
      rw [map_mul,map_ofNat,show (2 : Matrix (Fin F.natDegree) (Fin F.natDegree) (W3 K))=1+1
        by norm_num,add_mul,one_mul,← two_smul (W3 K)]
    rw [hm'] at hm
    rw [hm, ← det_one_add_two_mul B h8,h]
    linear_combination -(N*N).trace*h8
  have hmul : 1+2*y+4*z=(1+2*y)*(1+4*z) := by
    linear_combination -y*z*h8A
  rw [hmul,map_mul,hy,hz]
  linear_combination 2*(a-b)*N.trace*h8

private theorem coeff_modBy_X_pow {k : Type*} [CommRing k] (t : k[X])
    (n i : ℕ) (hi : i < n) :
    (t %ₘ X^n).coeff i = t.coeff i := by
  have hdiv : X^n ∣ t-t %ₘ X^n := by
    rw [modByMonic_eq_sub_mul_div, sub_sub_cancel]
    exact dvd_mul_right _ _
  obtain ⟨u,hu⟩ := hdiv
  have h := congrArg (fun p : k[X] => p.coeff i) hu
  simp only [coeff_sub,coeff_X_pow_mul',ite_eq_right (not_le_of_gt hi)] at h
  exact (sub_eq_zero.mp h).symm

omit [Fintype K] in
/-- Fourth-coefficient readout of the normalized determinant on an odd
reciprocal factor, in terms of the two divided trace residues. -/
theorem w3_reciprocal_norm_phase (F A B V Z : (W3 K)[X]) (l : ℕ)
    (hF : F.Monic) (hdeg : F.natDegree = l) (hl : 0 < l)
    (hfac : F = X^l+C 2*A+C 4*B) :
    let rho := w3Residue K
    let U := X*(A.map rho).derivative - C (l:K)*A.map rho
    ∃ s : W3 K,
      Algebra.norm (W3 K) (1+2*AdjoinRoot.mk F (X*V)+4*AdjoinRoot.mk F Z) = 1+4*s ∧
      rho s = ((V.map rho+X*(V.map rho)^2)*U).coeff (l-1) +
        (l:K)*(Z.map rho).coeff 0 := by
  intro rho U
  obtain ⟨a,ha,har⟩ := w3_reciprocal_divided_trace F A B V l hF hdeg hl hfac
  obtain ⟨b,hb,hbr⟩ := w3_reciprocal_divided_trace F A B (X*V^2) l hF hdeg hl hfac
  have hb' : ((Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hF)
      (AdjoinRoot.mk F (X*V)))^2).trace = 2*b := by
    rw [← map_pow, ← map_pow, show (X*V)^2=X*(X*V^2) by ring]
    exact hb
  let tr := (Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hF)
    (AdjoinRoot.mk F Z)).trace
  have htr : rho tr = (l:K)*(Z.map rho).coeff 0 := by
    have h2 : rho (2:W3 K)=0 := by rw [map_ofNat]; exact CharTwo.two_eq_zero
    have h4 : rho (4:W3 K)=0 := by rw [show (4:W3 K)=2*2 by ring,map_mul,h2,zero_mul]
    have hfm : F.map rho = X^l := by
      rw [hfac]
      simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
        h2,h4,C_0,zero_mul,add_zero]
    dsimp [tr]
    rw [quotient_trace_eq_residue F Z hF (by omega), hdeg, ← coeff_map,
      Polynomial.map_modByMonic rho hF, Polynomial.map_mul, ← derivative_map, hfm,
      derivative_pow, derivative_X,mul_one, coeff_modBy_X_pow _ _ _ (by omega)]
    rw [show Z.map rho * (C (l:K)*X^(l-1)) = C (l:K)*(X^(l-1)*Z.map rho) by ring,
      coeff_C_mul, coeff_X_pow_mul', ite_eq_left (le_refl _), Nat.sub_self]
  refine ⟨a-b+tr, w3_norm_one_add_two_add_four F hF _ _ a b ha hb', ?_⟩
  rw [map_add,map_sub,har,hbr,htr]
  dsimp only [rho,U]
  simp only [Polynomial.map_mul,Polynomial.map_pow,map_X,coeff_modBy_X_pow _ _ _ (by omega : l-1<l),
    add_mul,coeff_add, sub_eq_add_neg]
  have h2 : (2:K)=0 := CharTwo.two_eq_zero
  have hneg (x : K) : -x=x := neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul,h2,zero_mul])
  rw [hneg]

private theorem w3_poly_two_dvd (p : (W3 K)[X]) (hp : p.map (w3Residue K)=0) :
    C (2:W3 K) ∣ p := by
  classical
  have hc (i : ℕ) : (2 : W3 K) ∣ p.coeff i := by
    apply w3_dvd_of_residue_zero K
    simpa only [coeff_map, coeff_zero] using congrArg (fun f : K[X] => f.coeff i) hp
  refine ⟨∑ i ∈ p.support, monomial i (Classical.choose (hc i)), ?_⟩
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [coeff_C_mul,finsetSum_coeff]
  simp only [coeff_monomial,Finsupp.single_apply,Finset.sum_ite_eq']
  by_cases hi : i ∈ p.support
  · rw [ite_eq_left hi]
    exact Classical.choose_spec (hc i)
  · rw [ite_eq_right hi,mul_zero]
    exact not_ne_iff.mp (fun h => hi (mem_support_iff.mpr h))

/-- Two Hensel steps at the reciprocal prime, retaining the first
correction data. The input L is written as its unperturbed factorization
plus twice the explicitly specified polynomial J. -/
theorem w3_reciprocal_factor_first_correction (L Q J : (W3 K)[X]) (l : ℕ)
    (hL : L=X^l*Q^2+C 2*J)
    (hcop : IsCoprime (X^l : K[X]) ((Q.map (w3Residue K))^2)) :
    let rho := w3Residue K
    ∃ A B C₁ C₂ : (W3 K)[X],
      let F := X^l+C 2*A+C 4*B
      F.Monic ∧ F.natDegree=l ∧ L=F*(Q^2+(C 2*C₁+C 4*C₂)) ∧
      A.map rho*(Q.map rho)^2+X^l*C₁.map rho = J.map rho := by
  intro rho
  have : Nontrivial (W3 K) := (w3Residue_surjective K).nontrivial
  obtain ⟨u,v,huv⟩ := hcop
  obtain ⟨u₁,hu⟩ := Polynomial.map_surjective rho (w3Residue_surjective K) u
  obtain ⟨v₁,hv⟩ := Polynomial.map_surjective rho (w3Residue_surjective K) v
  have hred : (u₁*X^l+v₁*Q^2-1).map rho=0 := by
    simp only [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      map_X,Polynomial.map_one,hu,hv]
    exact sub_eq_zero.mpr huv
  obtain ⟨D,hD⟩ := w3_poly_two_dvd _ hred
  have hbez : u₁*X^l+v₁*Q^2=1+C 2*D := by linear_combination hD
  obtain ⟨A,B,C₁,C₂,_,_,hm,_,hfac⟩ :=
    factorization_at_eight L (X^l) (Q^2) u₁ v₁ D J (monic_X_pow l)
      (w3_eight_eq_zero K) hL hbez
  let F := X^l+C 2*A+C 4*B
  have hF : F.Monic := by dsimp [F]; rw [add_assoc]; exact hm
  have h2 : rho (2:W3 K)=0 := by rw [map_ofNat]; exact CharTwo.two_eq_zero
  have h4 : rho (4:W3 K)=0 := by rw [show (4:W3 K)=2*2 by ring,map_mul,h2,zero_mul]
  have hFm : F.map rho = X^l := by
    simp only [F,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
      h2,h4,C_0,zero_mul,add_zero]
  have hdeg : F.natDegree=l := by rw [← hF.natDegree_map rho,hFm,natDegree_X_pow]
  refine ⟨A,B,C₁,C₂,hF,hdeg,?_,?_⟩
  · simpa only [add_assoc] using hfac
  · simpa only [Polynomial.map_pow,map_X] using
      w3_first_correction_residue K L (X^l) (Q^2) J A B C₁ C₂ hL hfac

omit [Fintype K] in
/-- At odd length the two half traces simplify to the derivative of the
linear perturbation times the first correction. -/
theorem reciprocal_half_trace_coeff (A V : K[X]) (l : ℕ) (hl : Odd l) :
    ((V+X*V^2)*(X*A.derivative-C (l:K)*A)).coeff (l-1) =
      (A*(X*V).derivative).coeff (l-1) := by
  have hpos : 0 < l := hl.pos
  have hl1 : (l:K)=1 := by
    obtain ⟨k,hk⟩ := hl
    rw [hk,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul,
      zero_add,Nat.cast_one]
  have h2 : (2:K)=0 := CharTwo.two_eq_zero
  have h2P : (2:K[X])=0 := by rw [← map_ofNat C,h2,map_zero]
  have hsq : ((X*V)^2).derivative=0 := by
    rw [derivative_pow,Nat.cast_ofNat,map_ofNat,h2P,zero_mul,zero_mul]
  let Y := X*V+(X*V)^2
  have hDer : (A*Y).derivative=A.derivative*Y+A*(X*V).derivative := by
    rw [derivative_mul]
    dsimp only [Y]
    rw [derivative_add,hsq,add_zero]
  have hd := congrArg (fun p : K[X] => p.coeff (l-1)) hDer
  rw [coeff_derivative,← Nat.cast_succ] at hd
  change (A*Y).coeff ((l-1)+1)*(((l-1)+1:ℕ):K)=_ at hd
  rw [Nat.sub_add_cancel (by omega : 1≤l),hl1,mul_one,coeff_add] at hd
  have hshift : (A*Y).coeff l = ((V+X*V^2)*A).coeff (l-1) := by
    rw [show A*Y=X*((V+X*V^2)*A) by dsimp [Y]; ring]
    simpa only [Nat.sub_add_cancel (by omega : 1≤l)] using
      (coeff_X_mul ((V+X*V^2)*A) (l-1))
  rw [hshift] at hd
  rw [hl1,C_1,one_mul,mul_sub,coeff_sub,show (V+X*V^2)*(X*A.derivative)=A.derivative*Y by
    dsimp [Y]; ring]
  linear_combination -hd - ((A*(X*V).derivative).coeff (l-1))*h2

omit [Fintype K] [CharP K 2] in
private theorem dvd_X_mul_derivative {p : K[X]} {l : ℕ} (hl : 0 < l)
    (hp : X^l ∣ p) : X^l ∣ X*p.derivative := by
  obtain ⟨c,rfl⟩ := hp
  refine ⟨C (l:K)*c+X*c.derivative, ?_⟩
  have hX : X*(X:K[X])^(l-1)=X^l := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤l)]
  rw [derivative_mul,derivative_pow,derivative_X,mul_one,mul_add]
  calc _ = C (l:K)*(X*X^(l-1))*c+X^l*(X*c.derivative) := by ring
    _ = _ := by rw [hX]; ring

omit [Fintype K] in
private theorem coeff_X_sq_at_odd_length (p : K[X]) {l : ℕ} (hl : Odd l) :
    (X*p^2).coeff (l-1)=0 := by
  obtain ⟨k,rfl⟩ := hl
  cases k with
  | zero => simp
  | succ n =>
    have h2 : (2:K)=0 := CharTwo.two_eq_zero
    have h2P : (2:K[X])=0 := by rw [← map_ofNat C,h2,map_zero]
    have hd : (p^2).derivative=0 := by
      rw [derivative_pow,Nat.cast_ofNat,map_ofNat,h2P,zero_mul,zero_mul]
    have hh := congrArg (fun p : K[X] => p.coeff (2*n)) hd
    have hcast : ((2*n+1 : ℕ):K)=1 := by
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,h2,zero_mul,zero_add,Nat.cast_one]
    rw [coeff_derivative,← Nat.cast_succ,hcast,mul_one,coeff_zero] at hh
    rw [show 2*(n+1)+1-1=(2*n+1)+1 by omega,coeff_X_mul,hh]

omit [Fintype K] in
/-- The two parity terms in the reciprocal phase, expressed with inverse
representatives modulo X^l. The X-times-square term has zero readout. -/
theorem reciprocal_phase_polynomial (r q a b A : K[X]) (m l : ℕ) (hl : Odd l)
    (ha : X^l ∣ r*a-1) (hb : X^l ∣ q*b-1)
    (hA : X^l ∣ A*q^2-(C (m:K)*r^2+X*r*r.derivative)) :
    (A*(X*(r.derivative*a)).derivative).coeff (l-1) =
      (C (m:K)*r*r.derivative*b^2).coeff (l-1) +
        (X^2*r.derivative^3*a*b^2).coeff (l-1) := by
  let k := AdjoinRoot.mk (X^l : K[X])
  have h2K : (2:K)=0 := CharTwo.two_eq_zero
  have h2P : (2:K[X])=0 := by rw [← map_ofNat C,h2K,map_zero]
  have h2 : (2:AdjoinRoot (X^l : K[X]))=0 := by
    simpa only [map_ofNat,map_zero] using congrArg k h2P
  have hra : k r*k a=1 := by
    have h := AdjoinRoot.mk_eq_zero.mpr ha
    rw [map_sub,map_mul,map_one,sub_eq_zero] at h
    exact h
  have hqb : k q*k b=1 := by
    have h := AdjoinRoot.mk_eq_zero.mpr hb
    rw [map_sub,map_mul,map_one,sub_eq_zero] at h
    exact h
  have hD : k X*k r.derivative*k a+k X*k r*k a.derivative=0 := by
    have h := AdjoinRoot.mk_eq_zero.mpr (dvd_X_mul_derivative hl.pos ha)
    rw [derivative_sub,derivative_one,sub_zero,derivative_mul,mul_add,map_add,map_mul,
      map_mul,map_mul] at h
    rw [map_mul] at h
    linear_combination h
  have hDa : k X*k a.derivative=k X*k r.derivative*(k a)^2 := by
    linear_combination k a*hD - k X*k a.derivative*hra - k X*k r.derivative*(k a)^2*h2
  have hA' : k A=(k (C (m:K))*(k r)^2+k X*k r*k r.derivative)*(k b)^2 := by
    have h := AdjoinRoot.mk_eq_zero.mpr hA
    simp only [map_sub,map_add,map_mul,map_pow,sub_eq_zero] at h
    linear_combination (k b)^2*h - k A*(k q*k b+1)*hqb
  let T := r.derivative*b
  let M := C (m:K)*r*r.derivative*b^2
  let N := X^2*r.derivative^3*a*b^2
  let O := C ((m:K)+1)*(X*T^2)
  have hc : k (A*(X*(r.derivative*a)).derivative)=k (M+N+O) := by
    rw [derivative_mul,derivative_X,one_mul,derivative_mul,derivative_derivative_charTwo,
      zero_mul,zero_add]
    dsimp only [M,N,O,T]
    simp only [map_add,map_mul,map_pow,map_one]
    have hY : k r.derivative*k a+k X*(k r.derivative*k a.derivative)=
        k r.derivative*k a+k X*(k r.derivative*k a)^2 := by
      linear_combination k r.derivative*hDa
    rw [hY,hA']
    linear_combination
      (k (C (m:K))*k r*k r.derivative*(k b)^2 +
        (k (C (m:K))+1)*k X*(k r.derivative)^2*(k b)^2 +
        (k X)^2*(k r.derivative)^3*k a*(k b)^2)*hra +
      k (C (m:K))*k X*(k r.derivative)^2*(k b)^2*(k r*k a)*hra
  have hdiv : X^l ∣ A*(X*(r.derivative*a)).derivative-(M+N+O) := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [map_sub,sub_eq_zero]
    exact hc
  obtain ⟨c,hc'⟩ := hdiv
  have h := congrArg (fun p : K[X] => p.coeff (l-1)) hc'
  have hn : ¬ l ≤ l-1 := by have := hl.pos; omega
  have hO : O.coeff (l-1)=0 := by
    rw [show O=C ((m:K)+1)*(X*T^2) by rfl, coeff_C_mul,
      coeff_X_sq_at_odd_length T hl,mul_zero]
  simp only [coeff_sub,coeff_add,coeff_X_pow_mul',ite_eq_right hn,hO,add_zero] at h
  exact sub_eq_zero.mp h

/-- The reflected expression on its actual monic Hensel factor, with
the odd-degree scalar retained and the fourth coefficient expressed
by the first lifted correction. -/
theorem w3_reciprocal_local_norm (R Q : (W3 K)[X]) (l m d : ℕ)
    (hl : Odd l)
    (hR : IsCoprime (R.map (w3Residue K)) (X^l))
    (hQ : IsCoprime (Q.map (w3Residue K)) (X^l)) :
    let rho := w3Residue K
    let J := C (m:W3 K)*R^2-X*R*R.derivative+
      X^l*(C (d:W3 K)*Q^2-X*Q*Q.derivative)
    let L := X^l*Q^2+C 2*J
    let G := R^2+X^l*Q^2
    ∃ A B C₁ C₂ : (W3 K)[X],
      let F := X^l+C 2*A+C 4*B
      F.Monic ∧ F.natDegree=l ∧ L=F*(Q^2+(C 2*C₁+C 4*C₂)) ∧
      ∃ a b : K[X], X^l ∣ R.map rho*a-1 ∧ X^l ∣ Q.map rho*b-1 ∧
      ∃ s : W3 K, rho s =
        (C (m:K)*(R.map rho)*(R.map rho).derivative*b^2).coeff (l-1) +
        (X^2*(R.map rho).derivative^3*a*b^2).coeff (l-1) + (m:K)*(d:K) ∧
        Algebra.norm (W3 K) (AdjoinRoot.mk F G) =
          (Algebra.norm (W3 K) (AdjoinRoot.mk F R))^2 * (1-2*(m:W3 K))^l * (1+4*s) := by
  intro rho J L G
  obtain ⟨A,B,C₁,C₂,hF,hdeg,hfac,hAB⟩ :=
    w3_reciprocal_factor_first_correction L Q J l rfl hQ.symm.pow_right
  let F := X^l+C (2:W3 K)*A+C 4*B
  change F.Monic at hF
  change F.natDegree=l at hdeg
  have h2 : rho (2:W3 K)=0 := by rw [map_ofNat]; exact CharTwo.two_eq_zero
  have h4 : rho (4:W3 K)=0 := by rw [show (4:W3 K)=2*2 by ring,map_mul,h2,zero_mul]
  have hFm : F.map rho = X^l := by
    simp only [F,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
      h2,h4,C_0,zero_mul,add_zero]
  obtain ⟨u,hu⟩ := w3_quotient_inverse K F R (hFm ▸ hR)
  obtain ⟨v,hv⟩ := w3_quotient_inverse K F Q (hFm ▸ hQ)
  obtain ⟨U,rfl⟩ := (AdjoinRoot.mk_surjective (g:=F)) u
  obtain ⟨W,rfl⟩ := (AdjoinRoot.mk_surjective (g:=F)) v
  let V := R.derivative*U
  let Y := X*V
  let Z := C (m:W3 K)*Y + (C (m:W3 K)-Y)*(C (d:W3 K)-X*Q.derivative*W)
  let k := AdjoinRoot.mk F
  let w := k (X^l*Q^2*U^2)
  let y := k Y
  let z := k (X*Q.derivative*W)
  have hL0 : k L=0 := AdjoinRoot.mk_eq_zero.mpr ⟨_,hfac⟩
  have h8A : (8:AdjoinRoot F)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.of F) (w3_eight_eq_zero K)
  have hN : (1+2*(d:AdjoinRoot F)-2*z)*w = -2*((m:AdjoinRoot F)-y) := by
    change k R*k U=1 at hu
    change k Q*k W=1 at hv
    dsimp only [w,y,z,Y,V,L,J] at hL0 ⊢
    simp only [map_add,map_sub,map_mul,map_pow,map_natCast,map_ofNat] at hL0 ⊢
    linear_combination (k U)^2*hL0 -
      2*k X^l*k X*k Q*k Q.derivative*(k U)^2*hv +
      (2*k X*k R.derivative*k U-2*(m:AdjoinRoot F)*(k R*k U+1))*hu
  have hnorm := reciprocal_normalization (m:AdjoinRoot F) (d:AdjoinRoot F) y z w h8A hN
  have hZ : k Z=(m:AdjoinRoot F)*y + ((m:AdjoinRoot F)-y)*((d:AdjoinRoot F)-z) := by
    dsimp only [Z,y,z]
    simp only [map_add,map_sub,map_mul,map_natCast]
  rw [← hZ] at hnorm
  have hG : k G=(k R)^2*(1+w) := by
    change k R*k U=1 at hu
    dsimp only [G,w]
    simp only [map_add,map_mul,map_pow]
    linear_combination -(k X)^l*(k Q)^2*(k R*k U+1)*hu
  have hsc : (1-2*(m:AdjoinRoot F))=algebraMap (W3 K) (AdjoinRoot F) (1-2*(m:W3 K)) := by
    simp only [map_sub,map_one,map_mul,map_ofNat,map_natCast]
  obtain ⟨s,hs,hsr⟩ := w3_reciprocal_norm_phase F A B V Z l hF hdeg hl.pos rfl
  let r := R.map rho
  let q := Q.map rho
  let a := U.map rho
  let b := W.map rho
  have ha : X^l ∣ r*a-1 := by
    have hd : F ∣ R*U-1 := by
      apply AdjoinRoot.mk_eq_zero.mp
      rw [map_sub,map_mul,map_one,hu,sub_self]
    simpa only [r,a,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_one,hFm] using
      Polynomial.map_dvd rho hd
  have hb : X^l ∣ q*b-1 := by
    have hd : F ∣ Q*W-1 := by
      apply AdjoinRoot.mk_eq_zero.mp
      rw [map_sub,map_mul,map_one,hv,sub_self]
    simpa only [q,b,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_one,hFm] using
      Polynomial.map_dvd rho hd
  have hA : X^l ∣ A.map rho*q^2-(C (m:K)*r^2+X*r*r.derivative) := by
    change A.map rho*q^2+X^l*C₁.map rho=J.map rho at hAB
    have h2P : (2:K[X])=0 := by
      rw [← map_ofNat C,CharTwo.two_eq_zero,map_zero]
    have hneg (x y : K[X]) : x-y=x+y := by linear_combination -y*h2P
    have hJ : J.map rho = C (m:K)*r^2+X*r*r.derivative +
      X^l*(C (d:K)*q^2-X*q*q.derivative) := by
      have hc (i : ℕ) : (C (i:W3 K)).map rho=C (i:K) := by
        rw [map_C,map_natCast]
      simp only [J,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
        Polynomial.map_pow,map_X,hc,← derivative_map,hneg,r,q]
    rw [hJ] at hAB
    refine ⟨C (d:K)*q^2-X*q*q.derivative-C₁.map rho,?_⟩
    linear_combination hAB
  have hl1 : (l:K)=1 := by
    obtain ⟨j,hj⟩ := hl
    rw [hj,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul,
      zero_add,Nat.cast_one]
  have hV : V.map rho=r.derivative*a := by
    simp only [V,r,a,Polynomial.map_mul,← derivative_map]
  have hconst : (Z.map rho).coeff 0=(m:K)*(d:K) := by
    rw [coeff_map]
    have hZ0 : Z.coeff 0 = (m:W3 K)*(d:W3 K) := by simp [Z,Y,mul_coeff_zero]
    rw [hZ0,map_mul,map_natCast,map_natCast]
  refine ⟨A,B,C₁,C₂,hF,hdeg,hfac,a,b,ha,hb,s,?_,?_⟩
  · change rho s = _ at hsr
    rw [hsr,reciprocal_half_trace_coeff _ _ l hl, hV, reciprocal_phase_polynomial r q a b _ m l hl ha hb hA,
      hl1,one_mul,hconst]
  · change Algebra.norm (W3 K) (k G) = _
    rw [hG,hnorm,hsc,map_mul,map_mul,map_pow,
      Algebra.norm_algebraMap_of_basis (AdjoinRoot.powerBasisAux' hF), Fintype.card_fin, hdeg]
    rw [show y=k (X*V) by rfl]
    rw [hs, mul_assoc]

omit [Fintype K] [CharP K 2] in
private theorem inverse_series_dvd (r a : K[X]) (l : ℕ) (hl : 0 < l)
    (ha : X^l ∣ r*a-1) :
    (PowerSeries.X : PowerSeries K)^l ∣ (a:PowerSeries K)-(r:PowerSeries K)⁻¹ := by
  obtain ⟨u,hu⟩ := ha
  have h0 := congrArg (fun p : K[X] => p.coeff 0) hu
  rw [coeff_sub,mul_coeff_zero,(show (1:K[X]).coeff 0=1 by simp),coeff_X_pow_mul',
    ite_eq_right (Nat.not_le_of_gt hl)] at h0
  have hr : PowerSeries.constantCoeff (r : PowerSeries K) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe]
    exact (mul_ne_zero_iff.mp (show r.coeff 0*a.coeff 0≠0 by
      rw [sub_eq_zero.mp h0]; exact one_ne_zero)).1
  let f := Polynomial.coeToPowerSeries.ringHom (R:=K)
  have hc := congrArg f hu
  have hX : f X=PowerSeries.X := Polynomial.coe_X
  rw [map_sub,map_mul,map_one,map_mul,map_pow,hX] at hc
  refine ⟨f u*(f r)⁻¹, ?_⟩
  have hh := PowerSeries.mul_inv_cancel (f r) hr
  change f a-(f r)⁻¹=_
  linear_combination (f r)⁻¹*hc - f a*hh

omit [Fintype K] [CharP K 2] in
private theorem series_coeff_mul_inverses (p r q a b : K[X]) (l i : ℕ)
    (hi : i < l) (ha : X^l ∣ r*a-1) (hb : X^l ∣ q*b-1) :
    (p*a*b^2).coeff i = PowerSeries.coeff i
      ((p:PowerSeries K)*(r:PowerSeries K)⁻¹*((q:PowerSeries K)⁻¹)^2) := by
  obtain ⟨u,hu⟩ := inverse_series_dvd r a l (by omega) ha
  obtain ⟨v,hv⟩ := inverse_series_dvd q b l (by omega) hb
  let P : PowerSeries K := p
  let A : PowerSeries K := a
  let B : PowerSeries K := b
  let R := (r:PowerSeries K)⁻¹
  let Q := (q:PowerSeries K)⁻¹
  let S := (PowerSeries.X : PowerSeries K)^l
  have hd : P*A*B^2-P*R*Q^2 = S*(P*u*B^2+P*R*(B+Q)*v) := by
    change A-R=S*u at hu
    change B-Q=S*v at hv
    linear_combination P*B^2*hu+P*R*(B+Q)*hv
  have h := congrArg (PowerSeries.coeff i) hd
  rw [map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le_of_gt hi), sub_eq_zero] at h
  rw [← Polynomial.coeff_coe]
  simpa only [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_mul,Polynomial.coe_pow,
    P,A,B,R,Q] using h

open SuperPolyChar2.Part50InfinityBridge

omit [Fintype K] [CharP K 2] in
/-- Inverse representatives in the reciprocal quotient reproduce the
same two coefficients as the arithmetic infinity residue. -/
theorem reciprocal_phase_eq_infinityResidues (r q a b : K[X]) (m e : ℕ)
    (ha : X^(2*e+1) ∣ r*a-1) (hb : X^(2*e+1) ∣ q*b-1) :
    (C (m:K)*r*r.derivative*b^2).coeff (2*e) +
      (X^2*r.derivative^3*a*b^2).coeff (2*e) =
      evenInfinityResidue e r q + (m:K)*oddInfinityResidue e r q := by
  have h₁ := series_coeff_mul_inverses (C (m:K)*r*r.derivative) 1 q 1 b
    (2*e+1) (2*e) (by omega) (by simp) hb
  have h₂ := series_coeff_mul_inverses (X^2*r.derivative^3) r q a b
    (2*e+1) (2*e) (by omega) ha hb
  rw [mul_one] at h₁
  rw [h₁,h₂]
  have hm : PowerSeries.coeff (2*e)
      (((C (m:K)*r*r.derivative : K[X]):PowerSeries K)*
        ((1:K[X]):PowerSeries K)⁻¹*((q:PowerSeries K)⁻¹)^2) =
      (m:K)*oddInfinityResidue e r q := by
    unfold oddInfinityResidue
    simp only [Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_one,inv_one,mul_one]
    rw [mul_assoc,mul_assoc,PowerSeries.coeff_C_mul]
    change _ = (m:K)*PowerSeries.coeff (2*e)
      ((r:PowerSeries K)*(r.derivative:PowerSeries K)*((q:PowerSeries K)⁻¹)^2)
    rw [mul_assoc]
  have heven : PowerSeries.coeff (2*e)
      (((X^2*r.derivative^3 : K[X]):PowerSeries K)*(r:PowerSeries K)⁻¹*
        ((q:PowerSeries K)⁻¹)^2) = evenInfinityResidue e r q := by
    unfold evenInfinityResidue
    by_cases he : e=0
    · subst e
      simp only [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X]
      rw [show (PowerSeries.X:PowerSeries K)^2*(r.derivative:PowerSeries K)^3*
        (r:PowerSeries K)⁻¹*((q:PowerSeries K)⁻¹)^2 =
        PowerSeries.X^2*((r.derivative:PowerSeries K)^3*(r:PowerSeries K)⁻¹*
          ((q:PowerSeries K)⁻¹)^2) by ring, PowerSeries.coeff_X_pow_mul']
      simp
    · rw [ite_eq_right he]
      simp only [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X]
      rw [show (PowerSeries.X:PowerSeries K)^2*(r.derivative:PowerSeries K)^3*
        (r:PowerSeries K)⁻¹*((q:PowerSeries K)⁻¹)^2 =
        PowerSeries.X^2*((r.derivative:PowerSeries K)^3*(r:PowerSeries K)⁻¹*
          ((q:PowerSeries K)⁻¹)^2) by ring, PowerSeries.coeff_X_pow_mul',
        ite_eq_left (by omega : 2≤2*e)]
      rfl
  rw [hm,heven]
  exact add_comm _ _

omit [Fintype K] [CharP K 2] in
private theorem coprime_X_of_nonzero_const (p : K[X]) (hp : p.coeff 0 ≠ 0) :
    IsCoprime (X : K[X]) p := by
  obtain ⟨u,hu⟩ := X_dvd_iff.mpr (show (p-C (p.coeff 0)).coeff 0=0 by simp)
  refine ⟨-C ((p.coeff 0)⁻¹)*u,C ((p.coeff 0)⁻¹),?_⟩
  have h : C ((p.coeff 0)⁻¹)*C (p.coeff 0)=(1:K[X]) := by
    rw [← map_mul,inv_mul_cancel₀ hp,map_one]
  linear_combination C ((p.coeff 0)⁻¹)*hu+h

/-- Infinity over the literal length-three Witt ring, for both parities
of the degree m. The scalar normalization and the extra constant md are
separate from the two arithmetic phase residues. -/
theorem w3_infinity_norm_phase (E D : (W3 K)[X]) (m d e : ℕ) (hrel : m=d+e+1)
    (hE : E.natDegree ≤ m) (hD : D.natDegree ≤ d)
    (hEr : (E.map (w3Residue K)).natDegree=m)
    (hDr : (D.map (w3Residue K)).natDegree=d)
    (hE0 : E.map (w3Residue K) ≠ 0) (hD0 : D.map (w3Residue K) ≠ 0) :
    let rho := w3Residue K
    let g := E^2+X*D^2
    let R := E.reflect m
    let r := (E.map rho).reverse
    let q := (D.map rho).reverse
    ∃ F H : (W3 K)[X], F.Monic ∧ F.map rho=X^(2*e+1) ∧
      g.derivative.reflect (2*m-1)=F*H ∧
      ∃ s : W3 K, rho s=evenInfinityResidue e r q+(m:K)*oddInfinityResidue e r q+(m:K)*(d:K) ∧
        Algebra.norm (W3 K) (AdjoinRoot.mk F (g.reflect (2*m))) =
          (Algebra.norm (W3 K) (AdjoinRoot.mk F R))^2*(1-2*(m:W3 K))^(2*e+1)*(1+4*s) := by
  intro rho g R r q
  let Q := D.reflect d
  let l := 2*e+1
  have hl : Odd l := ⟨e,rfl⟩
  have hr : R.map rho=r := by rw [show R=E.reflect m by rfl, ← reflect_map, ← hEr]; rfl
  have hq : Q.map rho=q := by rw [show Q=D.reflect d by rfl, ← reflect_map, ← hDr]; rfl
  have hr0 : r.coeff 0≠0 := by
    dsimp [r,Polynomial.reverse]
    rw [coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hE0
  have hq0 : q.coeff 0≠0 := by
    dsimp [q,Polynomial.reverse]
    rw [coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hD0
  have hrL : IsCoprime (R.map rho) (X^l) := hr ▸ (coprime_X_of_nonzero_const r hr0).symm.pow_right
  have hqL : IsCoprime (Q.map rho) (X^l) := hq ▸ (coprime_X_of_nonzero_const q hq0).symm.pow_right
  obtain ⟨A,B,C₁,C₂,hF,hdeg,hL,a,b,ha,hb,s,hs,hn⟩ :=
    w3_reciprocal_local_norm R Q l m d hl hrL hqL
  have hs' := reciprocal_phase_eq_infinityResidues r q a b m e (by rwa [hr] at ha)
    (by rwa [hq] at hb)
  change rho s=_ at hs
  rw [hr] at hs
  change rho s=(_ : K)+(_ : K)+_ at hs
  rw [show l-1=2*e by simp [l],hs'] at hs
  let F := X^l+C (2:W3 K)*A+C (4:W3 K)*B
  let H := Q^2+(C (2:W3 K)*C₁+C (4:W3 K)*C₂)
  have h2 : rho (2:W3 K)=0 := by rw [map_ofNat]; exact CharTwo.two_eq_zero
  have h4 : rho (4:W3 K)=0 := by rw [show (4:W3 K)=2*2 by ring,map_mul,h2,zero_mul]
  have hFm : F.map rho = X^l := by
    simp only [F,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
      h2,h4,C_0,zero_mul,add_zero]
  obtain ⟨hg,hg'⟩ := reflected_split_exact E D m d e hE hD hrel
  exact ⟨F,H,hF,hFm,hg'.trans hL,s,hs,by rw [hg]; exact hn⟩

end Witt

end SuperPolyChar2.Part50CompanionTrace
