import SuperPolyChar2.Part50
import Char2Chowla.Part27a3ALocalPhaseAnd3StepFq

/-! # Arithmetic finite-place identification of the prime-power phase

The modular expression is identified with the existing finite CRT
factor of the Stickelberger--Berlekamp theorem. This calculation uses
polynomial residues in characteristic two and does not require a separate
choice of lifted residue-field roots.
-/

namespace SuperPolyChar2.Part50FiniteBridge

open Polynomial
open scoped Classical
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A

variable {K : Type*} [Field K] [CharP K 2]

private theorem pow_two_remainder_congr (N r : K[X]) :
    r^2 ∣ N^2-(N %ₘ r)^2 := by
  refine ⟨(N /ₘ r)^2, ?_⟩
  nth_rw 1 [← modByMonic_add_div N r, CharTwo.add_sq, mul_pow]
  ring

/-- A square rational differential with monic denominator has zero residue. -/
theorem residue_square_zero (N r : K[X]) (hr : r.Monic) :
    resInfK (N^2) (r^2) = 0 := by
  by_cases h : 1 ≤ r.natDegree
  · rw [resInfK_eq_of_dvd_sub (pow_two_remainder_congr N r)]
    rw [resInfK_of_monic _ (hr.pow 2), Char2Chowla.Part11.resInf_eq_coeff (by
      rw [Polynomial.natDegree_pow]; omega)]
    have hN : (N %ₘ r).natDegree < r.natDegree :=
      Polynomial.natDegree_modByMonic_lt N hr
        (Char2Chowla.Part11.ne_one_of_one_le_natDegree h)
    rw [Char2Chowla.Part11.modByMonic_eq_self_of_natDegree_lt (hr.pow 2) (by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow]; omega)]
    rw [Polynomial.natDegree_pow, show 2*r.natDegree-1 = 2*(r.natDegree-1)+1 by omega]
    exact coeff_sq_odd_K _ _
  · exact resInfK_eq_zero_of_deg_zero _ (by rw [Polynomial.natDegree_pow]; omega)

/-- The coefficient of X⁻¹ in X times a square is the square of the
coefficient of X⁻¹ before squaring. -/
theorem residue_X_mul_square (N r : K[X]) (hr : r.Monic) :
    resInfK (X*N^2) (r^2) = (resInfK N r)^2 := by
  by_cases h : 1 ≤ r.natDegree
  · have hd : r^2 ∣ X*N^2-X*(N %ₘ r)^2 := by
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right (pow_two_remainder_congr N r) X
    rw [resInfK_eq_of_dvd_sub hd, resInfK_of_monic _ (hr.pow 2),
      resInfK_of_monic _ hr, Char2Chowla.Part11.resInf_eq_coeff (by
        rw [Polynomial.natDegree_pow]; omega), Char2Chowla.Part11.resInf_eq_coeff h]
    have hN : (N %ₘ r).natDegree < r.natDegree :=
      Polynomial.natDegree_modByMonic_lt N hr
        (Char2Chowla.Part11.ne_one_of_one_le_natDegree h)
    rw [Char2Chowla.Part11.modByMonic_eq_self_of_natDegree_lt (hr.pow 2) (by
      have hh := Polynomial.natDegree_mul_le (p := (X:K[X])) (q := (N %ₘ r)^2)
      rw [Polynomial.natDegree_X, Polynomial.natDegree_pow] at hh
      rw [Polynomial.natDegree_pow]; omega)]
    rw [Polynomial.natDegree_pow, show 2*r.natDegree-1 = 2*(r.natDegree-1)+1 by omega,
      Polynomial.coeff_X_mul, coeff_sq_even_K]
  · rw [resInfK_eq_zero_of_deg_zero _ (by rw [Polynomial.natDegree_pow]; omega),
      resInfK_eq_zero_of_deg_zero _ (by omega), zero_pow (by decide)]

/-- Residue of the proposed zero-carry expression. The denominator is r²,
where r is the full prime power; b represents the inverse of its cofactor.
The term r*r' is e*P^(2e-1)*P' when r=P^e. -/
noncomputable def finiteZeroCarryResidue (r q E a b : K[X]) : K :=
  let D := r*q
  let y := X*E.derivative*a+X^2*D*D.derivative*a^2
  let U := r*r.derivative+b^2*(E.derivative^2+D*D.derivative+X*D.derivative^2)
  resInfK ((y+y^2)*U) (r^2)

variable [Fintype K]

/-- Exact comparison before absolute trace: the only discrepancy is the
explicit Frobenius coboundary of the first-order mixed residue. -/
theorem finiteZeroCarryResidue_artinSchreier (r q E a b : K[X])
    (hr : r.Monic) (hb : r^2 ∣ q*b-1) :
    let D := r*q
    let z := resInfK (X*D.derivative*E.derivative*a*b) r
    finiteZeroCarryResidue r q E a b =
      resInfK (numDF1K D E a * b^2) (r^2) +
        resInfK (numDF2K D E a * b) r + (z^2+z) := by
  intro D
  let y := X*E.derivative*a+X^2*D*D.derivative*a^2
  let H := E.derivative^2+X*D.derivative^2
  let U := r*r.derivative+b^2*(E.derivative^2+D*D.derivative+X*D.derivative^2)
  have heq : finiteZeroCarryResidue r q E a b = resInfK ((y+y^2)*U) (r^2) := rfl
  rw [heq]
  have hdif : r^2 ∣ U-b^2*H := by
    obtain ⟨k,hk⟩ := hb
    have hqb : q*b=1+r^2*k := by linear_combination hk
    have hqb2 : (q*b)^2 = 1+(r^2*k)^2 := by rw [hqb, CharTwo.add_sq, one_pow]
    refine ⟨b^2*q*q.derivative + r^2*k^2*r*r.derivative, ?_⟩
    dsimp only [U,H,D]
    rw [derivative_mul]
    calc _ = r*r.derivative + (q*b)^2*r*r.derivative + r^2*(b^2*q*q.derivative) := by ring
         _ = _ := by rw [hqb2]; linear_combination r*r.derivative * (two_eq_zero_polyK (K := K))
  have hU : resInfK ((y+y^2)*U) (r^2) = resInfK ((y+y^2)*(b^2*H)) (r^2) := by
    apply resInfK_eq_of_dvd_sub
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right hdif _
  rw [hU, add_mul, resInfK_add_left]
  have hySq : resInfK (y^2*(b^2*H)) (r^2) = (resInfK (y*b*D.derivative) r)^2 := by
    rw [show y^2*(b^2*H) = (y*b*E.derivative)^2+X*(y*b*D.derivative)^2 by dsimp [H]; ring,
      resInfK_add_left,residue_square_zero _ _ hr,residue_X_mul_square _ _ hr,zero_add]
  rw [hySq]
  have hyResidue : resInfK (y*b*D.derivative) r =
      resInfK (X*D.derivative*E.derivative*a*b) r := by
    apply resInfK_eq_of_dvd_sub
    refine ⟨X^2*q*D.derivative^2*a^2*b, ?_⟩
    dsimp [y,D]
    ring
  rw [hyResidue]
  let L := X^2*D.derivative*H*a^2
  have hlin : resInfK (y*(b^2*H)) (r^2) =
      resInfK (numDF1K D E a * b^2) (r^2)+resInfK (L*b) r := by
    have hnum : numDF1K D E a = X*E.derivative*H*a := by
      simp only [numDF1K,H,derivative_eq_split1K_sq]
      ring
    rw [← show resInfK ((L*b)*r) (r^2)=resInfK (L*b) r by
      rw [pow_two,resInfK_mul_right _ hr.ne_zero hr.ne_zero], ← resInfK_add_left, hnum]
    apply resInfK_eq_of_dvd_sub
    obtain ⟨k,hk⟩ := hb
    refine ⟨L*b*r*k, ?_⟩
    calc _ = L*b*r*(q*b-1) := by
          unfold y L
          have hD : D=r*q := rfl
          rw [hD]
          ring
         _ = _ := by rw [hk]; ring
  rw [hlin]
  have hnum2 : resInfK (numDF2K D E a*b) r =
      resInfK (L*b) r + resInfK (X*D.derivative*E.derivative*a*b) r := by
    rw [← resInfK_add_left]
    congr 1
    simp only [numDF2K,L,H,derivative_eq_split1K_sq]
    ring
  rw [hnum2]
  linear_combination -(resInfK (X*D.derivative*E.derivative*a*b) r) * (two_eq_zero_K (K := K))

/-- Exact arithmetic finite-place comparison in absolute trace. -/
theorem finiteZeroCarryResidue_eq_doubleFrobenius (r q E a b : K[X])
    (hr : r.Monic) (hb : r^2 ∣ q*b-1) :
    let D := r*q
    trK (finiteZeroCarryResidue r q E a b) =
      trK (resInfK (numDF1K D E a * b^2) (r^2) +
        resInfK (numDF2K D E a * b) r) := by
  intro D
  have hh := finiteZeroCarryResidue_artinSchreier r q E a b hr hb
  dsimp only at hh
  rw [hh]
  simp only [map_add,trK_sq,CharTwo.add_self_eq_zero,add_zero]
  rfl



omit [Fintype K] [CharP K 2] in
private theorem inverse_congr_of_coprime {r q a b : K[X]}
    (h : IsCoprime r q) (ha : r ∣ q*a-1) (hb : r ∣ q*b-1) : r ∣ a-b := by
  apply h.dvd_of_dvd_mul_left
  rw [show q*(a-b) = (q*a-1)-(q*b-1) by ring]
  exact dvd_sub ha hb

omit [CharP K 2] [Fintype K] in
/-- The square of the prime-power CRT factor is the first CRT factor. -/
theorem crtFactor1_eq_sq (D P : K[X]) :
    crtFactor1K D P = (crtFactor2K D P)^2 := by
  unfold crtFactor1K crtFactor2K
  rw [← pow_mul,Nat.mul_comm]

/-- The canonical truncated expression at any irreducible whose full
power occurs in the monic conductor. -/
noncomputable def finitePrimePowerCRTBit (D E a P : K[X]) : ZMod 2 :=
  let r := crtFactor2K D P
  let q := ∏ Q ∈ (irredSuppK D).erase P, crtFactor2K D Q
  trK (finiteZeroCarryResidue r q E a (bezoutCofK q (r^2)))

set_option maxHeartbeats 1200000 in
/-- The exact local arithmetic phase factor occurring in the upstream
Möbius identity, for every finite prime power, including repeated primes. -/
theorem finitePrimePowerCRTBit_eq_phiPK {D E a P : K[X]} (hD : D.Monic)
    (hP : P ∈ irredSuppK D) :
    finitePrimePowerCRTBit D E a P = trK (phiPK D E a P) := by
  classical
  let r := crtFactor2K D P
  let q := ∏ Q ∈ (irredSuppK D).erase P, crtFactor2K D Q
  let b := bezoutCofK q (r^2)
  have hDprod : D = ∏ Q ∈ irredSuppK D, crtFactor2K D Q :=
    monic_eq_prod_irredSuppK hD
  have hDfac : r*q=D := by
    unfold r q
    rw [mul_comm,Finset.prod_erase_mul _ _ hP,← hDprod]
  have hr : r.Monic := (monic_of_mem_irredSuppK hP).pow _
  have hpr : IsCoprime r q := by
    apply IsCoprime.prod_right
    intro Q hQ
    have hQD : Q ∈ irredSuppK D := (Finset.mem_erase.mp hQ).2
    have hne : Q ≠ P := (Finset.mem_erase.mp hQ).1
    have hn : ¬ P ∣ Q := fun h =>
      hne (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hP)
        (monic_of_mem_irredSuppK hQD)
        (prime_of_mem_irredSuppK hP)
        (prime_of_mem_irredSuppK hQD) h).symm
    exact (((irreducible_of_mem_irredSuppK hP).coprime_iff_not_dvd.mpr hn).pow_left).pow_right
  have hb : r^2 ∣ q*b-1 :=
    bezoutCofK_spec (hpr.symm.pow_right (n := 2))
  have hcf1 : crtCof1K D P = bezoutCofK (q^2) (r^2) := by
    unfold crtCof1K
    simp_rw [crtFactor1_eq_sq]
    rw [← Finset.prod_pow]
  have hcf2 : crtCof2K D P = bezoutCofK q r := rfl
  have hbc2 : r ∣ q*b-1 :=
    dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hb
  have hbc1 : r^2 ∣ q^2*b^2-1 := by
    convert dvd_mul_of_dvd_left hb (q*b+1) using 1; ring
  have hc2 : r ∣ b-crtCof2K D P := by
    apply inverse_congr_of_coprime hpr hbc2
    rw [hcf2]
    exact bezoutCofK_spec hpr.symm
  have hc1 : r^2 ∣ b^2-crtCof1K D P := by
    have hp : IsCoprime (r^2) (q^2) :=
      (hpr.pow_left (m := 2)).pow_right (n := 2)
    apply inverse_congr_of_coprime hp hbc1
    rw [hcf1]
    exact bezoutCofK_spec hp.symm
  have hres1 : resInfK (numDF1K D E a*b^2) (r^2) =
      resInfK (numDF1K D E a*crtCof1K D P) (r^2) := by
    apply resInfK_eq_of_dvd_sub
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right hc1 _
  have hres2 : resInfK (numDF2K D E a*b) r =
      resInfK (numDF2K D E a*crtCof2K D P) r := by
    apply resInfK_eq_of_dvd_sub
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right hc2 _
  change trK (finiteZeroCarryResidue r q E a b) = trK (phiPK D E a P)
  have hh := finiteZeroCarryResidue_eq_doubleFrobenius r q E a b hr hb
  dsimp only at hh
  rw [hDfac,hres1,hres2] at hh
  unfold phiPK
  rw [crtFactor1_eq_sq]
  exact hh

omit [CharP K 2] [Fintype K] in
/-- The derivative factor r*r' is exactly the exponent factor of the
reported prime-power formula. No assumption that e is odd is needed. -/
theorem primePower_derivative_factor (P : K[X]) (e : ℕ) (he : 0 < e) :
    (P^e)*(P^e).derivative = (e : K[X])*P^(2*e-1)*P.derivative := by
  rw [Polynomial.derivative_pow, Polynomial.C_eq_natCast]
  calc _ = (e : K[X])*(P^e*P^(e-1))*P.derivative := by ring
       _ = _ := by rw [← pow_add, show e+(e-1)=2*e-1 by omega]



/-- The actual residue readout from the monic truncated polynomial ring. -/
noncomputable def residueReadout {M : K[X]} (hm : M.Monic) : AdjoinRoot M →+ K :=
  ((lcoeff K (M.natDegree-1)).comp (AdjoinRoot.modByMonicHom hm)).toAddMonoidHom

omit [CharP K 2] [Fintype K] in
theorem residueReadout_mk {M : K[X]} (hm : M.Monic) (hdeg : 1 ≤ M.natDegree)
    (N : K[X]) :
    residueReadout hm (AdjoinRoot.mk M N) = resInfK N M := by
  change ((AdjoinRoot.modByMonicHom hm) (AdjoinRoot.mk M N)).coeff (M.natDegree-1) = _
  rw [AdjoinRoot.modByMonicHom_mk,resInfK_of_monic _ hm,
    Char2Chowla.Part11.resInf_eq_coeff hdeg]

omit [CharP K 2] [Fintype K] in
private theorem residue_inverse_spec {M E a : K[X]} (h : M ∣ E*a-1) :
    AdjoinRoot.mk M E * AdjoinRoot.mk M a = 1 := by
  have hzero : AdjoinRoot.mk M (E*a-1) = 0 := AdjoinRoot.mk_eq_zero.mpr h
  simpa only [map_sub,map_mul,map_one,sub_eq_zero] using hzero

omit [CharP K 2] [Fintype K] in
private theorem monic_primePower_pos {P : K[X]} (hP : 1 ≤ P.natDegree)
    {e : ℕ} (he : 0 < e) : 1 ≤ ((P^e)^2).natDegree := by
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_pow]
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide : 0 < 2) (Nat.mul_pos he (by omega)))

omit [CharP K 2] [Fintype K] in
/-- The exact finite-place expression is invariant under scaling E and D
by the same nonzero coefficient and rescaling both inverses accordingly. -/
theorem finiteZeroCarryResidue_scale (r q E a b : K[X]) {c : K} (hc : c ≠ 0) :
    finiteZeroCarryResidue r (C c*q) (C c*E) (C c⁻¹*a) (C c⁻¹*b) =
      finiteZeroCarryResidue r q E a b := by
  let D := r*q
  let c₁ : K[X] := C c
  let c₂ : K[X] := C c⁻¹
  have hC : c₁*c₂=1 := by dsimp [c₁,c₂]; rw [← map_mul,mul_inv_cancel₀ hc,map_one]
  have hD : r*(c₁*q)=c₁*D := by dsimp [D]; ring
  have hE' : derivative (c₁*E)=c₁*derivative E := by
    simp [c₁,derivative_mul]
  have hD' : derivative (c₁*D)=c₁*derivative D := by
    simp [c₁,derivative_mul]
  unfold finiteZeroCarryResidue
  change resInfK _ (r^2) = resInfK _ (r^2)
  rw [show C c*q=c₁*q from rfl,hD,show C c*E=c₁*E from rfl,hE',hD']
  have hy : X*(c₁*E.derivative)*(c₂*a)+X^2*(c₁*D)*(c₁*D.derivative)*(c₂*a)^2
      = X*E.derivative*a+X^2*D*D.derivative*a^2 := by
    calc _ = (c₁*c₂)*(X*E.derivative*a)+(c₁*c₂)^2*(X^2*D*D.derivative*a^2) := by ring
         _ = _ := by simp [hC]
  have hU : r*r.derivative+(c₂*b)^2*((c₁*E.derivative)^2+
      (c₁*D)*(c₁*D.derivative)+X*(c₁*D.derivative)^2) =
      r*r.derivative+b^2*(E.derivative^2+D*D.derivative+X*D.derivative^2) := by
    calc _ = r*r.derivative+(c₁*c₂)^2*(b^2*(E.derivative^2+D*D.derivative+
             X*D.derivative^2)) := by ring
         _ = _ := by simp [hC]
  change resInfK ((X*(c₁*E.derivative)*(c₂*a)+X^2*(c₁*D)*(c₁*D.derivative)*(c₂*a)^2+
    (X*(c₁*E.derivative)*(c₂*a)+X^2*(c₁*D)*(c₁*D.derivative)*(c₂*a)^2)^2)*
    (r*r.derivative+(c₂*b)^2*((c₁*E.derivative)^2+(c₁*D)*(c₁*D.derivative)+
      X*(c₁*D.derivative)^2))) (r^2) = _
  rw [hy,hU]

omit [Fintype K] in
set_option maxHeartbeats 1500000 in
/-- The actual finite-place residue in K is obtained by evaluating the
Part50 modular expression in the canonical quotient. The local inverse
is independent of the chosen Bezout representative. -/
theorem finiteZeroCarryResidue_eq_primePowerBit (P Q E₀ a₀ b W a : K[X]) (e v : ℕ)
    (hPm : P.Monic) (hP : 1 ≤ P.natDegree) (he : 0 < e) (hv : 0 < v)
    (ha₀ : (P^e)^2 ∣ E₀*a₀-1) (ha : (P^e)^2 ∣ (E₀+P^v*W)*a-1) :
    let r := P^e
    let M := r^2
    let π := AdjoinRoot.mk M
    trK (finiteZeroCarryResidue r Q (E₀+P^v*W) a b) =
      Part50.primePowerBit π (trK.comp (residueReadout (hPm.pow e |>.pow 2)))
        P Q E₀ e v (π a₀) ((π b)^2) W := by
  intro r M π
  let E := E₀+P^v*W
  have hpos : 1 ≤ M.natDegree := monic_primePower_pos hP he
  have hMdeg : 0 < M.degree := by
    exact (Polynomial.natDegree_pos_iff_degree_pos).mp (by omega)
  let _ : Nontrivial (AdjoinRoot M) :=
    (AdjoinRoot.nontrivial_iff_of_monic (hPm.pow e |>.pow 2)).mpr hMdeg
  let _ : CharP (AdjoinRoot M) 2 :=
    charP_of_injective_algebraMap (algebraMap K (AdjoinRoot M)).injective 2
  have hπ : π (P^(2*e))=0 := by
    rw [Nat.mul_comm 2 e,pow_mul]
    exact AdjoinRoot.mk_eq_zero.mpr (dvd_refl M)
  have h₀ : π E₀ * π a₀=1 := residue_inverse_spec ha₀
  have hA : π E * π a=1 := residue_inverse_spec ha
  have hG := Part50.primePower_geometricInverse π P E₀ e v W (π a₀) he hv hπ h₀
  let I := Part50.geometricInverse (π a₀) (fun W : K[X] => π (P^v*W))
    ((2*e-1)/v) W
  have hI : I=π a := by
    calc I = I*(π E*π a) := by rw [hA,mul_one]
         _ = _ := by
           rw [← mul_assoc,mul_comm I (π E), show π E*I=1 from hG, one_mul]
  let d := r*Q
  let L := X*(E.derivative*a)+X^2*d*d.derivative*a^2
  let U := (e:K[X])*P^(2*e-1)*P.derivative +
    b^2*(d*d.derivative+X*d.derivative^2) + b^2*E.derivative^2
  have hmodular :
      Part50.primePowerBit π (trK.comp (residueReadout (hPm.pow e |>.pow 2)))
        P Q E₀ e v (π a₀) ((π b)^2) W =
          (trK.comp (residueReadout (hPm.pow e |>.pow 2))) (π ((L+L^2)*U)) := by
    unfold Part50.primePowerBit Part50.zeroCarryBit
    dsimp only
    rw [show Part50.geometricInverse (π a₀) (fun W : K[X] => π (P^v*W))
      ((2*e-1)/v) W = π a from hI]
    apply congrArg ((trK : K →+ ZMod 2).comp (residueReadout (hPm.pow e |>.pow 2)))
    change (π X*(π E.derivative*π a)+π (X^2*d*d.derivative)*(π a)^2+
      (π X*(π E.derivative*π a)+π (X^2*d*d.derivative)*(π a)^2)^2)*
      (π ((e:K[X])*P^(2*e-1)*P.derivative)+(π b)^2*
        π (d*d.derivative+X*d.derivative^2)+(π b)^2*(π E.derivative)^2) =
      π ((L+L^2)*U)
    dsimp only [L,U]
    simp only [map_mul,map_add,map_pow]
  rw [hmodular,AddMonoidHom.comp_apply,residueReadout_mk _ hpos]
  apply congrArg trK
  unfold finiteZeroCarryResidue
  change resInfK ((X*E.derivative*a+X^2*d*d.derivative*a^2+
    (X*E.derivative*a+X^2*d*d.derivative*a^2)^2)*
    (r*r.derivative+b^2*(E.derivative^2+d*d.derivative+X*d.derivative^2))) M =
      resInfK ((L+L^2)*U) M
  congr 1
  rw [show r*r.derivative=(e:K[X])*P^(2*e-1)*P.derivative from primePower_derivative_factor P e he]
  dsimp only [L,U]
  ring

omit [Fintype K] in
set_option maxHeartbeats 1500000 in
/-- The arithmetic finite-place bit has the logarithmic degree, the sharp
quadratic half-depth bound, and the exact constant-depth bound. -/
theorem finiteZeroCarryResidue_degree_bounds (P Q E₀ a₀ b : K[X]) (a : K[X] → K[X])
    (e v : ℕ) (hPm : P.Monic) (hP : 1 ≤ P.natDegree) (he : 0 < e) (hv : 0 < v)
    (ha₀ : (P^e)^2 ∣ E₀*a₀-1)
    (ha : ∀ W, (P^e)^2 ∣ (E₀+P^v*W)*a W-1) :
    let f := fun W => trK (finiteZeroCarryResidue (P^e) Q (E₀+P^v*W) (a W) b)
    Part50.DiffDegree f (Nat.log2 ((2*e-1)/v)+3) ∧
      (e ≤ v → Part50.DiffDegree f 2) ∧
      (2*e ≤ v → Part50.DiffDegree f 0) := by
  intro f
  let M := (P^e)^2
  let π := AdjoinRoot.mk M
  let read := (trK : K →+ ZMod 2).comp (residueReadout (hPm.pow e |>.pow 2))
  have hpos : 1 ≤ M.natDegree := monic_primePower_pos hP he
  have hMdeg : 0 < M.degree := by
    exact (Polynomial.natDegree_pos_iff_degree_pos).mp (by omega)
  let _ : Nontrivial (AdjoinRoot M) :=
    (AdjoinRoot.nontrivial_iff_of_monic (hPm.pow e |>.pow 2)).mpr hMdeg
  let _ : CharP (AdjoinRoot M) 2 :=
    charP_of_injective_algebraMap (algebraMap K (AdjoinRoot M)).injective 2
  have hπ : π (P^(2*e))=0 := by
    rw [Nat.mul_comm 2 e,pow_mul]
    exact AdjoinRoot.mk_eq_zero.mpr (dvd_refl M)
  have hf : f = Part50.primePowerBit π read P Q E₀ e v (π a₀) ((π b)^2) := by
    funext W
    exact finiteZeroCarryResidue_eq_primePowerBit P Q E₀ a₀ b W (a W) e v
      hPm hP he hv ha₀ (ha W)
  rw [hf]
  exact ⟨Part50.primePowerBit_log_degree π read P Q E₀ e v (π a₀) ((π b)^2),
    fun h => Part50.primePowerBit_quadratic_at_half_depth π read P Q E₀ e v
      (π a₀) ((π b)^2) he h hπ,
    fun h => Part50.primePowerBit_constant_at_depth π read P Q E₀ e v
      (π a₀) ((π b)^2) he h hπ⟩


set_option maxHeartbeats 1500000 in
/-- The degree bounds apply to the actual finite CRT factor of the Möbius
identity, with arbitrary global Bezout representatives. -/
theorem phiPK_degree_bounds (D E₀ P a₀ : K[X]) (a : K[X] → K[X]) (v : ℕ)
    (hD : D.Monic) (hP : P ∈ irredSuppK D) (hv : 0 < v)
    (ha₀ : D^2 ∣ E₀*a₀-1)
    (ha : ∀ W, D^2 ∣ (E₀+P^v*W)*a W-1) :
    let e := multK D P
    let f := fun W => trK (phiPK D (E₀+P^v*W) (a W) P)
    Part50.DiffDegree f (Nat.log2 ((2*e-1)/v)+3) ∧
      (e ≤ v → Part50.DiffDegree f 2) ∧
      (2*e ≤ v → Part50.DiffDegree f 0) := by
  intro e f
  let Q := ∏ Q ∈ (irredSuppK D).erase P, crtFactor2K D Q
  let b := bezoutCofK Q ((P^e)^2)
  have hPpos : 1 ≤ P.natDegree :=
    (irreducible_of_mem_irredSuppK hP).natDegree_pos
  have he : 0 < e := multK_pos_of_mem_irredSuppK hP
  have hr : crtFactor2K D P=P^e := rfl
  have hfac : D=P^e*Q := by
    calc D = ∏ x ∈ irredSuppK D, x^multK D x := monic_eq_prod_irredSuppK hD
         _ = Q*P^e := (Finset.prod_erase_mul _ (fun x => x^multK D x) hP).symm
         _ = _ := mul_comm _ _
  have hd : (P^e)^2 ∣ D^2 := by
    rw [hfac,mul_pow]
    exact dvd_mul_right _ _
  have hfun : f = fun W => trK (finiteZeroCarryResidue (P^e) Q
      (E₀+P^v*W) (a W) b) := by
    funext W
    change trK (phiPK D (E₀+P^v*W) (a W) P) = _
    rw [← finitePrimePowerCRTBit_eq_phiPK hD hP]
    unfold finitePrimePowerCRTBit
    rw [hr]
  rw [hfun]
  exact finiteZeroCarryResidue_degree_bounds P Q E₀ a₀ b a e v
    (monic_of_mem_irredSuppK hP) hPpos he hv (dvd_trans hd ha₀)
    (fun W => dvd_trans hd (ha W))

section DividedEulerTrace

variable {A : Type*} [CommRing A]

omit [Fintype K] in
/-- The divided trace for the actual Hensel factor. This applies directly
to a length-three Witt lift with its zero-coordinate reduction. -/
theorem finiteHensel_dividedEulerTrace (ρ : A →+* K) (F P A₁ A₂ t : A[X])
    (e : ℕ) (hF : F.Monic) (hdeg : 1 ≤ F.natDegree)
    (hfac : F=P^(2*e)+C 2*A₁+C 4*A₂) :
    ∃ u : A,
      Matrix.trace (Polynomial.aeval (Char2Chowla.Part11.companionMat F) t) = 2*u ∧
      ρ u = resInfK (t.map ρ *
        (C (e:K)*(P.map ρ)^(2*e-1)*(P.map ρ).derivative+(A₁.map ρ).derivative))
        ((P.map ρ)^(2*e)) := by
  let U := C (e:A)*P^(2*e-1)*P.derivative+A₁.derivative+C 2*A₂.derivative
  have hder : F.derivative=C 2*U := by
    simp only [hfac,derivative_add,derivative_pow,derivative_mul,derivative_C,zero_mul,zero_add]
    have hm : C ((2*e:ℕ):A) = C 2*C (e:A) := by
      rw [Nat.cast_mul,map_mul,Nat.cast_ofNat]
    rw [hm]
    have hfour : (C (4:A) : A[X])=C 2*C 2 := by rw [← map_mul]; norm_num
    rw [hfour]
    dsimp [U]
    ring
  refine ⟨Char2Chowla.Part11.resInf (t*U) F, ?_, ?_⟩
  · rw [Char2Chowla.Part11.euler_trace_formula_companion hF hdeg,
      ← Char2Chowla.Part11.resInf_eq_coeff hdeg,hder]
    rw [show (C 2*U)*t = C 2*(t*U) by ring, ← Polynomial.smul_eq_C_mul,
      Char2Chowla.Part11.resInf_smul]
  have h2 : ρ (2:A)=0 := by rw [map_ofNat]; exact two_eq_zero_K
  have h4 : ρ (4:A)=0 := by
    rw [show (4:A) = (2:A)*2 by norm_num,map_mul,h2,zero_mul]
  have hFmap : F.map ρ=(P.map ρ)^(2*e) := by
    rw [hfac]
    simp [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,h2,h4]
  have hUmap : U.map ρ =
      C (e:K)*(P.map ρ)^(2*e-1)*(P.map ρ).derivative+(A₁.map ρ).derivative := by
    simp [U,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.derivative_map,h2]
  have hdeg' : 1 ≤ (F.map ρ).natDegree := by rwa [hF.natDegree_map ρ]
  rw [Char2Chowla.Part11.resInf_eq_coeff hdeg, ← Polynomial.coeff_map,
    Polynomial.map_modByMonic ρ hF, Polynomial.map_mul,hUmap,
    ← hFmap,resInfK_of_monic _ (hF.map ρ),
    Char2Chowla.Part11.resInf_eq_coeff hdeg', hF.natDegree_map ρ]

end DividedEulerTrace

end SuperPolyChar2.Part50FiniteBridge
