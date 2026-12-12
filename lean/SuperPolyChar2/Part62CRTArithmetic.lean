import SuperPolyChar2.Part62Kernel

/-!
# Compatibility and numerator for a binary congruence pair

Repeated factors of either modulus are allowed. The compatibility
condition is a divisibility condition on the entire common factor.
-/

namespace SuperPolyChar2.Part62
open Polynomial Finset Part46f
open scoped Classical Topology
noncomputable section

theorem crt_shift_degree : shift.natDegree = 2 := by
  unfold shift
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow, natDegree_X]; decide),
    natDegree_X_pow]

private theorem crt_shift_ne : shift ≠ 0 := by
  intro h
  have hd := crt_shift_degree
  rw [h, natDegree_zero] at hd
  omega

private theorem crt_no_self {D P A : Pol} (hd : 2 < D.natDegree)
    (ha : P ∣ D*A+shift) : ¬ D ∣ P := by
  intro h
  have hit := (dvd_add_right (dvd_mul_right D A)).mp (h.trans ha)
  have hl := Polynomial.natDegree_le_of_dvd hit crt_shift_ne
  rw [crt_shift_degree] at hl
  omega

theorem joint_zero_of_bad {N : ℕ} {D E P Q : Pol} (_hiD : Irreducible D) (_hiE : Irreducible E)
    (hd : 2 < D.natDegree) (he : 2 < E.natDegree)
    (hbad : ¬ ((¬ D ∣ P) ∧ (¬ E ∣ Q) ∧ gcd P Q ∣ shift*(D+E))) :
    joint N D E P Q = 0 := by
  unfold joint
  apply sum_eq_zero
  intro A _
  apply ite_eq_right
  rintro ⟨hP,hQ⟩
  apply hbad
  refine ⟨crt_no_self hd hP, crt_no_self he hQ, ?_⟩
  have h₁ := dvd_mul_of_dvd_right ((gcd_dvd_left P Q).trans hP) E
  have h₂ := dvd_mul_of_dvd_right ((gcd_dvd_right P Q).trans hQ) D
  have h := dvd_sub h₁ h₂
  rw [show E*(D*A+shift)-D*(E*A+shift)=shift*(E-D) by ring,
    CharTwo.sub_eq_add, add_comm E D] at h
  exact h

theorem crt_mk_mod {M : Pol} (A : Pol) :
    AdjoinRoot.mk M (A %ₘ M) = AdjoinRoot.mk M A := by
  have h := congrArg (AdjoinRoot.mk M) (modByMonic_add_div A M)
  simpa only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] using h

theorem crtTop_dvd {E Q : Pol} (hq : Q.Monic) (he : IsCoprime E Q) :
    Q ∣ crtTop E Q * E + shift := by
  rw [← CharTwo.sub_eq_add, ← AdjoinRoot.mk_eq_mk, map_mul, crtTop, crt_mk_mod, map_mul,
    mul_assoc, mul_comm _ (AdjoinRoot.mk Q E), modInv_mk hq he, mul_one]

private theorem crt_exchange (D E s : Pol) :
    (shift+s*D)*E = shift*(D+E)+D*(s*E+shift) := by
  rw [← CharTwo.sub_eq_add (s*E) shift]
  ring

theorem crtNum_mul {D E g Y : Pol} (hg : g.Monic) (hy : Y.Monic)
    (hey : IsCoprime E (g*Y)) (hj : g ∣ shift*(D+E)) :
    g*crtNum D E g Y = shift+crtTop E (g*Y)*D := by
  apply EuclideanDomain.mul_div_cancel' hg.ne_zero
  apply hey.of_mul_right_left.symm.dvd_of_dvd_mul_right
  rw [crt_exchange]
  exact dvd_add hj (dvd_mul_of_dvd_right
    ((dvd_mul_right g Y).trans (crtTop_dvd (hg.mul hy) hey)) D)

/-- The numerator relation holds before taking any residue class.
In particular no inverse of the common factor is used. -/
theorem crtNum_relation {D E g Y : Pol} (hg : g.Monic) (hy : Y.Monic)
    (hey : IsCoprime E (g*Y)) (hj : g ∣ shift*(D+E)) :
    crtNum D E g Y * E = shift*(D+E)/g +
      (Y*D) * ((crtTop E (g*Y)*E + shift)/(g*Y)) := by
  apply mul_left_cancel₀ hg.ne_zero
  rw [← mul_assoc, crtNum_mul hg hy hey hj, crt_exchange, mul_add g,
    EuclideanDomain.mul_div_cancel' hg.ne_zero hj]
  congr 1
  conv_lhs => rw [← EuclideanDomain.mul_div_cancel' (hg.mul hy).ne_zero
    (crtTop_dvd (hg.mul hy) hey)]
  ring

theorem crtNum_gcd {D E g Y : Pol} (hg : g.Monic) (hy : Y.Monic)
    (hey : IsCoprime E (g*Y)) (hj : g ∣ shift*(D+E)) :
    gcd (crtNum D E g Y) (Y*D) ∣ shift*(D+E) := by
  have h := dvd_mul_of_dvd_left (gcd_dvd_left (crtNum D E g Y) (Y*D)) E
  rw [crtNum_relation hg hy hey hj] at h
  have h' := (dvd_add_left (dvd_mul_of_dvd_left (gcd_dvd_right (crtNum D E g Y) (Y*D))
    ((crtTop E (g*Y)*E + shift)/(g*Y)))).mp h
  exact h'.trans (by
    exact ⟨g, by rw [mul_comm _ g, EuclideanDomain.mul_div_cancel' hg.ne_zero hj]⟩)

theorem crtTop_lt {E Q : Pol} (hq : Q.Monic) (hpos : 0 < Q.natDegree) :
    (crtTop E Q).natDegree < Q.natDegree := by
  apply natDegree_modByMonic_lt _ hq
  intro h
  rw [h, natDegree_one] at hpos
  omega

theorem crtNum_lt {D E g Y : Pol} (hg : g.Monic) (hy : Y.Monic)
    (hD : D.Monic) (hy4 : 4 ≤ Y.natDegree) :
    (crtNum D E g Y).natDegree < (Y*D).natDegree := by
  have hp : 0 < (g*Y).natDegree := by rw [hg.natDegree_mul hy]; omega
  have hs := crtTop_lt (E:=E) (hg.mul hy) hp
  have hd := natDegree_mul_le (p:=crtTop E (g*Y)) (q:=D)
  have ha := natDegree_add_le shift (crtTop E (g*Y)*D)
  rw [crt_shift_degree] at ha
  rw [hg.natDegree_mul hy] at hs
  rw [crtNum, ← divByMonic_eq_div _ hg, natDegree_divByMonic _ hg, hy.natDegree_mul hD]
  omega

end
end SuperPolyChar2.Part62
