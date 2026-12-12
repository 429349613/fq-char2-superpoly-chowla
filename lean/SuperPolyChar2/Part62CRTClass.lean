import SuperPolyChar2.Part62CRTArithmetic

/-! # Explicit congruence class of a compatible binary pair -/

namespace SuperPolyChar2.Part62
open Polynomial Finset Part46f
open scoped Classical Topology
noncomputable section

/-- The quotient coordinate may be used without a final reduction.
Changing the representative just adds a multiple of the joint modulus. -/
def crtRep (D E g X₁ Y : Pol) : Pol :=
  crtTop E (g*Y) + (g*Y) * (crtNum D E g Y * modInv (Y*D) X₁)

private theorem crtRep_left {D E g X₁ Y : Pol}
    (hg : g.Monic) (hx : X₁.Monic) (hy : Y.Monic) (hxy : IsCoprime X₁ Y)
    (hdx : IsCoprime D (g*X₁)) (hey : IsCoprime E (g*Y)) (hj : g ∣ shift*(D+E)) :
    g*X₁ ∣ D*crtRep D E g X₁ Y + shift := by
  have cop : IsCoprime (Y*D) X₁ := (hxy.mul_right hdx.of_mul_right_right.symm).symm
  let t := crtNum D E g Y
  let r := t * modInv (Y*D) X₁
  have hx' : X₁ ∣ t + (Y*D)*r := by
    rw [← CharTwo.sub_eq_add, ← AdjoinRoot.mk_eq_mk, map_mul]
    dsimp only [r]
    rw [map_mul _ t (modInv (Y*D) X₁), mul_left_comm, modInv_mk hx cop, mul_one]
  have eq : D*crtRep D E g X₁ Y + shift = g*(t+(Y*D)*r) := by
    dsimp only [crtRep,r,t]
    rw [mul_add g (crtNum D E g Y), crtNum_mul hg hy hey hj]
    ring
  rw [eq]
  exact mul_dvd_mul_left _ hx'

private theorem crtRep_right {D E g X₁ Y : Pol}
    (hg : g.Monic) (hy : Y.Monic) (hey : IsCoprime E (g*Y)) :
    g*Y ∣ E*crtRep D E g X₁ Y + shift := by
  let r := crtNum D E g Y * modInv (Y*D) X₁
  have eq : E*crtRep D E g X₁ Y + shift =
      crtTop E (g*Y)*E + shift + (g*Y) * (E*r) := by
    dsimp only [crtRep,r]
    ring
  rw [eq]
  exact dvd_add (crtTop_dvd (hg.mul hy) hey) (dvd_mul_right _ _)

private theorem crt_row_iff {D P R : Pol} (h : IsCoprime D P)
    (hr : P ∣ D*R+shift) (A : Pol) :
    P ∣ D*A+shift ↔ P ∣ A+R := by
  rw [← dvd_sub_left hr,
    show D*A+shift-(D*R+shift) = D*(A-R) by ring, CharTwo.sub_eq_add]
  exact ⟨fun hz => h.symm.dvd_of_dvd_mul_left hz, fun hz => dvd_mul_of_dvd_right hz _⟩

private theorem crt_two_multiples {g X₁ Y : Pol} (hg : g.Monic) (hxy : IsCoprime X₁ Y)
    (Z : Pol) : g*X₁ ∣ Z ∧ g*Y ∣ Z ↔ X₁*(g*Y) ∣ Z := by
  rw [mul_left_comm X₁ g Y]
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨W,rfl⟩ := (dvd_mul_right g X₁).trans hx
    rw [mul_dvd_mul_iff_left hg.ne_zero] at hx hy ⊢
    exact hxy.mul_dvd hx hy
  · exact fun h => ⟨(mul_dvd_mul_left g (dvd_mul_right X₁ Y)).trans h,
      (mul_dvd_mul_left g (dvd_mul_left Y X₁)).trans h⟩

/-- The intersection is one residue class even when the common factor
shares a prime with one or both quotient moduli. -/
theorem joint_class {N : ℕ} {D E g X₁ Y : Pol}
    (hg : g.Monic) (hx : X₁.Monic) (hy : Y.Monic) (hxy : IsCoprime X₁ Y)
    (hdx : IsCoprime D (g*X₁)) (hey : IsCoprime E (g*Y)) (hj : g ∣ shift*(D+E)) :
    joint N D E (g*X₁) (g*Y) =
      ∑ A ∈ monics K N, if X₁*(g*Y) ∣ A+crtRep D E g X₁ Y then (1:ℝ) else 0 := by
  unfold joint
  apply sum_congr rfl
  intro A _
  simp only [crt_row_iff hdx (crtRep_left hg hx hy hxy hdx hey hj) A,
    crt_row_iff hey (crtRep_right (D:=D) (X₁:=X₁) hg hy hey) A,
    crt_two_multiples hg hxy]

theorem crt_gcd_pair_dvd {g X₁ Y : Pol} (hxy : IsCoprime X₁ Y) :
    gcd (g*X₁) (g*Y) ∣ g := by
  obtain ⟨s,t,h⟩ := hxy
  have e : s*(g*X₁)+t*(g*Y)=g := by
    rw [show s*(g*X₁)+t*(g*Y) = g*(s*X₁+t*Y) by ring, h, mul_one]
  have hd := dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left (g*X₁) (g*Y)) s)
    (dvd_mul_of_dvd_right (gcd_dvd_right (g*X₁) (g*Y)) t)
  rwa [e] at hd

theorem crt_gcd_pair_degree {g X₁ Y : Pol} (hg : g.Monic) (hxy : IsCoprime X₁ Y) :
    (gcd (g*X₁) (g*Y)).natDegree = g.natDegree := by
  have hd := crt_gcd_pair_dvd (g:=g) hxy
  have hd' := dvd_gcd (dvd_mul_right g X₁) (dvd_mul_right g Y)
  exact le_antisymm (natDegree_le_of_dvd hd hg.ne_zero)
    (natDegree_le_of_dvd hd' (ne_zero_of_dvd_ne_zero hg.ne_zero hd))

theorem crt_zPair {N l : ℕ} {D E g X₁ Y : Pol}
    (hg : g.Monic) (hx : X₁.Monic) (hy : Y.Monic)
    (hiD : Irreducible D) (hiE : Irreducible E) (hxy : IsCoprime X₁ Y)
    (hdx : IsCoprime D (g*X₁)) (hey : IsCoprime E (g*Y)) (hj : g ∣ shift*(D+E))
    (hl : l = g.natDegree+X₁.natDegree+Y.natDegree) :
    zPair N D E (g*X₁) (g*Y) = (2:ℝ)^N / 2^l := by
  have good : (¬D ∣ g*X₁) ∧ (¬E ∣ g*Y) ∧ gcd (g*X₁) (g*Y) ∣ shift*(D+E) :=
    ⟨hiD.coprime_iff_not_dvd.mp hdx, hiE.coprime_iff_not_dvd.mp hey,
      (crt_gcd_pair_dvd hxy).trans hj⟩
  rw [zPair, ite_eq_left good, hg.natDegree_mul hx, hg.natDegree_mul hy,
    crt_gcd_pair_degree hg hxy, hl, pow_add, pow_add, pow_add, pow_add]
  field_simp

end
end SuperPolyChar2.Part62
