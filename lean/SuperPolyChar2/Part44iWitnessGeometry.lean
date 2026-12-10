import SuperPolyChar2.Part44iCenteredWitnesses

/-! # Degree boxes on both input parities and the squarefree-row witness -/
namespace SuperPolyChar2.Part44i
open Polynomial Char2Chowla.Part27a1 Part32a
variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

/-- Subtract the image of the monic head; the same formula handles either
parity of the total degree. -/
theorem axis_box_offset {A d : ℕ} {π : F[X]} (hπ : π.Monic)
    (hd : A+π.natDegree≤2*d+1) (x : MonicDegK F A) :
    (axisD π x.1-axisD π (X^A)).degree < (↑d:WithBot ℕ) := by
  by_cases h : axisD π x.1-axisD π (X^A) = 0
  · simp [h]
  rw [degree_eq_natDegree h]
  apply WithBot.coe_lt_coe.mpr
  by_contra! hn
  let j := (axisD π x.1-axisD π (X^A)).natDegree
  have hj : d≤j := hn
  have hx := Polynomial.natDegree_mul hπ.ne_zero x.2.1.ne_zero
  rw [x.2.2] at hx
  have hy : (π*(X:F[X])^A).natDegree=π.natDegree+A := by
    rw [Polynomial.natDegree_mul hπ.ne_zero (pow_ne_zero _ X_ne_zero),natDegree_X_pow]
  have hc : (π*x.1).coeff (2*j+1) = (π*(X:F[X])^A).coeff (2*j+1) := by
    by_cases he : 2*j+1=π.natDegree+A
    · rw [←hx] at he
      rw [he,coeff_natDegree,(hπ.mul x.2.1).leadingCoeff,hx,←hy,coeff_natDegree,
        (hπ.mul (monic_X_pow A)).leadingCoeff]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hk : (axisD π x.1-axisD π (X^A)).coeff j=0 := by
    simp only [coeff_sub,axisD,coeff_split1K,hc,sub_self]
  exact (leadingCoeff_ne_zero.mpr h) hk

/-- On a squarefree decomposition b=S R², the witness predicate is the
same divisibility test that the two dilated rows use on the fibre. -/
theorem witness_on_factored_slope {π S R b h x p : F[X]} (hp : Irreducible p)
    (hb : b=S*R^2) (hn : ¬p∣b) :
    (p∣b*x+axisD π (b*h)) ↔ p∣S*R*x+axisD π (S*h) := by
  have hr : ¬p∣R := fun hc => hn (hb ▸ dvd_mul_of_dvd_right (dvd_pow hc (by decide : 2≠0)) _)
  rw [hb,show S*R^2*h=R^2*(S*h) by ring,Part34.axisD_mul_sq,
    show S*R^2*x+R*axisD π (S*h)=R*(S*R*x+axisD π (S*h)) by ring]
  exact ⟨fun h => (hp.prime.dvd_mul.mp h).resolve_left hr,fun h => dvd_mul_of_dvd_right h _⟩

end SuperPolyChar2.Part44i
