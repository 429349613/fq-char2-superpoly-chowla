import SuperPolyChar2.Part54CStripPolynomialRectangle

/-! # Actual polynomial hyperbola error in the both-incomplete range -/
namespace SuperPolyChar2.Part54CStripPolynomialError
open Finset Polynomial Char2Chowla.Part27a1 UniqueFactorizationMonoid Part47e
open Part53FiniteGaussBinary Part54CMixedCompletion
open scoped Classical
noncomputable section

theorem hyperbola_error {c Q C J D t : F[X]}
    (hc : c.Monic) (hs : Squarefree c) (hm : 0<c.natDegree)
    (A B : ℕ) (ha : A ≤ c.natDegree) (hb : B ≤ c.natDegree)
    (hQ : IsCoprime Q c) (hJ : IsCoprime J c) (hT : IsCoprime t c) :
    |(hyperbolaCount A B Q C J D c t : ℝ) -
      (2:ℝ)^(A+B)*(residueUnitCount c:ℝ)/(2:ℝ)^(2*c.natDegree)| ≤
      (4:ℝ)^(normalizedFactors c).toFinset.card * Real.sqrt ((2:ℝ)^c.natDegree) := by
  let _ : Fintype (AdjoinRoot c) := Part46l4.residueFintype hc
  let _ : Fintype (AdjoinRoot c)ˣ := Fintype.ofFinite _
  have Qunit := (Part46l5.unit_mk_iff c Q).mpr hQ
  have Junit := (Part46l5.unit_mk_iff c J).mpr hJ
  have Tunit := (Part46l5.unit_mk_iff c t).mpr hT
  rw [Part54CStripPolynomialRectangle.hyperbola_eq_actual hc A B ha hb
      Qunit.unit Junit.unit Tunit.unit Qunit.unit_spec Junit.unit_spec Tunit.unit_spec,
      Part46l5.residue_unit_count_eq_card_units hc,Nat.card_eq_fintype_card]
  exact Part54CStripActualRectangle.binary_error hc hs hm A B ha hb _ _ _ _ _

end
end SuperPolyChar2.Part54CStripPolynomialError
#print axioms SuperPolyChar2.Part54CStripPolynomialError.hyperbola_error
