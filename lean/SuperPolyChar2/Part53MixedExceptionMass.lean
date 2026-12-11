import SuperPolyChar2.Part53JointInducedMass

/-! # Binary mixed fourth mass summed over actual finite cofactors -/
namespace SuperPolyChar2.Part53MixedExceptionMass
open Polynomial Finset Char2Chowla.Part27a1 Part47c Part47e
open Part53ConductorSupport Part53GaussShell Part53FiniteGaussSupport
open scoped Classical
noncomputable section

attribute [local instance] fintypeMonicDegK

private theorem infinity_mass {k : ℕ} (xi : Part53HayesActualMass.U k →* ℂ)
    (hxi : ∀ hk : 0 < k, xi (Part53HayesActualMass.lastDigit k hk) ≠ 1) :
    (∑ b : Part53HayesBinary.Digits k,
      ‖Part53HayesActualMass.coeff xi (Part53HayesActualMass.digitWeight b)‖^4) ≤
        ((2:ℝ)⁻¹)^(2*((k-1)/2)) := by
  by_cases hk : 0 < k
  · exact Part53HayesActualMass.binary_primitive_fourth hk xi (hxi hk)
  · have hz : k=0 := by omega
    subst k
    have W (a x : Part53HayesBinary.Digits 0) : Part53HayesBinary.walsh a x = 1 := by
      simp [Part53HayesBinary.walsh, Part53HayesBinary.pairing, Char2Chowla.Part1.signZ2_zero]
    simp_rw [Part53HayesActualMass.coeff_is_digit_transform]
    simp [Part53HayesBinary.normalized, W,
      Part53HayesActualMass.chi_norm]

/-- The true joint additive fourth mass, using the quotient-ring finiteness
    attached to the actual monic polynomial and a fixed-height digit layer. -/
def mass {A B : F[X]} (hm : (A*B).Monic) (chi : PolynomialCharacter (A*B))
    {k : ℕ} (xi : Part53HayesActualMass.U k →* ℂ) : ℝ :=
  letI := Part46l4.residueFintype hm
  ∑ a : AdjoinRoot (A*B), ∑ b : Part53HayesBinary.Digits k,
    if IsUnit a then ‖normalized (residueCharacter chi) a *
       Part53HayesActualMass.coeff xi (Part53HayesActualMass.digitWeight b)‖^4 else 0

theorem mass_bound {A B : F[X]} (ha : A.Monic) (hb : B.Monic)
    (cop : IsCoprime A B) (sf : Squarefree B)
    (psi : PolynomialCharacter A) (prim : Part48b.Primitive psi)
    (chi : PolynomialCharacter (A*B))
    (ind : ∀ P : F[X], IsCoprime P (A*B) → chi.value P = psi.value P)
    {k : ℕ} (xi : Part53HayesActualMass.U k →* ℂ)
    (hxi : ∀ hk : 0 < k, xi (Part53HayesActualMass.lastDigit k hk) ≠ 1) :
    mass (ha.mul hb) chi xi ≤
      (144*(63/64:ℝ)^A.natDegree*((2:ℝ)⁻¹)^(2*((k-1)/2))) *
        (residueUnitCount B:ℝ)⁻¹^3 := by
  let := Part46l4.residueFintype ha
  let := Part46l4.residueFintype hb
  let := Part46l4.residueFintype (ha.mul hb)
  let G (a : AdjoinRoot (A*B)) : ℝ :=
    if IsUnit a then ‖normalized (residueCharacter chi) a‖^4 else 0
  let H (b : Part53HayesBinary.Digits k) : ℝ :=
    ‖Part53HayesActualMass.coeff xi (Part53HayesActualMass.digitWeight b)‖^4
  have E (a) (b) : (if IsUnit a then
      ‖normalized (residueCharacter chi) a *
       Part53HayesActualMass.coeff xi (Part53HayesActualMass.digitWeight b)‖^4 else 0)
      = G a * H b := by
    by_cases hu : IsUnit a <;> simp [G,H,hu,mul_pow]
  unfold mass
  simp_rw [E,← mul_sum,← sum_mul]
  have gBound : (∑ a,G a) ≤
      (144*(63/64:ℝ)^A.natDegree)*(residueUnitCount B:ℝ)⁻¹^3 := by
    by_cases pos : 0 < A.natDegree
    · change (∑ a, if IsUnit a then ‖normalized (residueCharacter chi) a‖^4 else 0) ≤ _
      rw [actual_shell_fourth ha hb pos cop sf chi psi prim ind]
      exact mul_le_mul_of_nonneg_right (finite_core_decay ha) (by positivity)
    · have hA : A=1 := eq_one_of_monic_natDegree_zero ha (by omega)
      have pr (P) (Pu : IsCoprime P (A*B)) : chi.value P = 1 :=
        (ind P Pu).trans ((psi.periodic P 1 (hA.symm ▸ (one_dvd _))).trans (map_one _))
      have hAB : A*B=B := by simp [hA]
      change (∑ a, if IsUnit a then ‖normalized (residueCharacter chi) a‖^4 else 0) ≤ _
      rw [principal_actual_fourth (ha.mul hb) (hAB.symm ▸ sf) chi pr, hAB, hA]
      simp only [natDegree_one,pow_zero,mul_one]
      nlinarith [show 0≤(residueUnitCount B:ℝ)⁻¹^3 by positivity]
  calc
    (∑ a,G a)*(∑ b,H b) ≤
        ((144*(63/64:ℝ)^A.natDegree)*(residueUnitCount B:ℝ)⁻¹^3) *
        ((2:ℝ)⁻¹)^(2*((k-1)/2)) :=
      mul_le_mul gBound (infinity_mass xi hxi) (by unfold H; positivity) (by positivity)
    _ = _ := by ring

/-- The coprime squarefree cofactor conditions are consequences of a
    nonzero mass, so the global family need not assume them beforehand. -/
theorem mass_bound_of_induced {A B : F[X]} (ha : A.Monic) (hb : B.Monic)
    (psi : PolynomialCharacter A) (prim : Part48b.Primitive psi)
    (chi : PolynomialCharacter (A*B))
    (ind : ∀ P : F[X], IsCoprime P (A*B) → chi.value P = psi.value P)
    {k : ℕ} (xi : Part53HayesActualMass.U k →* ℂ)
    (hxi : ∀ hk : 0 < k, xi (Part53HayesActualMass.lastDigit k hk) ≠ 1) :
    mass (ha.mul hb) chi xi ≤
      (144*(63/64:ℝ)^A.natDegree*((2:ℝ)⁻¹)^(2*((k-1)/2))) *
        (residueUnitCount B:ℝ)⁻¹^3 := by
  by_cases ok : IsCoprime A B ∧ Squarefree B
  · exact mass_bound ha hb ok.1 ok.2 psi prim chi ind xi hxi
  let := Part46l4.residueFintype (ha.mul hb)
  have z (a : AdjoinRoot (A*B)) (au : IsUnit a) :
      normalized (residueCharacter chi) a = 0 := by
    by_contra ne
    apply ok
    refine shell_support (ha.mul hb) chi ?_ au ne
    intro x y hx hy hxy
    rw [ind x hx, ind y hy]
    exact psi.periodic x y hxy
  have M : mass (ha.mul hb) chi xi = 0 := by
    unfold mass
    apply sum_eq_zero
    intro a _
    apply sum_eq_zero
    intro b _
    by_cases au : IsUnit a <;> simp [au, z a]
  rw [M]
  positivity

private theorem direct_cube_layer (d : ℕ) :
    (∑ m : MonicDegK F d,(residueUnitCount m.val:ℝ)⁻¹^3)≤144*(63/128:ℝ)^d := by
  calc
    _ ≤ ∑ _m : MonicDegK F d,144*(63/256:ℝ)^d :=
      sum_le_sum fun m _=>by simpa only [m.property.2] using Part53BinaryTotientTail.reciprocal_cube m.property.1
    _ = _ := by
      have H : Fintype.card (MonicDegK F d) = 2^d := by
        rw [Fintype.card_eq_nat_card]
        have h := card_monicDegK (K:=F) d
        rw [Fintype.card_eq_nat_card] at h
        simpa only [show qK F=2 by decide] using h
      simp only [sum_const,card_univ,nsmul_eq_mul,H,Nat.cast_pow,Nat.cast_ofNat]
      rw [show (63/128:ℝ)=2*(63/256) by norm_num,mul_pow]
      ring


/- The total degree tail decays geometrically, uniformly in the upper cutoff. -/
set_option maxHeartbeats 1500000 in
private theorem direct_cube_tail (w L : ℕ) :
    (∑ j ∈ Finset.range L, ∑ m : MonicDegK F (w+j),
      (residueUnitCount m.val : ℝ)⁻¹^3) ≤
      (144*(63/128:ℝ)^w)/(1-63/128) := by
  let r : ℝ := 63/128
  have hr0 : 0 ≤ r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have S := summable_geometric_of_lt_one hr0 hr1
  calc
    _ ≤ ∑ j ∈ Finset.range L, 144*r^(w+j) :=
      sum_le_sum fun j _ => direct_cube_layer (w+j)
    _ = (144*r^w)*(∑ j ∈ Finset.range L, r^j) := by
      simp only [pow_add, mul_assoc, Finset.mul_sum]
    _ ≤ (144*r^w)*(∑' j : ℕ, r^j) := by
      exact mul_le_mul_of_nonneg_left
        (S.sum_le_tsum _ (fun j _ => pow_nonneg hr0 j)) (by positivity)
    _ = _ := by rw [tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]



def cofactorMass {A : F[X]} (ha : A.Monic) {k : ℕ}
    (xi : Part53HayesActualMass.U k →* ℂ) (w L : ℕ)
    (lift : ∀ j (B : MonicDegK F (w+j)), Option (PolynomialCharacter (A*B.val))) : ℝ :=
  ∑ j ∈ range L, ∑ B : MonicDegK F (w+j),
    match lift j B with
    | none => 0
    | some chi => mass (ha.mul B.property.1) chi xi

/-- A cofactor family contributes only where a lift exists. There is
    one finite row per actual monic polynomial, not an additional
    multiplicity for different choices of inducing presentation. -/
theorem cofactor_tail {A : F[X]} (ha : A.Monic)
    (psi : PolynomialCharacter A) (prim : Part48b.Primitive psi)
    {k : ℕ} (xi : Part53HayesActualMass.U k →* ℂ)
    (hxi : ∀ hk : 0 < k, xi (Part53HayesActualMass.lastDigit k hk) ≠ 1)
    (w L : ℕ)
    (lift : ∀ j (B : MonicDegK F (w+j)), Option (PolynomialCharacter (A*B.val)))
    (valid : ∀ j (B : MonicDegK F (w+j)) chi, lift j B = some chi →
      ∀ P : F[X], IsCoprime P (A*B.val) → chi.value P = psi.value P) :
    cofactorMass ha xi w L lift ≤
      (144*(63/64:ℝ)^A.natDegree*((2:ℝ)⁻¹)^(2*((k-1)/2))) *
        ((144*(63/128:ℝ)^w)/(1-63/128)) := by
  unfold cofactorMass
  let c := 144*(63/64:ℝ)^A.natDegree*((2:ℝ)⁻¹)^(2*((k-1)/2))
  calc
    _ ≤ ∑ j ∈ range L, ∑ B : MonicDegK F (w+j),
        c * (residueUnitCount B.val:ℝ)⁻¹^3 := by
      apply sum_le_sum
      intro j _
      apply sum_le_sum
      intro B _
      split
      · unfold c
        positivity
      · rename_i chi e
        exact mass_bound_of_induced ha B.property.1 psi prim chi (valid j B chi e) xi hxi
    _ = c * (∑ j ∈ range L, ∑ B : MonicDegK F (w+j),
        (residueUnitCount B.val:ℝ)⁻¹^3) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
    _ ≤ c * ((144*(63/128:ℝ)^w)/(1-63/128)) := by
      have hc : 0 ≤ c := by unfold c; positivity
      have h := direct_cube_tail w L
      exact mul_le_mul_of_nonneg_left h hc

private theorem anti_pow {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) {a b : ℕ}
    (hab : a ≤ b) : x^b ≤ x^a := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hab
  rw [hd,pow_add]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx h1)

private theorem compressed_exponents (d k w : ℕ) :
    (63/64:ℝ)^d * ((2:ℝ)⁻¹)^(2*((k-1)/2)) *
      (63/128:ℝ)^(w-(d+k)) ≤ 4*(63/64:ℝ)^w := by
  let r := 2*((k-1)/2)
  let l := w-(d+k)
  have hk : k ≤ r+2 := by unfold r; omega
  have htotal : w ≤ d+k+l := by unfold l; omega
  have hi : ((2:ℝ)⁻¹)^r ≤ 4*(63/64:ℝ)^k := by
    have h := anti_pow (x := (2:ℝ)⁻¹) (by norm_num) (by norm_num) hk
    rw [pow_add] at h
    have hL : ((2:ℝ)⁻¹)^k ≤ (63/64:ℝ)^k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    norm_num at h
    linarith
  have hl : (63/128:ℝ)^l ≤ (63/64:ℝ)^l :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  change (63/64:ℝ)^d * ((2:ℝ)⁻¹)^r * (63/128:ℝ)^l ≤ _
  calc
    _ ≤ ((63/64:ℝ)^d * (4*(63/64:ℝ)^k)) * (63/64:ℝ)^l := by gcongr
    _ = 4*(63/64:ℝ)^(d+k+l) := by rw [pow_add,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (anti_pow (by norm_num) (by norm_num) htotal)
      (by norm_num)

/-- Uniform summed upper bound at the mixed box cutoff: the weakest allowable
    cofactor degree is total cutoff minus finite core and infinity height. -/
theorem mixed_band {A : F[X]} (ha : A.Monic)
    (psi : PolynomialCharacter A) (prim : Part48b.Primitive psi)
    {k : ℕ} (xi : Part53HayesActualMass.U k →* ℂ)
    (hxi : ∀ hk : 0 < k, xi (Part53HayesActualMass.lastDigit k hk) ≠ 1)
    (w L : ℕ)
    (lift : ∀ j (B : MonicDegK F ((w-(A.natDegree+k))+j)),
      Option (PolynomialCharacter (A*B.val)))
    (valid : ∀ j (B : MonicDegK F ((w-(A.natDegree+k))+j)) chi, lift j B = some chi →
      ∀ P : F[X], IsCoprime P (A*B.val) → chi.value P = psi.value P) :
    cofactorMass ha xi (w-(A.natDegree+k)) L lift ≤
      (4*144*144/(1-63/128):ℝ)*(63/64:ℝ)^w := by
  have h := compressed_exponents A.natDegree k w
  calc
    _ ≤ (144*(63/64:ℝ)^A.natDegree*((2:ℝ)⁻¹)^(2*((k-1)/2))) *
        ((144*(63/128:ℝ)^(w-(A.natDegree+k)))/(1-63/128)) :=
      cofactor_tail ha psi prim xi hxi (w-(A.natDegree+k)) L lift valid
    _ = (144*144/(1-63/128):ℝ) *
        ((63/64:ℝ)^A.natDegree * ((2:ℝ)⁻¹)^(2*((k-1)/2)) *
        (63/128:ℝ)^(w-(A.natDegree+k))) := by ring
    _ ≤ (144*144/(1-63/128):ℝ) * (4*(63/64:ℝ)^w) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

/-- For a fixed primitive character, charge one lift on each actual
    monic cofactor whenever the induced finite character exists. -/
def chosenLift {A : F[X]} (psi : PolynomialCharacter A) (B : F[X]) :
    Option (PolynomialCharacter (A*B)) :=
  if h : ∃ chi : PolynomialCharacter (A*B),
      ∀ P : F[X], IsCoprime P (A*B) → chi.value P = psi.value P
  then some (Classical.choose h) else none

theorem chosenLift_valid {A B : F[X]} (psi : PolynomialCharacter A)
    (chi : PolynomialCharacter (A*B)) (h : chosenLift psi B = some chi) :
    ∀ P : F[X], IsCoprime P (A*B) → chi.value P = psi.value P := by
  unfold chosenLift at h
  split at h
  · rename_i ex
    have e := Option.some.inj h
    exact e ▸ Classical.choose_spec ex
  · contradiction

theorem chosenLift_none_iff {A B : F[X]} (psi : PolynomialCharacter A) :
    chosenLift psi B = none ↔
      ¬∃ chi : PolynomialCharacter (A*B),
        ∀ P : F[X], IsCoprime P (A*B) → chi.value P = psi.value P := by
  unfold chosenLift
  split <;> simp_all

set_option maxHeartbeats 1800000 in
theorem actual_mixed_band {A : F[X]} (ha : A.Monic)
    (psi : PolynomialCharacter A) (prim : Part48b.Primitive psi)
    {k : ℕ} (xi : Part53HayesActualMass.U k →* ℂ)
    (hxi : ∀ hk : 0 < k, xi (Part53HayesActualMass.lastDigit k hk) ≠ 1)
    (w L : ℕ) :
    cofactorMass ha xi (w-(A.natDegree+k)) L (fun _ B => chosenLift psi B.val) ≤
      (4*144*144/(1-63/128):ℝ)*(63/64:ℝ)^w := by
  exact mixed_band ha psi prim xi hxi w L (fun _ B => chosenLift psi B.val)
    (fun _ _ chi eq => chosenLift_valid psi chi eq)

end
end SuperPolyChar2.Part53MixedExceptionMass
#print axioms SuperPolyChar2.Part53MixedExceptionMass.mass_bound
#print axioms SuperPolyChar2.Part53MixedExceptionMass.cofactor_tail

#print axioms SuperPolyChar2.Part53MixedExceptionMass.mass_bound_of_induced
#print axioms SuperPolyChar2.Part53MixedExceptionMass.mixed_band

#print axioms SuperPolyChar2.Part53MixedExceptionMass.actual_mixed_band








