import SuperPolyChar2.Part53MixedBandBridge
import SuperPolyChar2.Part53ModeBudget
import SuperPolyChar2.Part53BoxParseval

/-! # Fourth budget for the actual principal ray coefficient -/
namespace SuperPolyChar2.Part53PrincipalBand
open Polynomial Finset Char2Chowla.Part27a1
open Part47c Part47e Part53RaySeries Part53RayInversion Part53GaussShell
open Part53FiniteGaussSupport Part53MixedBandBridge Part53HayesBinary
open scoped Classical
noncomputable section

abbrev F := ZMod 2
attribute [local instance] fintypeMonicDegK

theorem finiteInverse_principal {M : F[X]} [Fintype (AdjoinRoot M)] {k : ℕ}
    (P : F[X]) (cop : IsCoprime P M) :
    (finiteInverse (1 : MulChar (Ray M k) ℂ)).value P=1 := by
  let u : (AdjoinRoot M)ˣ := ((Part46l4.unit_mk_iff _ _).mpr cop).unit
  have hu : (u : AdjoinRoot M)=AdjoinRoot.mk M P :=
    ((Part46l4.unit_mk_iff _ _).mpr cop).unit_spec
  have e := finiteInverse_unit (1 : MulChar (Ray M k) ℂ) u
  rw [hu] at e
  change val (finiteInverse (1 : MulChar (Ray M k) ℂ)) (AdjoinRoot.mk M P)=_ at e
  rw [val_mk] at e
  exact e.trans (MulChar.one_apply (Group.isUnit _))

private theorem finite_normalized_one {M : F[X]} [Fintype (AdjoinRoot M)] {k : ℕ}
    (a : AdjoinRoot M) :
    Part53GaussShell.normalized
      (residueCharacter (finiteInverse (1 : MulChar (Ray M k) ℂ))) a =
    Part53GaussShell.normalized (fun _=>1) a := by
  unfold Part53GaussShell.normalized
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases xu : IsUnit x
  · obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
    rw [ite_eq_left xu,ite_eq_left xu]
    congr 1
    change val (finiteInverse (1 : MulChar (Ray M k) ℂ)) (AdjoinRoot.mk M P)=1
    rw [val_mk]
    exact finiteInverse_principal P ((Part46l4.unit_mk_iff _ _).mp xu)
  · simp [xu]

private theorem is_principal_infinity {M : F[X]} {k : ℕ} :
    infinityInverse (1 : MulChar (Ray M k) ℂ) = 1 := by
  ext x
  change (1 : MulChar (Ray M k) ℂ) (1,x⁻¹)=1
  exact MulChar.one_apply (Group.isUnit _)

private theorem infinity_one_coeff {k : ℕ} (b : Digits k) :
    Part53HayesActualMass.coeff (1 : Part53HayesActualMass.U k →* ℂ)
      (Part53HayesActualMass.digitWeight b) = if b=0 then 1 else 0 := by
  rw [Part53HayesActualMass.coeff_is_digit_transform]
  unfold Part53HayesBinary.normalized
  simp only [MonoidHom.one_apply,one_mul]
  have eq := orthogonal b (0:Digits k)
  have W0 (y : Digits k) : walsh y (0:Digits k) = 1 := by
    simp [walsh,pairing,Char2Chowla.Part1.signZ2_zero]
  simp_rw [W0,mul_one,show ∀ y : Digits k, walsh y b = walsh b y from
    fun y => Part53BoxParseval.walsh_symm y b] at eq
  by_cases h : b=0
  · rw [ite_eq_left h] at eq ⊢
    have e := congrArg Complex.ofReal eq
    simp only [Complex.ofReal_sum,Complex.ofReal_natCast] at e
    rw [e]
    exact div_self (by exact_mod_cast Fintype.card_ne_zero)
  · rw [ite_eq_right h] at eq ⊢
    have e := congrArg Complex.ofReal eq
    simp only [Complex.ofReal_sum,Complex.ofReal_zero] at e
    rw [e,zero_div]

/-- Principal coefficient vanishes for every nontrivial infinity phase;
    for the trivial phase it is precisely the normalized finite factor. -/
theorem actual_principal_coefficient {M : F[X]} (hm : M.Monic) {k : ℕ}
    (a : AdjoinRoot M) (b : Digits k) :
    letI := Part46l4.residueFintype hm
    selectedCoefficient hm (1 : MulChar (Ray M k) ℂ) a b =
      if b=0 then Part53GaussShell.normalized (fun _=>1) a else 0 := by
  let := Part46l4.residueFintype hm
  unfold selectedCoefficient
  rw [mixed_binary_coefficient,finite_normalized_one,is_principal_infinity,infinity_one_coeff]
  split <;> simp

/-- No non-squarefree finite modulus contributes at a unit numerator. -/
theorem principal_finite_nonsquarefree {M : F[X]} [Fintype (AdjoinRoot M)]
    (hm : M.Monic) (ns : ¬Squarefree M) (a : AdjoinRoot M) (au : IsUnit a) :
    Part53GaussShell.normalized (fun _=>1) a = 0 := by
  have ex : ∃ p, Irreducible p ∧ p^2 ∣ M := by
    have e := squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hm.ne_zero
    rw [e] at ns
    push Not at ns
    simpa only [pow_two] using ns
  obtain ⟨p,hp,hd⟩ := ex
  have z := Part53PrincipalGauss.vanish_of_square_divisor hm hp hd au
  unfold Part53GaussShell.normalized Part53PrincipalGauss.principalTransform at *
  have e : (∑ x : AdjoinRoot M, if IsUnit x then
      (1:ℂ)*(Part53FiniteGaussBinary.phase (a*x):ℂ) else 0) = 0 := by
    have eq := congrArg Complex.ofReal z
    simpa only [Complex.ofReal_sum,apply_ite,Complex.ofReal_zero,one_mul] using eq
  rw [e,zero_div]

theorem actual_principal_norm {M : F[X]} (hm : M.Monic) {k : ℕ}
    (a : AdjoinRoot M) (au : IsUnit a) (b : Digits k) :
    ‖selectedCoefficient hm (1 : MulChar (Ray M k) ℂ) a b‖ =
      if b=0 ∧ Squarefree M then (residueUnitCount M:ℝ)⁻¹ else 0 := by
  let := Part46l4.residueFintype hm
  rw [actual_principal_coefficient hm]
  by_cases b0 : b=0
  · by_cases sf : Squarefree M
    · simp only [b0,sf,and_self,ite_true]
      rw [squarefree_shell_norm hm sf a au, Part53ConductorSupport.normalized_unit_count hm]
    · simp [b0,sf,principal_finite_nonsquarefree hm sf a au]
  · simp [b0]

/-- For a positive height retain genuine nontrivial digit phases only.
    This weaker filter than a nonzero last digit is already enough for
    the principal term, and includes the canonical height convention. -/
def principalCell {M : F[X]} (hm : M.Monic) {k : ℕ}
    (a : AdjoinRoot M) (b : Digits k) : ℝ :=
  if IsUnit a ∧ (k=0 ∨ b≠0) then
    ‖selectedCoefficient hm (1 : MulChar (Ray M k) ℂ) a b‖^4 else 0

def principalLayer (d k : ℕ) : ℝ :=
  ∑ M : MonicDegK F d, letI := Part46l4.residueFintype M.property.1
    ∑ a : AdjoinRoot M.val, ∑ b : Digits k, principalCell M.property.1 a b

theorem layer_height_pos (d : ℕ) {k : ℕ} (hk : 0<k) :
    principalLayer d k = 0 := by
  unfold principalLayer
  apply sum_eq_zero
  intro M _
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro b _
  unfold principalCell
  by_cases b0 : b=0
  · simp [b0,hk.ne']
  · simp [actual_principal_coefficient M.property.1,b0]

private theorem modulus_mass_height_zero {M : F[X]} (hm : M.Monic) :
    letI := Part46l4.residueFintype hm
    (∑ a : AdjoinRoot M, ∑ b : Digits 0, principalCell hm a b) ≤
        (residueUnitCount M:ℝ)⁻¹^3 := by
  let := Part46l4.residueFintype hm
  have Z (b : Digits 0) : b=0 := Subsingleton.elim _ _
  have E (a : AdjoinRoot M) :
      (∑ b : Digits 0, principalCell hm a b) =
        if IsUnit a then ‖Part53GaussShell.normalized (fun _=>1) a‖^4 else 0 := by
    rw [sum_eq_single (0:Digits 0)]
    · unfold principalCell
      rw [actual_principal_coefficient hm]
      by_cases au : IsUnit a <;> simp [au]
    · intro b _ bne
      exact (bne (Z b)).elim
    · intro h
      exact (h (mem_univ (0:Digits 0))).elim
  simp_rw [E]
  by_cases sf : Squarefree M
  · have H := Part53ConductorSupport.principal_actual_fourth hm sf
      (finiteInverse (1 : MulChar (Ray M 0) ℂ)) (finiteInverse_principal (k:=0))
    simpa only [finite_normalized_one] using H.le
  · have zz : (∑ a : AdjoinRoot M,
        if IsUnit a then ‖Part53GaussShell.normalized (fun _=>1) a‖^4 else 0)=0 := by
      apply sum_eq_zero
      intro a _
      by_cases au : IsUnit a
      · simp [au,principal_finite_nonsquarefree hm sf a au]
      · simp [au]
    rw [zz]
    positivity

theorem layer_height_zero (d : ℕ) :
    principalLayer d 0 ≤ ∑ M : MonicDegK F d,(residueUnitCount M.val:ℝ)⁻¹^3 := by
  exact sum_le_sum fun M _ => modulus_mass_height_zero M.property.1

/-- Actual normalized principal fourth mass across the same additive
    degree window as the mixed parameter count. -/
def principalWindow (w D : ℕ) : ℝ :=
  ∑ d ∈ range (D+1), ∑ k ∈ range (D+1),
    if w<d+k ∧ d+k≤D then principalLayer d k else 0

theorem principalWindow_to_finite_tail (w D : ℕ) :
    principalWindow w D ≤
      ∑ d ∈ Ico (w+1) (D+1), ∑ M : MonicDegK F d,(residueUnitCount M.val:ℝ)⁻¹^3 := by
  unfold principalWindow
  have H (d : ℕ) (hd : d∈range (D+1)) :
      (∑ k ∈ range (D+1), if w<d+k ∧ d+k≤D then principalLayer d k else 0) =
        if w<d then principalLayer d 0 else 0 := by
    rw [sum_eq_single 0]
    · have hD : d≤D := by have := mem_range.mp hd; omega
      simp [hD]
    · intro k _ hk
      simp [layer_height_pos d (Nat.pos_of_ne_zero hk)]
    · simp
  calc
    _ = ∑ d ∈ range (D+1), if w<d then principalLayer d 0 else 0 := sum_congr rfl H
    _ = ∑ d ∈ Ico (w+1) (D+1), principalLayer d 0 := by
      rw [← sum_filter]
      congr 1
      ext d
      simp only [mem_filter,mem_range,mem_Ico]
      omega
    _ ≤ _ := sum_le_sum fun d _ => layer_height_zero d

private theorem local_totient_layer (d : ℕ) :
    (∑ M : MonicDegK F d,(residueUnitCount M.val:ℝ)⁻¹^3) ≤ 144*(63/128:ℝ)^d := by
  have M : Fintype.card (MonicDegK F d) = 2^d := by
    rw [Fintype.card_eq_nat_card]
    have h := card_monicDegK (K:=F) d
    rw [Fintype.card_eq_nat_card] at h
    simpa only [show qK F=2 by decide] using h
  calc
    _ ≤ ∑ _M : MonicDegK F d,144*(63/256:ℝ)^d :=
      sum_le_sum fun m _=>by
        simpa only [m.property.2] using Part53BinaryTotientTail.reciprocal_cube m.property.1
    _ = _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul,M,Nat.cast_pow,Nat.cast_ofNat]
      rw [show (63/128:ℝ)=2*(63/256) by norm_num,mul_pow]
      ring

theorem principalWindow_bound (w D : ℕ) :
    principalWindow w D ≤ (144*(63/128:ℝ)^(w+1))/(1-63/128) := by
  let r : ℝ := 63/128
  have hr0 : 0≤r := by norm_num [r]
  have hr1 : r<1 := by norm_num [r]
  have G := summable_geometric_of_lt_one hr0 hr1
  calc
    _ ≤ ∑ d ∈ Ico (w+1) (D+1), ∑ M : MonicDegK F d,
        (residueUnitCount M.val:ℝ)⁻¹^3 := principalWindow_to_finite_tail w D
    _ ≤ ∑ d ∈ Ico (w+1) (D+1), 144*r^d :=
      sum_le_sum fun d _ => local_totient_layer d
    _ = (144*r^(w+1))*(∑ j ∈ range (D+1-(w+1)), r^j) := by
      rw [sum_Ico_eq_sum_range]
      simp only [pow_add,mul_assoc,mul_sum]
    _ ≤ (144*r^(w+1))*(∑' j : ℕ,r^j) :=
      mul_le_mul_of_nonneg_left
        (G.sum_le_tsum _ (fun j _ => pow_nonneg hr0 j)) (by positivity)
    _ = _ := by rw [tsum_geometric_of_lt_one hr0 hr1,div_eq_mul_inv]

/-- Attach the parameter count to the very same residue numerators
    whose coefficients are summed in principalLayer. -/
theorem actual_parameters_at_layer (d k : ℕ) :
    (∑ M : MonicDegK F d, letI := Part46l4.residueFintype M.property.1
       Fintype.card (AdjoinRoot M.val) * Fintype.card (Digits k)) =
    2^(2*d+k) := by
  have L (M : MonicDegK F d) :
      letI := Part46l4.residueFintype M.property.1
      Fintype.card (AdjoinRoot M.val) = 2^d := by
    rw [Fintype.card_eq_nat_card,
      Nat.card_congr (AdjoinRoot.powerBasisAux' M.property.1).equivFun.toEquiv,
      Nat.card_eq_fintype_card]
    simp [M.property.2]
  have M : Fintype.card (MonicDegK F d) = 2^d := by
    rw [Fintype.card_eq_nat_card]
    have h := card_monicDegK (K:=F) d
    rw [Fintype.card_eq_nat_card] at h
    simpa only [show qK F=2 by decide] using h
  have B : Fintype.card (Digits k)=2^k := by simp [Digits]
  simp_rw [L,B]
  simp only [sum_const,card_univ,nsmul_eq_mul,M]
  change (2:ℕ)^d*(2^d*2^k)=2^(2*d+k)
  rw [show 2*d+k=d+(d+k) by omega,pow_add (2:ℕ) d (d+k),pow_add (2:ℕ) d k]

theorem actual_window_parameter_bound (w D : ℕ) :
    (∑ d ∈ range (D+1), ∑ k ∈ range (D+1),
      if w<d+k ∧ d+k≤D then
        ∑ M : MonicDegK F d, letI := Part46l4.residueFintype M.property.1
          Fintype.card (AdjoinRoot M.val) * Fintype.card (Digits k)
      else 0) ≤ (D+1)^2*(2:ℕ)^(2*D) := by
  simp_rw [actual_parameters_at_layer]
  refine le_trans ?_ (Part53ModeBudget.mixed_card_bound D)
  apply sum_le_sum
  intro d _
  apply sum_le_sum
  intro k _
  rw [Part53ModeBudget.binary_parameter_count]
  by_cases h : w<d+k ∧ d+k≤D
  · simp [h]
  · simp [h]

end
end SuperPolyChar2.Part53PrincipalBand
#print axioms SuperPolyChar2.Part53PrincipalBand.actual_principal_coefficient
#print axioms SuperPolyChar2.Part53PrincipalBand.actual_principal_norm
#print axioms SuperPolyChar2.Part53PrincipalBand.principalWindow_bound

#print axioms SuperPolyChar2.Part53PrincipalBand.actual_window_parameter_bound





