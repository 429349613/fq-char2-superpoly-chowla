import SuperPolyChar2.Part48f2ElementaryFourier
import SuperPolyChar2.Part48b2MultiplicativeLargeSieve
import SuperPolyChar2.Part47i4MobiusCoefficients

/-! # Separating the marked prime from a fixed auxiliary modulus -/
namespace SuperPolyChar2.Part48g
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part47c Part47e Part47j Part47k Part46l4 Part48b
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

theorem one_modulus {m a : K[X]} (hm : m.Monic) (ha : IsCoprime a m)
    [Fintype (AdjoinRoot m)] [Fintype (MulChar (AdjoinRoot m) ℂ)] {N : ℕ}
    (w : MonicDegK K N → ℂ) :
    ‖∑ F : MonicDegK K N, if m∣F.1-a then w F else 0‖ ≤
      (residueUnitCount m:ℝ)⁻¹ * ∑ χ : MulChar (AdjoinRoot m) ℂ,
        ‖∑ F : MonicDegK K N, χ (AdjoinRoot.mk m F.1) * w F‖ := by
  classical
  let u := ((unit_mk_iff m a).mpr ha).unit
  let z : AdjoinRoot m := (↑u⁻¹ : AdjoinRoot m)
  let M := residueUnitCount m
  have mp : 0<(M:ℝ) := by
    change 0<(residueUnitCount m:ℝ)
    rw [Part46l5.residue_unit_count_eq_card_units hm]
    exact_mod_cast (Nat.card_pos : 0<Nat.card (AdjoinRoot m)ˣ)
  have coeff (χ : MulChar (AdjoinRoot m) ℂ) : ‖χ z‖=1 :=
    Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u⁻¹)
  have id : (M:ℂ) * (∑ F : MonicDegK K N, if m∣F.1-a then w F else 0) =
      ∑ χ : MulChar (AdjoinRoot m) ℂ, χ z * ∑ F : MonicDegK K N, χ (AdjoinRoot.mk m F.1)*w F := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro F _
    simp only [←mul_assoc,←sum_mul]
    have h := Part48f2.class_fourier ha F.1
    change (∑ χ : MulChar (AdjoinRoot m) ℂ, χ z*χ (AdjoinRoot.mk m F.1))=_ at h
    rw [h,←Part46l5.residue_unit_count_eq_card_units hm]
    split_ifs <;> simp [M]
  apply (mul_le_mul_iff_right₀ mp).mp
  have H := congrArg norm id
  rw [norm_mul,Complex.norm_natCast] at H
  rw [H,←mul_assoc,mul_inv_cancel₀ mp.ne',one_mul]
  exact (norm_sum_le ..).trans (sum_le_sum fun χ _ => by rw [norm_mul,coeff χ,one_mul])

noncomputable def aux {m g : K[X]} (hm : m.Monic) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot m) ℂ) : PolynomialCharacter (g*m) := by
  let := residueFintype hm
  let := residueFintype hg
  exact productCharacter (liftCharacter m χ) (liftCharacter g 1)

omit [Fintype K] in
theorem principal_mask {g : K[X]} [Fintype (AdjoinRoot g)] (F : K[X]) :
    (1 : MulChar (AdjoinRoot g) ℂ) (AdjoinRoot.mk g F) = if IsCoprime g F then 1 else 0 := by
  by_cases h : IsCoprime g F
  · rw [ite_eq_left h];exact MulChar.one_apply ((unit_mk_iff g F).mpr h.symm)
  · rw [ite_eq_right h];exact MulChar.map_nonunit _ (fun u => h ((unit_mk_iff g F).mp u).symm)

theorem aux_value {m g : K[X]} (hm : m.Monic) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot m) ℂ) (F : K[X]) :
    (aux hm hg χ).value F = χ (AdjoinRoot.mk m F) * (if IsCoprime g F then 1 else 0) := by
  let := residueFintype hg
  change _* (1 : MulChar (AdjoinRoot g) ℂ) (AdjoinRoot.mk g F)=_
  rw [principal_mask]
  rfl

noncomputable def masked (g : K[X]) (f : K[X]→ℤ) (F : K[X]) : ℂ :=
  if IsCoprime g F then (f F:ℂ) else 0

noncomputable def classLayer (m a : K[X]) (N : ℕ) (w : K[X]→ℂ) : ℂ :=
  ∑ F : MonicDegK K N, if m∣F.1-a then w F.1 else 0

noncomputable def principalLayer (P m a g : K[X]) (N : ℕ) (f : K[X]→ℤ) : ℂ :=
  classLayer m a N (fun F => if P∣F then 0 else masked g f F)

private theorem prime_principal {r : ℕ} (P : PrimeModuli K r) (F : K[X]) :
    (1 : MulChar (AdjoinRoot P.1) ℂ) (AdjoinRoot.mk P.1 F) = if P.1∣F then 0 else 1 := by
  rw [principal_mask,(mem_monicIrredFinsetK_iff.mp P.2).2.1.coprime_iff_not_dvd]
  split_ifs <;> simp_all

private theorem combined {m g : K[X]} (hm : m.Monic) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot m) ℂ) {P : K[X]} [Fintype (AdjoinRoot P)]
    (η : MulChar (AdjoinRoot P) ℂ) (f : K[X]→ℤ) (N : ℕ) :
    (∑ F : MonicDegK K N, χ (AdjoinRoot.mk m F.1) * (η (AdjoinRoot.mk P F.1) * masked g f F.1)) =
      weightedCoeff (productCharacter (liftCharacter P η) (aux hm hg χ)) f N := by
  rw [Part47i.weightedCoeff_eq_monic_layer]
  apply sum_congr rfl
  intro F _
  change _ = (η (AdjoinRoot.mk P F.1) * (aux hm hg χ).value F.1) * _
  rw [aux_value,masked]
  split_ifs <;> ring

omit [Fintype K] in
private theorem split_principal {P : K[X]} [Fintype (AdjoinRoot P)]
    [Fintype (MulChar (AdjoinRoot P) ℂ)] (f : MulChar (AdjoinRoot P) ℂ→ℝ) :
    ∑ η,f η = f 1 + ∑ η : {c : MulChar (AdjoinRoot P) ℂ // c≠1}, f η.1 := by
  classical
  rw [←Finset.sum_subtype (univ.erase 1) (p:=fun c : MulChar (AdjoinRoot P) ℂ=>c≠1)
    (fun _=>by simp) f]
  exact (add_sum_erase _ _ (mem_univ 1)).symm

private theorem factor_class {p m a : K[X]} (cop : IsCoprime p m) (N : ℕ) (w : K[X]→ℂ) :
    classLayer (p*m) a N w = classLayer p a N (fun x => if m∣x-a then w x else 0) := by
  unfold classLayer
  apply sum_congr rfl
  intro F _
  have e : p*m∣F.1-a ↔ p∣F.1-a ∧ m∣F.1-a :=
    ⟨fun h=>⟨(dvd_mul_right ..).trans h,(dvd_mul_left ..).trans h⟩,fun ⟨h,k⟩=>cop.mul_dvd h k⟩
  simp only [e,ite_and]

private noncomputable def primeTerm {D : ℕ} (P : PrimeModuli K D) (η : MulChar (AdjoinRoot P.1) ℂ)
    (m a g : K[X]) (N : ℕ) (f : K[X]→ℤ) : ℂ :=
  ∑ F : MonicDegK K N, η (AdjoinRoot.mk P.1 F.1) * (if m∣F.1-a then masked g f F.1 else 0)

private theorem at_principal {D : ℕ} (P : PrimeModuli K D) (m a g : K[X]) (N : ℕ) (f : K[X]→ℤ) :
    primeTerm P 1 m a g N f=principalLayer P.1 m a g N f := by
  unfold primeTerm principalLayer classLayer
  apply sum_congr rfl
  intro F _
  rw [prime_principal]
  by_cases hp : P.1∣F.1 <;> by_cases hm : m∣F.1-a <;> simp only [hp,hm,ite_true,ite_false,zero_mul,one_mul]

private theorem term_bound {D : ℕ} (P : PrimeModuli K D) (η : MulChar (AdjoinRoot P.1) ℂ)
    {m a g : K[X]} (hm : m.Monic) (hg : g.Monic) (ha : IsCoprime a m) (N : ℕ) (f : K[X]→ℤ)
    [Fintype (AdjoinRoot m)] [Fintype (MulChar (AdjoinRoot m) ℂ)] :
    ‖primeTerm P η m a g N f‖ ≤ (residueUnitCount m:ℝ)⁻¹ * ∑ χ : MulChar (AdjoinRoot m) ℂ,
        ‖weightedCoeff (productCharacter (liftCharacter P.1 η) (aux hm hg χ)) f N‖ := by
  let W (F : MonicDegK K N) := η (AdjoinRoot.mk P.1 F.1)*masked g f F.1
  have he : primeTerm P η m a g N f = ∑ F : MonicDegK K N, if m∣F.1-a then W F else 0 := by
    unfold primeTerm
    apply sum_congr rfl
    intro F _
    rw [mul_ite,mul_zero]
  rw [he]
  apply (one_modulus hm ha W).trans_eq
  congr 1
  apply sum_congr rfl
  intro χ _
  exact congrArg norm (combined hm hg χ η f N)

private theorem single_prime {r N : ℕ} (P : PrimeModuli K r) {m g a : K[X]}
    (hm : m.Monic) (hg : g.Monic) (ha : IsCoprime a m) (hp : IsCoprime a P.1)
    (cop : IsCoprime P.1 m) [Fintype (AdjoinRoot m)] [Fintype (MulChar (AdjoinRoot m) ℂ)]
    (f : K[X]→ℤ) :
    ‖classLayer (P.1*m) a N (masked g f)‖ ≤
      (residueUnitCount P.1:ℝ)⁻¹ * ‖principalLayer P.1 m a g N f‖ +
      (residueUnitCount m:ℝ)⁻¹ * ∑ χ : MulChar (AdjoinRoot m) ℂ,
        ∑ η : PrimeCharacters P, (residueUnitCount P.1:ℝ)⁻¹ *
          ‖weightedCoeff (productCharacter (liftCharacter P.1 η.1) (aux hm hg χ)) f N‖ := by
  rw [factor_class cop]
  apply (one_modulus (mem_monicIrredFinsetK_iff.mp P.2).1 hp
    (fun F : MonicDegK K N=>if m∣F.1-a then masked g f F.1 else 0)).trans
  change _ * (∑ η, ‖primeTerm P η m a g N f‖) ≤ _
  rw [split_principal,at_principal,mul_add]
  apply add_le_add_right
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun (η : PrimeCharacters P) _ => term_bound P η.1 hm hg ha N f)
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
  rw [←Finset.mul_sum,mul_left_comm,sum_comm]
  simp only [Finset.mul_sum]

/-- The prime-principal term retains the original small progression. Only
the nonprincipal prime rows are Fourier-expanded at the fixed small modulus.
The auxiliary character is independent of the prime. -/
theorem product_fourier {D N : ℕ} {m g a : K[X]} (hm : m.Monic) (hg : g.Monic)
    (ha : IsCoprime a m) (hp : ∀ P : PrimeModuli K D, IsCoprime a P.1)
    (cop : ∀ P : PrimeModuli K D, IsCoprime P.1 m) (f : K[X]→ℤ) :
    let _ := residueFintype hm
    let _ := Fintype.ofFinite (MulChar (AdjoinRoot m) ℂ)
    ∑ P : PrimeModuli K D, ‖classLayer (P.1*m) a N (masked g f)‖ ≤
      (∑ P : PrimeModuli K D, (residueUnitCount P.1:ℝ)⁻¹*‖principalLayer P.1 m a g N f‖) +
      (residueUnitCount m:ℝ)⁻¹ * ∑ χ : MulChar (AdjoinRoot m) ℂ,
        ∑ i : PrimeRows K D, (residueUnitCount i.1.1:ℝ)⁻¹ *
          ‖weightedCoeff (productCharacter (primeRow i).2 (aux hm hg χ)) f N‖ := by
  classical
  let := residueFintype hm
  let := Fintype.ofFinite (MulChar (AdjoinRoot m) ℂ)
  apply (sum_le_sum (fun P _=>single_prime (N:=N) P hm hg ha (hp P) (cop P) f)).trans_eq
  rw [sum_add_distrib,←mul_sum]
  congr 2
  rw [sum_comm]
  simp only [Fintype.sum_sigma,primeRow]

noncomputable def principalAt {D : ℕ} (P : PrimeModuli K D) : PolynomialCharacter P.1 :=
  liftCharacter P.1 1

theorem principalAt_principal {D : ℕ} (P : PrimeModuli K D) : (principalAt P).IsPrincipal := by
  intro F h
  exact MulChar.one_apply ((unit_mk_iff _ _).mpr h)

private theorem masked_progression (N : ℕ) (m a g : K[X]) (f : K[X]→ℤ) :
    classLayer m a N (masked g f) = (Part47a.progressionSum N m a (fun F=>if IsCoprime g F then f F else 0) : ℂ) := by
  unfold classLayer masked Part47a.progressionSum
  rw [Int.cast_sum,←sum_filter]
  apply Finset.sum_subtype _ (p:=fun F : MonicDegK K N=>m∣F.1-a) (fun _ => by simp) _ |>.trans
  apply sum_congr rfl
  intro F _
  split_ifs <;> simp_all

/-- It suffices to control the two actual character blocks for each fixed
auxiliary character. Fourier normalization exactly cancels their count. -/
theorem of_character_bounds {D N : ℕ} {m g a : K[X]} (hm : m.Monic) (hg : g.Monic)
    (ha : IsCoprime a m) (hp : ∀ P : PrimeModuli K D, IsCoprime a P.1)
    (cop : ∀ P : PrimeModuli K D, IsCoprime P.1 m) (f : K[X]→ℤ) {U V : ℝ}
    (principal : ∀ ψ : PolynomialCharacter (g*m),
      ∑ P : PrimeModuli K D, ‖weightedCoeff (productCharacter (principalAt P) ψ) f N‖ /
        (residueUnitCount P.1:ℝ) ≤ U)
    (other : ∀ ψ : PolynomialCharacter (g*m),
      ∑ i : PrimeRows K D, (residueUnitCount i.1.1:ℝ)⁻¹ *
        ‖weightedCoeff (productCharacter (primeRow i).2 ψ) f N‖ ≤ V) :
    ∑ P ∈ monicIrredFinsetK K D,
      |(Part47a.progressionSum N (P*m) a (fun F=>if IsCoprime g F then f F else 0):ℝ)| ≤ U+V := by
  classical
  let := residueFintype hm
  let := Fintype.ofFinite (MulChar (AdjoinRoot m) ℂ)
  let M : ℝ := residueUnitCount m
  have pos : 0<M := by
    dsimp [M];rw [Part46l5.residue_unit_count_eq_card_units hm]
    exact_mod_cast (Nat.card_pos : 0<Nat.card (AdjoinRoot m)ˣ)
  have count : (Fintype.card (MulChar (AdjoinRoot m) ℂ):ℝ)=M := by
    have h := Part48f2.orthogonal (1 : AdjoinRoot m)
    dsimp only [M]
    rw [Part46l5.residue_unit_count_eq_card_units hm]
    exact_mod_cast (show (Fintype.card (MulChar (AdjoinRoot m) ℂ):ℂ) =
      (Nat.card (AdjoinRoot m)ˣ:ℂ) by simpa using h)
  have avg (T : ℝ) (v : MulChar (AdjoinRoot m) ℂ→ℝ) (bound : ∀ χ,v χ≤T) : M⁻¹*∑ χ, v χ ≤ T := by
    apply (mul_le_mul_of_nonneg_left (sum_le_sum fun χ _=>bound χ) (inv_nonneg.mpr pos.le)).trans_eq
    rw [sum_const,card_univ,nsmul_eq_mul,count,←mul_assoc,inv_mul_cancel₀ pos.ne',one_mul]
  have phSum : (∑ P : PrimeModuli K D, (residueUnitCount P.1:ℝ)⁻¹*‖principalLayer P.1 m a g N f‖) ≤ U := by
    have term (P : PrimeModuli K D) := term_bound P 1 hm hg ha N f
    simp only [at_principal] at term
    apply (sum_le_sum (fun (P : PrimeModuli K D) _=>mul_le_mul_of_nonneg_left (term P)
      (inv_nonneg.mpr (Nat.cast_nonneg _)))).trans
    simp only [mul_left_comm (residueUnitCount _:ℝ)⁻¹ (residueUnitCount m:ℝ)⁻¹]
    rw [←mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    simp_rw [←Finset.mul_sum]
    change M⁻¹*(∑ χ : MulChar (AdjoinRoot m) ℂ, ∑ P : PrimeModuli K D,
      (residueUnitCount P.1:ℝ)⁻¹ * ‖weightedCoeff (productCharacter (principalAt P) (aux hm hg χ)) f N‖) ≤ U
    apply avg
    intro χ
    simpa only [div_eq_inv_mul] using principal (aux hm hg χ)
  have off := avg V _ (fun χ=>other (aux hm hg χ))
  have H := (product_fourier (D:=D) (N:=N) hm hg ha hp cop f).trans (add_le_add phSum off)
  simp only [masked_progression] at H
  rw [←Finset.sum_attach]
  simpa only [Finset.univ_eq_attach,Complex.norm_intCast,Real.norm_eq_abs] using H

end SuperPolyChar2.Part48g
