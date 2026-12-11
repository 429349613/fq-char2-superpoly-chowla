import SuperPolyChar2.Part48g3CombinedPrimeBound

/-!
# Uniform Fourier transfer with a residue depending on the large prime

The Fourier phase is removed in norm separately at each prime. This
allows varying the residue without changing either character block or
the final fixed-modulus cap.
-/
namespace SuperPolyChar2.Part52MovingResidue

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part47a Part47c Part47e Part47j Part47k Part46l4 Part48a Part48b Part48g Part48h
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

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
theorem product_fourier {D N : ℕ} {m g : K[X]} (hm : m.Monic) (hg : g.Monic)
    (a : PrimeModuli K D → K[X]) (ha : ∀ P, IsCoprime (a P) m)
    (hp : ∀ P : PrimeModuli K D, IsCoprime (a P) P.1)
    (cop : ∀ P : PrimeModuli K D, IsCoprime P.1 m) (f : K[X]→ℤ) :
    let _ := residueFintype hm
    let _ := Fintype.ofFinite (MulChar (AdjoinRoot m) ℂ)
    ∑ P : PrimeModuli K D, ‖classLayer (P.1*m) (a P) N (masked g f)‖ ≤
      (∑ P : PrimeModuli K D, (residueUnitCount P.1:ℝ)⁻¹*‖principalLayer P.1 m (a P) g N f‖) +
      (residueUnitCount m:ℝ)⁻¹ * ∑ χ : MulChar (AdjoinRoot m) ℂ,
        ∑ i : PrimeRows K D, (residueUnitCount i.1.1:ℝ)⁻¹ *
          ‖weightedCoeff (productCharacter (primeRow i).2 (aux hm hg χ)) f N‖ := by
  classical
  let := residueFintype hm
  let := Fintype.ofFinite (MulChar (AdjoinRoot m) ℂ)
  apply (sum_le_sum (fun P _=>single_prime (N:=N) P hm hg (ha P) (hp P) (cop P) f)).trans_eq
  rw [sum_add_distrib,←mul_sum]
  congr 2
  rw [sum_comm]
  simp only [Fintype.sum_sigma,primeRow]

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
theorem of_character_bounds {D N : ℕ} {m g : K[X]} (hm : m.Monic) (hg : g.Monic)
    (a : K[X] → K[X]) (ha : ∀ P ∈ monicIrredFinsetK K D, IsCoprime (a P) m)
    (hp : ∀ P : PrimeModuli K D, IsCoprime (a P.1) P.1)
    (cop : ∀ P : PrimeModuli K D, IsCoprime P.1 m) (f : K[X]→ℤ) {U V : ℝ}
    (principal : ∀ ψ : PolynomialCharacter (g*m),
      ∑ P : PrimeModuli K D, ‖weightedCoeff (productCharacter (principalAt P) ψ) f N‖ /
        (residueUnitCount P.1:ℝ) ≤ U)
    (other : ∀ ψ : PolynomialCharacter (g*m),
      ∑ i : PrimeRows K D, (residueUnitCount i.1.1:ℝ)⁻¹ *
        ‖weightedCoeff (productCharacter (primeRow i).2 ψ) f N‖ ≤ V) :
    ∑ P ∈ monicIrredFinsetK K D,
      |(Part47a.progressionSum N (P*m) (a P) (fun F=>if IsCoprime g F then f F else 0):ℝ)| ≤ U+V := by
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
  have phSum : (∑ P : PrimeModuli K D, (residueUnitCount P.1:ℝ)⁻¹*‖principalLayer P.1 m (a P.1) g N f‖) ≤ U := by
    have term (P : PrimeModuli K D) := term_bound P 1 hm hg (ha P.1 P.2) N f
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
  have H := (product_fourier (D:=D) (N:=N) hm hg (fun P => a P.1) (fun P => ha P.1 P.2) hp cop f).trans (add_le_add phSum off)
  simp only [masked_progression] at H
  rw [←Finset.sum_attach]
  simpa only [Finset.univ_eq_attach,Complex.norm_intCast,Real.norm_eq_abs] using H

open Filter
open scoped Topology

private theorem principal_cap {q : ℝ} (hq : 1≤q) {e l D N : ℕ} (hle : e≤l) :
    (2/(D:ℝ))*(q^e*(q^N*q^(-(13/1000:ℝ)*N))+q^(N-D)) ≤
      (2/(D:ℝ))*(q^l*q^((1-(13/1000:ℝ))*(N:ℝ))+q^(N-D)) := by
  have qp : 0<q := zero_lt_one.trans_le hq
  have norm : q^N*q^(-(13/1000:ℝ)*N)=q^((1-(13/1000:ℝ))*(N:ℝ)) := by
    rw [←Real.rpow_natCast q N,←Real.rpow_add qp]
    congr 1
    ring
  rw [norm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq hle) (Real.rpow_nonneg qp.le _)) le_rfl

variable [CharP K 2]

private theorem retag_sum {I : Type*} {i j : Fintype I} {v w : I→ℝ} {C D : ℝ}
    (bound : ∑ x ∈ @univ I i, v x ≤ C) (cap : C=D) (eq : ∀ x,w x=v x) :
    ∑ x ∈ @univ I j, w x ≤ D := by
  cases Subsingleton.elim j i
  rw [←cap]
  exact (sum_le_sum (fun x _=>(eq x).le)).trans bound

private theorem normalized_vaughan {M : K[X]} (hM : M.Monic) (ψ : PolynomialCharacter M)
    {D N : ℕ} (hN : 0<N) (hD : M.natDegree<D) (fit : 2*(D+M.natDegree)≤N)
    (f : K[X]→ℤ) (hf : f=muK ∨ f=lambdaK) :
    (∑ i : PrimeRows K D, (residueUnitCount i.1.1:ℝ)⁻¹ *
      ‖weightedCoeff (productCharacter (primeRow i).2 ψ) f N‖) ≤
      3*((N:ℝ)+1)^3*(qK K:ℝ)^(branchExponent N D) := by
  have H := large_prime_vaughan_bound (N:=N) (D:=D) (m:=M) ψ hM hN hD fit f hf
  apply retag_sum H rfl
  intro i
  exact (div_eq_inv_mul _ _).symm

/-- At each sufficiently large reduced degree the principal and
nonprincipal contributions give the signed progression its fixed-modulus
budget, uniformly in the mark degree, shift, and coprimality mask. -/
theorem combined_prime_bound :
    ∀ᶠ N : ℕ in atTop, ∀ {D l : ℕ} {g m : K[X]} (a : K[X] → K[X]),
      m.Monic → g.Monic → (g*m).natDegree≤l → l<D → 2*(D+(g*m).natDegree)≤N →
      (∀ P∈monicIrredFinsetK K D, IsCoprime (a P) m) →
      (∀ P∈monicIrredFinsetK K D, IsCoprime P (g*m) ∧ IsCoprime (a P) P) →
      ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
        (∑ P ∈ monicIrredFinsetK K D, |(progressionSum N (P*m) (a P)
          (fun F=>if IsCoprime g F then f F else 0):ℝ)|) ≤ fixedModulusCap (qK K) N D l := by
  filter_upwards [Part48d2.principal_mark_character_block (K:=K)] with N H
  intro D l g m a hm hg dd ld fit ha cp f hf
  have dpos : 0<D := by omega
  have bound := H (D:=D) dpos (by omega) (hg.mul hm)
  unfold fixedModulusCap
  apply of_character_bounds hm hg a ha (fun P=>(cp P.1 P.2).2)
    (fun P=>(cp P.1 P.2).1.of_mul_right_right) f
  · intro ψ
    exact (bound ψ (fun P=>principalAt P) (fun P=>principalAt_principal P) f hf).trans
      (principal_cap (by exact_mod_cast (Fintype.card_pos : 1≤Fintype.card K)) dd)
  · intro ψ
    have B := normalized_vaughan (M:=g*m) (D:=D) (N:=N) (hg.mul hm) ψ (by omega : 0<N) (lt_of_le_of_lt dd ld) fit f hf
    exact retag_sum B rfl (fun _=>rfl)

end SuperPolyChar2.Part52MovingResidue

#print axioms SuperPolyChar2.Part52MovingResidue.product_fourier
#print axioms SuperPolyChar2.Part52MovingResidue.of_character_bounds
#print axioms SuperPolyChar2.Part52MovingResidue.combined_prime_bound
