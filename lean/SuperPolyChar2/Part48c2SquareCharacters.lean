import SuperPolyChar2.Part48b2MultiplicativeLargeSieve
import SuperPolyChar2.Part47n2PrincipalEuler
import SuperPolyChar2.Part48aVaughan

/-! # Squaring characters on squarefree conductors

Squaring is a permutation of every local character group. Globally, the
square root modulo a squarefree polynomial stays in the kernel of reduction
modulo each divisor. Thus squaring also preserves the primitive-row condition
in the multiplicative large sieve.
-/

namespace SuperPolyChar2.Part48c2

open Polynomial Finset Char2Chowla.Part27a1
open Part46l4 Part47c Part47e Part48b
open scoped Classical

variable {E : Type*} [Field E] [Fintype E] [CharP E 2]

theorem local_square_injective : Function.Injective (fun χ : MulChar E ℂ => χ^2) := by
  intro χ ψ h
  apply MulChar.ext
  intro u
  have he := congrArg (fun a : MulChar E ℂ => a (sqrtK (u:E))) h
  simpa only [MulChar.pow_apply' _ (by decide : 2≠0), ←map_pow, sq_sqrtK,sqrtK_sq] using he

noncomputable def localSquare : Equiv.Perm (MulChar E ℂ) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp local_square_injective)

/-- Squaring the local components preserves exactly which primes occur in
the conductor. -/
noncomputable def nonprincipalSquare : Equiv.Perm {χ : MulChar E ℂ // χ≠1} where
  toFun χ := ⟨localSquare χ.1, fun h => χ.2 (local_square_injective (by simpa [localSquare] using h))⟩
  invFun χ := ⟨localSquare.symm χ.1, fun e => χ.2 (by
    obtain H := congrArg localSquare e
    simpa [localSquare] using H)⟩
  left_inv χ := Subtype.ext (localSquare.symm_apply_apply _)
  right_inv χ := Subtype.ext (localSquare.apply_symm_apply _)

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK


omit [Fintype K] in
private theorem sub_sq_eq (a b : K[X]) : (a-b)^2 = a^2-b^2 := by
  rw [sub_eq_add_neg,CharTwo.add_sq,neg_sq,CharTwo.sub_eq_add]

/-- Every residue modulo a squarefree polynomial has a square root. -/
theorem residue_square_root {m : K[X]} (hm : m.Monic) (hs : Squarefree m) (a : K[X]) :
    ∃ b : K[X], m ∣ b^2-a := by
  let _ : Fintype (AdjoinRoot m) := residueFintype hm
  have hinj : Function.Injective (fun z : AdjoinRoot m => z^2) := by
    intro x y
    obtain ⟨u,rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨v,rfl⟩ := AdjoinRoot.mk_surjective y
    intro h
    apply AdjoinRoot.mk_eq_mk.mpr
    apply (hs.dvd_pow_iff_dvd (by decide : 2≠0)).mp
    rw [sub_sq_eq]
    exact AdjoinRoot.mk_eq_mk.mp (by simpa only [map_pow] using h :
      AdjoinRoot.mk m (u^2) = AdjoinRoot.mk m (v^2))
  obtain ⟨x,hx⟩ := (Finite.injective_iff_surjective.mp hinj) (AdjoinRoot.mk m a)
  obtain ⟨u,rfl⟩ := AdjoinRoot.mk_surjective x
  exact ⟨u,AdjoinRoot.mk_eq_mk.mp (by simpa only [map_pow] using hx)⟩

theorem sqChar_injective {m : K[X]} (hm : m.Monic) (hs : Squarefree m) :
    Function.Injective (Part46l.sqChar (m:=m)) := by
  intro χ ψ he
  cases χ with
  | mk χ hχ nχ =>
    cases ψ with
    | mk ψ hψ nψ =>
      congr 1
      ext a
      obtain ⟨b,hb⟩ := residue_square_root hm hs a
      have H := congrArg (fun c : PolynomialCharacter m => c.value b) he
      change (χ b)^2 = (ψ b)^2 at H
      rw [←map_pow,←map_pow,hχ _ _ hb,hψ _ _ hb] at H
      exact H

/-- The same primitive conductor works for the squared character. -/
theorem primitive_square {m : K[X]} (hm : m.Monic) (hs : Squarefree m)
    {χ : PolynomialCharacter m} (hχ : Primitive χ) : Primitive (Part46l.sqChar χ) := by
  intro d hd ht
  obtain ⟨a,ha,had,han⟩ := hχ d hd ht
  obtain ⟨b,hb⟩ := residue_square_root hm hs a
  have hba := AdjoinRoot.mk_eq_mk.mpr hb
  rw [map_pow] at hba
  have hunit : IsUnit (AdjoinRoot.mk m b) :=
    (isUnit_pow_iff (by decide : 2≠0)).mp (hba ▸ (unit_mk_iff m a).mpr ha)
  have hdiff : d ∣ (b-1)^2 := by
    rw [sub_sq_eq,one_pow]
    simpa using dvd_add (hd.trans hb) had
  refine ⟨b,(unit_mk_iff m _).mp hunit,
    ((hs.squarefree_of_dvd hd).dvd_pow_iff_dvd (by decide : 2≠0)).mp hdiff,?_⟩
  change (χ.value b)^2≠1
  rw [←map_pow,χ.periodic _ _ hb]
  exact han

/-- The multiplicative large sieve with the squared primitive characters
at exactly the same moduli and with the same weights. -/
theorem squared_large_sieve {I : Type*} [Fintype I] (R : I → CharacterRow K)
    (hinj : Function.Injective R) {r j : ℕ} (degree : ∀ i, (R i).1.natDegree=r)
    (monic : ∀ i, (R i).1.Monic) (sqf : ∀ i, Squarefree (R i).1) (prim : ∀ i, Primitive (R i).2)
    (w : MonicDegK K j → ℂ) :
    ∑ i, (qK K:ℝ)^r/residueUnitCount (R i).1 *
      ‖∑ F : MonicDegK K j, w F*((R i).2.value F.1)^2‖^2 ≤
      (qK K:ℝ)^(max (2*r) j) * ∑ F, ‖w F‖^2 := by
  classical
  let S : I → CharacterRow K := fun i => ⟨(R i).1,Part46l.sqChar (R i).2⟩
  have hi : Function.Injective S := by
    intro a b eq
    apply hinj
    have same := congrArg (fun i : CharacterRow K => i.1) eq
    change (R a).1=(R b).1 at same
    rcases ha : R a with ⟨ma,χ⟩
    rcases hb : R b with ⟨mb,ψ⟩
    have hmon := monic a
    have hsq := sqf a
    rw [ha] at hmon hsq
    dsimp only [S] at eq
    rw [ha,hb] at eq same
    simp only at same
    subst mb
    have hc := sqChar_injective hmon hsq (eq_of_heq (Sigma.mk.inj_iff.mp eq).2)
    change χ=ψ at hc
    rw [hc]
  exact multiplicative_large_sieve S hi degree monic (fun i => primitive_square (monic i) (sqf i) (prim i)) w


/-- The two large-sieve exponents after taking a Cauchy--Schwarz square are
at most twice thirteen sixteenths of the total degree, plus the conductor
normalization. -/
theorem square_block_degrees {r A B n : ℕ} (h : A+2*B=n) (ha : 4*A≤n) (hr : 2*r≤n) :
    8*(max (2*r) A + A + (max (2*r) B + B)) ≤ 16*r+13*n := by
  rcases le_total (2*r) A with H|H <;> rcases le_total (2*r) B with G|G <;>
    simp only [max_def] <;> split_ifs <;> omega

/-- Fixed-degree square block, with independent bounded weights (including
any auxiliary character) on the two monic layers. -/
theorem square_vaughan_block {I : Type*} [Fintype I] (R : I → CharacterRow K)
    (inj : Function.Injective R) {r n A B : ℕ} (degree : ∀i,(R i).1.natDegree=r)
    (monic : ∀i,(R i).1.Monic) (sqf : ∀i,Squarefree (R i).1) (prim : ∀i,Primitive (R i).2)
    (hAB : A+2*B=n) (ha : 4*A≤n) (hr : 2*r≤n)
    (a : MonicDegK K A → ℂ) (b : MonicDegK K B → ℂ) (hwa : ∀F,‖a F‖≤1) (hwb : ∀F,‖b F‖≤1) :
    (∑ i, ‖∑ F, a F*(R i).2.value F.1‖ * ‖∑ F,b F*((R i).2.value F.1)^2‖ /
      residueUnitCount (R i).1) ≤ (qK K:ℝ)^((13:ℝ)*n/16) := by
  classical
  let q := (qK K:ℝ)
  let u (i:I) := ‖∑ F, a F*(R i).2.value F.1‖
  let v (i:I) := ‖∑ F,b F*((R i).2.value F.1)^2‖
  let φ i := (residueUnitCount (R i).1:ℝ)
  let c i := Real.sqrt (q^r/φ i)
  have hq : 1≤q := by dsimp only [q];linarith [qK_cast_ge_two (K:=K)]
  have qpos : 0<q := by linarith
  have c2 i : (c i)^2=q^r/φ i := Real.sq_sqrt (div_nonneg (pow_nonneg qpos.le _) (Nat.cast_nonneg _))
  have energy {A : ℕ} (a : MonicDegK K A → ℂ) (h : ∀ F, ‖a F‖≤1) : ∑ F, ‖a F‖^2 ≤ q^A := by
    calc
      _ ≤ ∑ _F : MonicDegK K A, (1:ℝ) := by
        apply Finset.sum_le_sum;intro F _
        exact pow_le_one₀ (norm_nonneg _) (h F)
      _ = _ := by simp [q,card_monicDegK]
  have one := (multiplicative_large_sieve R inj degree monic prim a).trans
    (mul_le_mul_of_nonneg_left (energy a hwa) (pow_nonneg qpos.le _))
  have two := (squared_large_sieve R inj degree monic sqf prim b).trans
    (mul_le_mul_of_nonneg_left (energy b hwb) (pow_nonneg qpos.le _))
  have one' : (∑ i,(c i*u i)^2) ≤ q^(max (2*r) A+A) := by
    simpa only [mul_pow,c2,u,φ,q,pow_add] using one
  have two' : (∑ i,(c i*v i)^2) ≤ q^(max (2*r) B+B) := by
    simpa only [mul_pow,c2,v,φ,q,pow_add] using two
  have cs := (Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun i => c i*u i)
    (fun i => c i*v i)).trans (mul_le_mul one' two' (Finset.sum_nonneg fun _ _ => sq_nonneg _) (pow_nonneg qpos.le _))
  let S := ∑ i,u i*v i/φ i
  have left : (∑ i,(c i*u i)*(c i*v i)) = q^r*S := by
    dsimp only [S];rw [Finset.mul_sum]
    apply sum_congr rfl;intro i _
    rw [show (c i*u i)*(c i*v i)=(c i)^2*(u i*v i) by ring,c2]
    ring
  rw [left,←pow_add] at cs
  have arithmetic := square_block_degrees (r:=r) hAB ha hr
  have expbound : ((max (2*r) A + A + (max (2*r) B + B):ℕ):ℝ) ≤ (r:ℝ)*2+13*n/8 := by
    have H : 8*((max (2*r) A + A + (max (2*r) B + B):ℕ):ℝ) ≤
        16*(r:ℝ)+13*n := by exact_mod_cast arithmetic
    linarith
  have up : q^(max (2*r) A + A + (max (2*r) B + B)) ≤ (q^r * q^((13:ℝ)*n/16))^2 := by
    rw [←Real.rpow_natCast q (max (2*r) A + A + (max (2*r) B + B)),
      ←Real.rpow_natCast q r,←Real.rpow_add qpos,←Real.rpow_natCast _ 2,←Real.rpow_mul qpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hq
    push_cast;push_cast at expbound;linarith
  have H := le_of_sq_le_sq (cs.trans up) (mul_nonneg (pow_nonneg qpos.le _) (Real.rpow_pos_of_pos qpos _).le)
  exact (mul_le_mul_iff_right₀ (pow_pos qpos r)).mp H


open Part47j Part48a Part46f

/-- The actual truncated Möbius times square-series contribution. A fixed
auxiliary character is absorbed into each coefficient sequence before the
two large-sieve applications. Its modulus may share prime factors with the
row moduli. -/
theorem vaughan_square_term {I : Type*} [Fintype I] (R : I → CharacterRow K)
    (inj : Function.Injective R) {r n u : ℕ} (degree : ∀i,(R i).1.natDegree=r)
    (monic : ∀i,(R i).1.Monic) (sqf : ∀i,Squarefree (R i).1) (prim : ∀i,Primitive (R i).2)
    (hu : 4*u≤n) (hr : 2*r≤n) {l : K[X]} (ψ : PolynomialCharacter l)
    {m : I → K[X]} (χ : ∀ i, PolynomialCharacter (m i))
    (fac : ∀ i F, (χ i).value F=(R i).2.value F*ψ.value F) :
    (∑ i, ‖PowerSeries.coeff n (cut u (weightedSeries (χ i) muK)*squareSeries (χ i))‖ /
      residueUnitCount (R i).1) ≤ ((n:ℝ)+1)*(qK K:ℝ)^((13:ℝ)*n/16) := by
  classical
  let J := (range (n+1)).filter (fun j => j≤u ∧ 2∣n-j)
  let a (j : ℕ) (F : MonicDegK K j) := ψ.value F.1*(muK F.1:ℂ)
  let b (j : ℕ) (F : MonicDegK K j) := (ψ.value F.1)^2
  have hv (F : K[X]) : ‖ψ.value F‖≤1 := by rw [ψ.norm_eq];split <;> norm_num
  have ha j (F : MonicDegK K j) : ‖a j F‖≤1 := by
    dsimp [a];rw [norm_mul,Complex.norm_intCast]
    apply le_trans (mul_le_mul_of_nonneg_right (hv _) (abs_nonneg (muK F.1:ℝ)))
    rw [one_mul]
    exact_mod_cast abs_muK_le_one F.1
  have hb j (F : MonicDegK K j) : ‖b j F‖≤1 := by
    dsimp only [b];rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (hv _)
  let term (i : I) (j : ℕ) := weightedCoeff (χ i) muK j *
    (Part46l.sqChar (χ i)).monicSum ((n-j)/2)
  have hj (j : ℕ) (hj : j∈J) :
      ∑ i, ‖term i j‖/(residueUnitCount (R i).1:ℝ) ≤ (qK K:ℝ)^((13:ℝ)*n/16) := by
    obtain ⟨hjn,hju,hd⟩ := mem_filter.mp hj
    rw [mem_range] at hjn
    let k := (n-j)/2
    have score := square_vaughan_block R inj degree monic sqf prim (A:=j) (B:=k) (n:=n)
      (by dsimp [k];omega) (by omega) hr (a j) (b k) (ha j) (hb k)
    apply le_trans _ score
    apply sum_le_sum
    intro i _
    apply le_of_eq
    apply congrArg (fun y : ℝ => y/residueUnitCount (R i).1)
    dsimp only [term];rw [norm_mul]
    congr 2
    · rw [weightedCoeff,monics,Finset.sum_image (fun x _ y _ e => Subtype.ext e)]
      apply sum_congr rfl
      intro F _
      dsimp only [a];rw [fac];ring
    · change (∑ F : MonicDegK K k, ((χ i).value F.1)^2) = _
      apply sum_congr rfl
      intro F _
      dsimp only [b];rw [fac];ring
  simp_rw [square_coefficient]
  calc
    _ ≤ ∑ i, (∑ j∈J, ‖term i j‖)/(residueUnitCount (R i).1:ℝ) := by
      apply sum_le_sum;intro i _
      exact div_le_div_of_nonneg_right (norm_sum_le ..) (Nat.cast_nonneg _)
    _ = ∑ j∈J, ∑ i, ‖term i j‖/(residueUnitCount (R i).1:ℝ) := by
      simp_rw [Finset.sum_div];rw [sum_comm]
    _ ≤ ∑ _j∈J,(qK K:ℝ)^((13:ℝ)*n/16) := sum_le_sum hj
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have bound : J.card≤n+1 := (card_filter_le ..).trans_eq (card_range _)
      exact_mod_cast bound

end SuperPolyChar2.Part48c2
