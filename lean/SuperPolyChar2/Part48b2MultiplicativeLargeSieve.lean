import SuperPolyChar2.Part48bPrimitiveOrthogonality

/-! # Multiplicative large sieve for a fixed polynomial conductor degree -/
namespace SuperPolyChar2.Part48b
open Polynomial Finset Char2Chowla.Part27a1 Part47c Part47e
open scoped Classical ComplexConjugate
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

private theorem diagonal {m : K[X]} (hm : m.Monic) (χ : PolynomialCharacter m)
    {N : ℕ} (hd : m.natDegree≤N) (b : K[X]) :
    ∑ F : MonicDegK K N, ‖χ.value (F.1+b)‖^2 =
      (qK K:ℝ)^(N-m.natDegree)*residueUnitCount m := by
  let g (x : K[X]) := ‖χ.value x‖^2
  have H := complete_sum hm g (fun x y h => by dsimp [g];rw [χ.periodic x y h]) hd isCoprime_one_right b
  simp only [one_mul,nsmul_eq_mul,Nat.cast_pow,g] at H
  rw [H]
  congr 1
  simp [χ.norm_eq,ite_pow,residueUnitCount]

private theorem phi_pos {m : K[X]} (hm : m.Monic) : 0<residueUnitCount m := by
  rw [Part46l5.residue_unit_count_eq_card_units hm]
  let := Part46l4.residueFintype hm
  exact Nat.card_pos

abbrev CharacterRow (K : Type*) [Field K] := (m : K[X]) × PolynomialCharacter m

private theorem rows_orthogonal (a c : CharacterRow K) (hm : a.1.Monic) (hn : c.1.Monic)
    (hd : a.1.natDegree=c.1.natDegree) (hne : a≠c) (prim : Primitive a.2)
    {N : ℕ} (hN : 2*a.1.natDegree≤N) (b : K[X]) :
    ∑ F : MonicDegK K N, a.2.value (F.1+b)*conj (c.2.value (F.1+b)) = 0 := by
  rcases a with ⟨m,χ⟩
  rcases c with ⟨n,ψ⟩
  by_cases e : m=n
  · subst n
    exact same_modulus_orthogonal hm χ ψ (fun h=>hne (by cases h;rfl)) hN b
  · exact distinct_moduli_orthogonal hm hn hd e χ prim ψ hN b

private theorem weighted_bessel {I J : Type*} [Fintype I] [Fintype J]
    (v : I → J → ℂ) (D : I→ℝ) (pos : ∀ i,0<D i)
    (diag : ∀ i, ∑ j,‖v i j‖^2=D i)
    (orth : ∀ i l, i≠l → ∑ j,v i j * conj (v l j)=0)
    (w : J→ℂ) :
    ∑ i, ‖∑ j,w j*v i j‖^2 / D i ≤ ∑ j,‖w j‖^2 := by
  let x (i : I) : EuclideanSpace ℂ J := WithLp.toLp 2 (fun j => conj (v i j))
  let s (i : I) : ℝ := (Real.sqrt (D i))⁻¹
  let y (i : I) := (s i : ℂ) • x i
  have xp (i : I) : ‖x i‖=Real.sqrt (D i) := by
    rw [EuclideanSpace.norm_eq,←diag i]
    simp only [x,Complex.norm_conj]
  have hn : Orthonormal ℂ y := by
    constructor
    · intro i
      rw [show y i=(s i:ℂ) • x i from rfl,norm_smul,Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _) : 0≤s i),xp]
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (pos i)).ne'
    · intro i l hil
      rw [show y i=(s i:ℂ) • x i from rfl,show y l=(s l:ℂ) • x l from rfl,
        inner_smul_left,inner_smul_right]
      suffices h : inner ℂ (x i) (x l)=0 by rw [h,mul_zero,mul_zero]
      rw [PiLp.inner_apply]
      simpa [x,RCLike.inner_apply,mul_comm] using orth i l hil
  let u : EuclideanSpace ℂ J := WithLp.toLp 2 w
  have eval (i : I) : ‖inner ℂ (y i) u‖^2 = ‖∑ j,w j * v i j‖^2/D i := by
    rw [show y i=(s i:ℂ) • x i from rfl,inner_smul_left,PiLp.inner_apply]
    simp only [x,u,RCLike.inner_apply,starRingEnd_apply,star_star,
      norm_mul,norm_star,Complex.norm_real]
    have h : (s i)^2=(D i)⁻¹ := by change ((Real.sqrt (D i))⁻¹)^2=_; rw [inv_pow,Real.sq_sqrt (pos i).le]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _) : 0≤s i),mul_pow,h,div_eq_mul_inv,mul_comm]
  have H := hn.sum_inner_products_le (s:=univ) u
  simpa only [eval,EuclideanSpace.norm_sq_eq,u] using H

/-- Complete-layer multiplicative Bessel inequality. The factor in the
denominator is exactly the diagonal Gram entry of the zero-extended character. -/
theorem complete_multiplicative_sieve {I : Type*} [Fintype I] (R : I→CharacterRow K)
    (inj : Function.Injective R) {r N : ℕ} (degree : ∀ i,(R i).1.natDegree=r)
    (monic : ∀ i,(R i).1.Monic) (prim : ∀ i,Primitive (R i).2)
    (hN : 2*r≤N) (b : K[X]) (w : MonicDegK K N→ℂ) :
    ∑ i, ‖∑ F : MonicDegK K N, w F*(R i).2.value (F.1+b)‖^2 /
      ((qK K:ℝ)^(N-r)*residueUnitCount (R i).1) ≤ ∑ F,‖w F‖^2 := by
  apply weighted_bessel
  · intro i
    exact mul_pos (pow_pos (by exact_mod_cast (Fintype.card_pos (α:=K)) : (0:ℝ)<qK K) _) (by exact_mod_cast phi_pos (monic i))
  · intro i;simpa only [degree] using diagonal (monic i) (R i).2 (by rw [degree];omega : (R i).1.natDegree≤N) b
  · intro i l h
    exact rows_orthogonal (R i) (R l) (monic i) (monic l) ((degree i).trans (degree l).symm)
      (fun e=>h (inj e)) (prim i) (by rw [degree];exact hN) b

private theorem sum_extend_weights {A B V : Type*} [Fintype A] [Fintype B]
    [AddCommMonoid V] {e : A→B} (inj : Function.Injective e) (w : A→ℂ)
    (p : B→ℂ→V) (zero : ∀ j,p j 0=0) :
    ∑ j,p j (e.extend w 0 j) = ∑ i,p (e i) (w i) := by
  classical
  calc _ = ∑ j ∈ univ.image e,p j (e.extend w 0 j) := by
             symm; apply sum_subset (subset_univ _)
             intro j _ hj
             have h : ¬∃ i,e i=j := by simpa using hj
             rw [Function.extend_apply' _ _ _ h];exact zero j
       _ = _ := by rw [sum_image inj.injOn];apply sum_congr rfl;intro i _;rw [inj.extend_apply]

/-- Multiplicative large sieve with sharp constant one. The family consists
of distinct actual primitive characters at monic moduli of the indicated
degree. No lower bound is imposed on that degree or the input length. -/
theorem multiplicative_large_sieve {I : Type*} [Fintype I] (R : I→CharacterRow K)
    (inj : Function.Injective R) {r A : ℕ} (degree : ∀ i,(R i).1.natDegree=r)
    (monic : ∀ i,(R i).1.Monic) (prim : ∀ i,Primitive (R i).2) (w : MonicDegK K A→ℂ) :
    ∑ i, (qK K:ℝ)^r / residueUnitCount (R i).1 *
      ‖∑ F : MonicDegK K A, w F*(R i).2.value F.1‖^2 ≤
      (qK K:ℝ)^(max (2*r) A) * ∑ F,‖w F‖^2 := by
  classical
  let N := max (2*r) A
  have hN : 2*r≤N := le_max_left ..
  have hA : A≤N := le_max_right ..
  obtain ⟨b,e,injE,translate⟩ :
      ∃ (b : K[X]) (e : MonicDegK K A→MonicDegK K N),
        Function.Injective e ∧ ∀ F,(e F).1+b=F.1 := by
    by_cases he : A=N
    · let e (F : MonicDegK K A) : MonicDegK K N := ⟨F.1,F.2.1,F.2.2.trans he⟩
      exact ⟨0,e,fun _ _ h=>Subtype.ext (congrArg (fun y : MonicDegK K N => y.1) h),fun F=>add_zero F.1⟩
    · have lt : A<N := lt_of_le_of_ne hA he
      have lt' (F : MonicDegK K A) : F.1.degree<(X^N : K[X]).degree := by
        rw [degree_X_pow,degree_eq_natDegree F.2.1.ne_zero,F.2.2];exact_mod_cast lt
      let e (F : MonicDegK K A) : MonicDegK K N := ⟨X^N+F.1,
        (monic_X_pow N).add_of_left (lt' F),by rw [natDegree_add_eq_left_of_degree_lt (lt' F),natDegree_X_pow]⟩
      exact ⟨-(X^N),e,fun a c h=>Subtype.ext (add_left_cancel (congrArg Subtype.val h)),
        fun F=>by dsimp only [e];abel⟩
  let t : MonicDegK K N→ℂ := e.extend w 0
  have s (i : I) : (∑ F : MonicDegK K N,t F*(R i).2.value (F.1+b)) =
      ∑ F : MonicDegK K A,w F*(R i).2.value F.1 := by
    rw [sum_extend_weights injE w (fun F c=>c*(R i).2.value (F.1+b)) (fun _=>zero_mul _)]
    simp only [translate]
  have d : (∑ F : MonicDegK K N, ‖t F‖^2) = ∑ F : MonicDegK K A,‖w F‖^2 :=
    sum_extend_weights injE w (fun _ c=>‖c‖^2) (fun _=>by simp)
  have H := complete_multiplicative_sieve R inj degree monic prim hN b t
  simp only [s,d] at H
  have qpos : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have split : (qK K:ℝ)^N = (qK K:ℝ)^r*(qK K:ℝ)^(N-r) := by
    rw [←pow_add];congr 1;omega
  apply LE.le.trans_eq _ (show (qK K:ℝ)^N * (∑ F : MonicDegK K A, ‖w F‖^2) = _ from rfl)
  apply LE.le.trans _ (mul_le_mul_of_nonneg_left H (pow_nonneg qpos.le N))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [split]
  have ph : 0 < (residueUnitCount (R i).1 : ℝ) := by exact_mod_cast phi_pos (monic i)
  apply le_of_eq
  field_simp [qpos.ne',ph.ne']

omit [Fintype K] in
theorem primitive_of_prime {P : K[X]} (hp : Irreducible P) (χ : PolynomialCharacter P)
    (nonprincipal : ¬χ.IsPrincipal) : Primitive χ := by
  intro d hd proper
  obtain ⟨t,ht⟩ := hd
  have du : IsUnit d := (hp.isUnit_or_isUnit ht).resolve_right fun tu =>
    proper (by rw [ht,tu.mul_right_dvd])
  unfold PolynomialCharacter.IsPrincipal at nonprincipal
  push Not at nonprincipal
  obtain ⟨a,ha,neq⟩ := nonprincipal
  exact ⟨a,ha,du.dvd,neq⟩

open Char2Chowla.Part27b2A Part46l4

abbrev PrimeModuli (K : Type*) [Field K] [Fintype K] (r : ℕ) :=
  ↥(monicIrredFinsetK K r)

noncomputable instance primeQuotientFintype {r : ℕ} (P : PrimeModuli K r) :
    Fintype (AdjoinRoot P.1) := residueFintype (mem_monicIrredFinsetK_iff.mp P.2).1

noncomputable instance primeCharacterFintype {r : ℕ} (P : PrimeModuli K r) :
    Fintype (MulChar (AdjoinRoot P.1) ℂ) := Fintype.ofFinite _

abbrev PrimeCharacters {r : ℕ} (P : PrimeModuli K r) :=
  {χ : MulChar (AdjoinRoot P.1) ℂ // χ≠1}

abbrev PrimeRows (K : Type*) [Field K] [Fintype K] (r : ℕ) :=
  (P : PrimeModuli K r) × PrimeCharacters P

noncomputable def primeRow {r : ℕ} (i : PrimeRows K r) :
    CharacterRow K := ⟨i.1.1, liftCharacter i.1.1 i.2.1⟩

theorem primeRow_injective {r : ℕ} : Function.Injective (primeRow (K:=K) (r:=r)) := by
  rintro ⟨⟨P,hP⟩,χ⟩ ⟨⟨Q,hQ⟩,ψ⟩ e
  have eq : P=Q := congrArg Sigma.fst e
  subst Q
  congr 1
  apply Subtype.ext
  apply DFunLike.ext
  intro a
  obtain ⟨x,rfl⟩ := AdjoinRoot.mk_surjective a
  let : Fintype (AdjoinRoot P) := residueFintype (mem_monicIrredFinsetK_iff.mp hP).1
  have ch : liftCharacter P χ.1=liftCharacter P ψ.1 := by
    exact eq_of_heq (Sigma.mk.inj e).2
  exact congrArg (fun c : PolynomialCharacter P=>c.value x) ch

theorem primeRow_monic {r : ℕ} (i : PrimeRows K r) : (primeRow i).1.Monic :=
  (mem_monicIrredFinsetK_iff.mp i.1.2).1

theorem primeRow_degree {r : ℕ} (i : PrimeRows K r) : (primeRow i).1.natDegree=r :=
  (mem_monicIrredFinsetK_iff.mp i.1.2).2.2

theorem primeRow_nonprincipal {r : ℕ} (i : PrimeRows K r) : ¬(primeRow i).2.IsPrincipal :=
  lifted_nonprincipal (m:=i.1.1) (χ:=i.2.1) i.2.2

theorem primeRow_primitive {r : ℕ} (i : PrimeRows K r) : Primitive (primeRow i).2 :=
  primitive_of_prime (mem_monicIrredFinsetK_iff.mp i.1.2).2.1 _ (primeRow_nonprincipal i)

theorem primeRows_sum {r : ℕ} {V : Type*} [AddCommMonoid V] (f : PrimeRows K r→V) :
    ∑ i,f i = ∑ P : PrimeModuli K r, ∑ χ : PrimeCharacters P, f ⟨P,χ⟩ :=
  Fintype.sum_sigma f

/-- All nonprincipal characters of all monic irreducible moduli of degree r,
with their exact Euler-phi weight, on an arbitrary monic input layer. -/
theorem prime_multiplicative_large_sieve {r A : ℕ} (w : MonicDegK K A→ℂ) :
    ∑ P : PrimeModuli K r, ∑ χ : PrimeCharacters P,
      (qK K:ℝ)^r / residueUnitCount P.1 *
        ‖∑ F : MonicDegK K A,w F * χ.1 (AdjoinRoot.mk P.1 F.1)‖^2 ≤
      (qK K:ℝ)^(max (2*r) A) * ∑ F,‖w F‖^2 := by
  have H := multiplicative_large_sieve (primeRow (K:=K) (r:=r)) primeRow_injective
    (r:=r) (fun i => (mem_monicIrredFinsetK_iff.mp i.1.2).2.2)
    (fun i => (mem_monicIrredFinsetK_iff.mp i.1.2).1)
    (fun i => primitive_of_prime (mem_monicIrredFinsetK_iff.mp i.1.2).2.1 _
      (lifted_nonprincipal i.2.2)) w
  rwa [Fintype.sum_sigma] at H

omit [Fintype K] in
/-- Local Gauss normalization for the field at each prime: the squared
absolute value equals the cardinality of the actual residue field. -/
theorem prime_gauss_norm_sq {P : K[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    {χ : MulChar (AdjoinRoot P) ℂ} (hχ : χ≠1) {ψ : AddChar (AdjoinRoot P) ℂ}
    (hψ : ψ.IsPrimitive) : ‖gaussSum χ ψ‖^2=(Fintype.card (AdjoinRoot P):ℝ) := by
  have h := gaussSum_mul_gaussSum_eq_card hχ hψ
  rw [←star_gaussSum_eq,←starRingEnd_apply,Complex.mul_conj'] at h
  exact_mod_cast h

end SuperPolyChar2.Part48b
