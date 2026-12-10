import SuperPolyChar2.Part42bPrimeFrequencies
import Char2Chowla.Part25d1GowersNormAndParsevalLift

/-! # Trace characters and the prime-denominator large sieve in characteristic two -/

namespace SuperPolyChar2.Part44b

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part25d1
open SuperPolyChar2.Part39a SuperPolyChar2.Part42a SuperPolyChar2.Part42b
open scoped Classical

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]
noncomputable local instance finiteTraceBox (d : ℕ) : Fintype (degreeLT F d) := fintypeDegreeLTK F d

private noncomputable def wordForm {d : ℕ} (w : F[X]) : degreeLT F d →+ ZMod 2 where
  toFun x := trK ((w*x.1).coeff (d-1))
  map_zero' := by simp
  map_add' := by intro x y; simp [mul_add]

/-- The top-coefficient pairing on low-degree polynomials is nondegenerate. -/
private theorem wordForm_injective {d : ℕ} (hd : 0<d) :
    Function.Injective (fun w : degreeLT F d => wordForm (d:=d) w.1) := by
  intro v w h
  apply Subtype.ext
  ext j
  by_cases hj : j<d
  · let i := (d-1)-j
    have hi : i<d := by dsimp [i]; omega
    by_contra hcoeff
    let a := v.1.coeff j - w.1.coeff j
    have ha : a≠0 := sub_ne_zero.mpr hcoeff
    obtain ⟨y,hy⟩ := trK_ne_zero (K:=F)
    let c := y/a
    let x : degreeLT F d := ⟨C c * X^i,mem_degreeLT.mpr (by
      apply (degree_mul_le ..).trans_lt
      rw [degree_X_pow]
      exact ((add_le_add_left degree_C_le _) : _ ≤ (0:WithBot ℕ)+i).trans_lt (by simpa using hi))⟩
    have hc := DFunLike.congr_fun h x
    change trK ((v.1*(C c*X^i)).coeff (d-1)) = trK ((w.1*(C c*X^i)).coeff (d-1)) at hc
    rw [show d-1=j+i by dsimp [i];omega,show v.1*(C c*X^i)=(C c*v.1)*X^i by ring,
      show w.1*(C c*X^i)=(C c*w.1)*X^i by ring,coeff_mul_X_pow,coeff_mul_X_pow,coeff_C_mul,coeff_C_mul] at hc
    apply hy
    rw [show y=c*v.1.coeff j-c*w.1.coeff j by rw [←mul_sub];exact (div_mul_cancel₀ y ha).symm,map_sub,hc,sub_self]
  · have hz (x : degreeLT F d) : x.1.coeff j=0 :=
      coeff_eq_zero_of_degree_lt ((mem_degreeLT.mp x.2).trans_le (by exact_mod_cast (le_of_not_gt hj)))
    rw [hz v,hz w]

private theorem word_orthogonal {d : ℕ} (hd : 0<d) (v w : degreeLT F d) :
    wAvg (fun x : degreeLT F d => walshSign (wordForm (d:=d) v.1 x)*walshSign (wordForm (d:=d) w.1 x)) =
      if v=w then 1 else 0 := by
  classical
  have he (x : degreeLT F d) : walshSign (wordForm (d:=d) v.1 x)*walshSign (wordForm (d:=d) w.1 x) =
      walshSign (((wordForm (d:=d) v.1)+(wordForm (d:=d) w.1)) x) := (walshSign_add ..).symm
  have hz : (wordForm (d:=d) v.1)+(wordForm (d:=d) w.1)=0 ↔ v=w := by
    constructor
    · intro h
      apply wordForm_injective hd
      ext x
      have hx := DFunLike.congr_fun h x
      change wordForm (d:=d) v.1 x+wordForm (d:=d) w.1 x=0 at hx
      exact add_right_cancel (hx.trans (CharTwo.add_self_eq_zero _).symm)
    · rintro rfl
      ext x
      change wordForm (d:=d) v.1 x+wordForm (d:=d) v.1 x=0
      exact CharTwo.add_self_eq_zero _
  simp_rw [he]
  rw [wAvg,sum_primal_walshSign]
  by_cases h : v=w
  · rw [ite_eq_left (hz.mpr h),ite_eq_left h,div_self (by exact_mod_cast Fintype.card_ne_zero)]
  · rw [ite_eq_right (fun he => h (hz.mp he)),ite_eq_right h,zero_div]

/-- Concrete additive character of a prime rational frequency, taking the
constant digit of the polynomial quotient of X times its numerator. -/
noncomputable def primeSign (p u x : F[X]) : ℝ :=
  walshSign (trK ((frequencyWord 1 p (u*x)).coeff 0))

omit [Fintype F] [CharP F 2] in
private theorem freq_lt {p u : F[X]} {d t : ℕ} (hm : p.Monic) (ht : p.natDegree=t)
    (du : u.natDegree<t) :
    (frequencyWord d p u).degree < (↑d:WithBot ℕ) := by
  change ((X^d*u)/ₘp).degree < _
  by_cases hz : (X^d*u)/ₘp=0
  · simp [hz]
  by_cases h0 : u=0
  · simp [h0] at hz
  have hle : p.degree ≤ (X^d*u).degree := le_of_not_gt (fun he => hz ((divByMonic_eq_zero_iff hm).mpr he))
  rw [degree_eq_natDegree hm.ne_zero,degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ X_ne_zero) h0),
    natDegree_mul (pow_ne_zero _ X_ne_zero) h0,natDegree_X_pow,ht] at hle
  have ha : t≤d+u.natDegree := by exact_mod_cast hle
  rw [degree_eq_natDegree hz,natDegree_divByMonic _ hm,natDegree_mul (pow_ne_zero _ X_ne_zero) h0,natDegree_X_pow,ht]
  exact_mod_cast (by omega : d+u.natDegree-t < d)

/-- Dual large sieve on the low-degree box over the given field. The bound holds
for arbitrary signed coefficients and an arbitrary subset of prime fractions. -/
theorem prime_large_sieve (S : Finset (F[X] × F[X])) {d t : ℕ} (hd : 0<d)
    (hm : ∀ z∈S, z.1.Monic) (hi : ∀ z∈S, Irreducible z.1)
    (dt : ∀ z∈S, z.1.natDegree=t) (hn : ∀ z∈S, z.2≠0)
    (du : ∀ z∈S, z.2.natDegree<t) (a : ↥S→ℝ) :
    wAvg (fun x : degreeLT F d => (∑ z : ↥S, a z*primeSign z.1.1 z.1.2 x.1)^2) ≤
      ((qK F:ℝ)^(2*t-d))*∑ z : ↥S,(a z)^2 := by
  classical
  let key (z : ↥S) : degreeLT F d := ⟨frequencyWord d z.1.1 z.1.2,
    mem_degreeLT.mpr (freq_lt (hm _ z.2) (dt _ z.2) (du _ z.2))⟩
  have hM (w : degreeLT F d) : ((univ:Finset ↥S).filter (fun z => key z=w)).card ≤ (qK F)^(2*t-d) := by
    let U := (univ:Finset ↥S).filter (fun z => key z=w)
    let V := S.filter (fun z => frequencyWord d z.1 z.2=w.1)
    let f (z : ↥U) : ↥V := ⟨z.1.1,mem_filter.mpr ⟨z.1.2,congrArg Subtype.val ((mem_filter.mp z.2).2)⟩⟩
    have hf : Function.Injective f := by
      intro x y e
      exact Subtype.ext (Subtype.ext (congrArg (fun z : ↥V => z.1) e))
    have hh := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe,Fintype.card_coe] at hh
    have h₁ := word_fiber_bound S d t hm hi dt hn du w.1
    refine hh.trans (le_trans ?_ h₁)
    apply Finset.card_le_card
    intro z hz
    simpa only [V,Finset.mem_filter] using hz
  have hw (x : degreeLT F d) (z : ↥S) : primeSign z.1.1 z.1.2 x.1 = walshSign (wordForm (key z).1 x) := by
    unfold primeSign
    exact congrArg (fun z : F => walshSign (trK z)) (word_pairing (hm _ z.2) _ _ hd (mem_degreeLT.mp x.2)).symm
  simp_rw [hw]
  have hs := large_sieve (fun w : degreeLT F d => fun x => walshSign (wordForm (d:=d) w.1 x))
    (word_orthogonal hd) key _ hM a
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hs

end SuperPolyChar2.Part44b
namespace SuperPolyChar2.Part44b

open Polynomial Finset
open Char2Chowla.Part27a1
open SuperPolyChar2.Part39a SuperPolyChar2.Part32a SuperPolyChar2.Part42a SuperPolyChar2.Part42b
open scoped Classical
variable {F₂ : Type*} [Field F₂] [Fintype F₂] [CharP F₂ 2]
noncomputable local instance finiteTracePairBox (n : ℕ) : Fintype (degreeLT F₂ n) := fintypeDegreeLTK F₂ n
noncomputable local instance finiteTracePairMonics (n : ℕ) : Fintype (MonicDegK F₂ n) := fintypeMonicDegK F₂ n

/-- The two-dimensional inequality for the actual prime rational characters,
first on an independent pair of low-digit boxes. -/
theorem two_prime_large_sieve (S : Finset (F₂[X] × F₂[X])) {d t : ℕ} (hd : 0<d)
    (hm : ∀ z∈S, z.1.Monic) (hi : ∀ z∈S, Irreducible z.1)
    (dt : ∀ z∈S, z.1.natDegree=t) (hn : ∀ z∈S, z.2≠0)
    (du : ∀ z∈S, z.2.natDegree<t) (a : ↥S→↥S→ℝ) :
    wAvg (fun z : degreeLT F₂ d × degreeLT F₂ d =>
      (∑ i : ↥S, (∑ j : ↥S, a i j*primeSign j.1.1 j.1.2 z.2.1) * primeSign i.1.1 i.1.2 z.1.1)^2) ≤
      ((qK F₂:ℝ)^(2*t-d))^2 * ∑ i : ↥S, ∑ j : ↥S, (a i j)^2 := by
  let M := (qK F₂:ℝ)^(2*t-d)
  let f (x y : degreeLT F₂ d) :=
    (∑ i : ↥S, (∑ j : ↥S, a i j*primeSign j.1.1 j.1.2 y.1)*primeSign i.1.1 i.1.2 x.1)^2
  have h₁ (y:degreeLT F₂ d) : wAvg (fun x => f x y) ≤
      M*∑ i : ↥S, (∑ j : ↥S,a i j*primeSign j.1.1 j.1.2 y.1)^2 :=
    prime_large_sieve S hd hm hi dt hn du _
  have h₂ (i:↥S) := prime_large_sieve S hd hm hi dt hn du (a i)
  have hprod : wAvg (fun z : degreeLT F₂ d × degreeLT F₂ d => f z.1 z.2) =
      wAvg (fun y => wAvg (fun x => f x y)) := by
    unfold wAvg
    rw [Fintype.sum_prod_type,Finset.sum_comm,←Finset.sum_div,Fintype.card_prod,Nat.cast_mul,div_div]
  change wAvg (fun z : degreeLT F₂ d × degreeLT F₂ d => f z.1 z.2) ≤ M^2 * _
  rw [hprod]
  have hstep := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := (Finset.univ : Finset (degreeLT F₂ d))) (fun y _ => h₁ y))
    (Nat.cast_nonneg (Fintype.card (degreeLT F₂ d)) : 0 ≤ (Fintype.card (degreeLT F₂ d):ℝ))
  refine hstep.trans ?_
  rw [←Finset.mul_sum,Finset.sum_comm, mul_div_assoc,pow_two,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by dsimp [M]; positivity)
  rw [Finset.sum_div,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h₂ i

/-- The finite large sieve directly on the joint image of two Frobenius axes.
Offsets may be chosen to remove the fixed leading coefficients of the boxes. -/
theorem frobenius_prime_large_sieve {A d t : ℕ} (hd : 0<d)
    {π τ : F₂[X]} (hπ : π.Monic) (hτ : τ.Monic) (hπi : Irreducible π) (hτi : Irreducible τ) (hne : π≠τ)
    (v w : F₂[X]) (h₁ : ∀ x : MonicDegK F₂ A, (axisD π x.1-v).degree < (↑d:WithBot ℕ))
    (h₂ : ∀ x : MonicDegK F₂ A, (axisD τ x.1-w).degree < (↑d:WithBot ℕ))
    (S : Finset (F₂[X] × F₂[X]))
    (hm : ∀ z∈S, z.1.Monic) (hi : ∀ z∈S, Irreducible z.1)
    (dt : ∀ z∈S, z.1.natDegree=t) (hn : ∀ z∈S, z.2≠0)
    (du : ∀ z∈S, z.2.natDegree<t) (a : ↥S→↥S→ℝ) :
    wAvg (fun x : MonicDegK F₂ A => (∑ i : ↥S, (∑ j : ↥S,
        a i j*primeSign j.1.1 j.1.2 (axisD τ x.1-w))*primeSign i.1.1 i.1.2 (axisD π x.1-v))^2) ≤
      ((qK F₂:ℝ)^(2*d)/(qK F₂:ℝ)^A)*((qK F₂:ℝ)^(2*t-d))^2 * ∑ i : ↥S, ∑ j : ↥S, (a i j)^2 := by
  let f (x : MonicDegK F₂ A) : degreeLT F₂ d × degreeLT F₂ d :=
    (⟨axisD π x.1-v,mem_degreeLT.mpr (h₁ x)⟩,⟨axisD τ x.1-w,mem_degreeLT.mpr (h₂ x)⟩)
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    apply axis_pair_injective hπ hτ hπi hτi hne
    exact Prod.ext (sub_left_inj.mp (congrArg (fun z : degreeLT F₂ d × degreeLT F₂ d => z.1.1) e))
      (sub_left_inj.mp (congrArg (fun z : degreeLT F₂ d × degreeLT F₂ d => z.2.1) e))
  let W (z : degreeLT F₂ d × degreeLT F₂ d) :=
    ∑ i : ↥S,(∑ j : ↥S,a i j*primeSign j.1.1 j.1.2 z.2.1)*primeSign i.1.1 i.1.2 z.1.1
  have hsub := restrict_second_moment f inj W
  simp only [Fintype.card_prod,card_degreeLTK,card_monicDegK,Nat.cast_mul,Nat.cast_pow] at hsub
  rw [←pow_add,←two_mul] at hsub
  refine hsub.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (two_prime_large_sieve S hd hm hi dt hn du a) (by positivity)

end SuperPolyChar2.Part44b

namespace SuperPolyChar2.Part44b

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part25d1
open SuperPolyChar2.Part39a SuperPolyChar2.Part42b
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] [CharP F 2]
noncomputable local instance finiteTraceResidues (d : ℕ) : Fintype (degreeLT F d) := fintypeDegreeLTK F d

omit [Fintype F] in
theorem primeSign_add (p u x y : F[X]) :
    primeSign p u (x+y) = primeSign p u x * primeSign p u y := by
  simp only [primeSign,frequencyWord,mul_add,add_divByMonic,coeff_add,map_add,walshSign_add]

omit [Fintype F] in
theorem primeSign_multiple {p : F[X]} (hm : p.Monic) (u z : F[X]) :
    primeSign p u (p*z) = 1 := by
  unfold primeSign frequencyWord
  rw [pow_one,show X*(u*(p*z)) = p*(X*(u*z)) by ring,mul_divByMonic_cancel_left _ hm]
  simp only [coeff_X_mul_zero,map_zero,walshSign_zero]

/-- Complete a prime residue sum by actual local character orthogonality. -/
theorem residue_orthogonality {p : F[X]} {t : ℕ} (hm : p.Monic) (dt : p.natDegree=t)
    (ht : 0<t) (x : F[X]) :
    wAvg (fun u : degreeLT F t => primeSign p u.1 x) = if p∣x then 1 else 0 := by
  classical
  by_cases h : p∣x
  · rw [ite_eq_left h]
    obtain ⟨z,rfl⟩ := h
    simp only [primeSign_multiple hm,wAvg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact div_self (by exact_mod_cast Fintype.card_ne_zero)
  rw [ite_eq_right h]
  let R := x %ₘ p
  have hr : R≠0 := fun he => h ((modByMonic_eq_zero_iff_dvd hm).mp he)
  have hrdeg : R.natDegree<t := by
    have he := degree_modByMonic_lt x hm
    rw [degree_eq_natDegree hr,degree_eq_natDegree hm.ne_zero,dt] at he
    exact_mod_cast he
  let w : degreeLT F t := ⟨frequencyWord t p R,mem_degreeLT.mpr (freq_lt hm dt hrdeg)⟩
  have hn : w≠0 := by
    intro e
    have he := congrArg Subtype.val e
    change (X^t*R)/ₘp=0 at he
    have hd := (divByMonic_eq_zero_iff hm).mp he
    rw [degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ X_ne_zero) hr),degree_eq_natDegree hm.ne_zero,
      natDegree_mul (pow_ne_zero _ X_ne_zero) hr,natDegree_X_pow,dt] at hd
    have : t+R.natDegree<t := by exact_mod_cast hd
    omega
  have hx (u : degreeLT F t) : primeSign p u.1 x =
      walshSign (wordForm (d:=t) w.1 u)*walshSign (wordForm (d:=t) 0 u) := by
    calc primeSign p u.1 x = primeSign p u.1 (R+p*(x/ₘp)) := by rw [show R+p*(x/ₘp)=x from modByMonic_add_div x p]
         _ = primeSign p u.1 R := by rw [primeSign_add,primeSign_multiple hm,mul_one]
         _ = _ := by
           simp only [wordForm,AddMonoidHom.coe_mk,ZeroHom.coe_mk,zero_mul,coeff_zero,map_zero,walshSign_zero,mul_one,primeSign]
           rw [mul_comm u.1 R,←word_pairing hm R u.1 ht (mem_degreeLT.mp u.2)]
  simp_rw [hx]
  exact (word_orthogonal ht w 0).trans (ite_eq_right hn)

/-- Parseval for an arbitrary weighted list of residues; repeated residues are
counted with their complete diagonal multiplicity. -/
theorem residue_parseval {p : F[X]} {t : ℕ} (hm : p.Monic) (dt : p.natDegree=t)
    (ht : 0<t) {I : Type*} [Fintype I] (x : I→F[X]) (c : I→ℝ) :
    wAvg (fun u : degreeLT F t => (∑ i, c i*primeSign p u.1 (x i))^2) =
      ∑ i, ∑ j, (c i*c j)*(if p∣x i+x j then 1 else 0) := by
  classical
  have hx (u : degreeLT F t) :
      (∑ i, c i*primeSign p u.1 (x i))^2 =
        ∑ i, ∑ j, (c i*c j)*primeSign p u.1 (x i+x j) := by
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [primeSign_add]
    ring
  simp_rw [hx]
  unfold wAvg
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.mul_sum,mul_div_assoc]
  exact congrArg (fun v:ℝ=>(c i*c j)*v) (residue_orthogonality hm dt ht (x i+x j))

end SuperPolyChar2.Part44b
