import SuperPolyChar2.Part55SieveLevel
import SuperPolyChar2.Part52PrimeBudget
import SuperPolyChar2.Part52PrimeRegroup
import SuperPolyChar2.Part53RoughRayProducts

/-! # The arithmetic of the switched ordered three-prime sequence -/
namespace SuperPolyChar2.Part55SwitchArithmetic

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part47c Part47e Part48a Part48b Part52PrimeLargeSieve Part52PrimeConductorLayers
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

def primeLayer {m : K[X]} (a : ℕ) (χ : PolynomialCharacter m) : ℂ :=
  ∑ P ∈ monicIrredFinsetK K a, χ.value P

private def pairBox (K : Type*) [Field K] [Fintype K] (b c : ℕ) :
    Finset (K[X] × K[X]) :=
  (monicIrredFinsetK K b) ×ˢ (monicIrredFinsetK K c)

private def pairFibre {b c : ℕ} (F : MonicDegK K (b+c)) :
    Finset (K[X] × K[X]) :=
  (pairBox K b c).filter (fun p => p.1*p.2=F.1)

/-- Two ordered prime factors of prescribed degrees have at most two
representations for any product, including the diagonal. -/
private theorem pairFibre_card {b c : ℕ} (F : MonicDegK K (b+c)) :
    (pairFibre F).card  ≤  2 := by
  by_cases h : (pairFibre F).Nonempty
  · obtain ⟨p,hp⟩ := h
    have S : pairFibre F ⊆ {p,(p.2,p.1)} := by
      intro r hr
      obtain ⟨rp,re⟩ := mem_filter.mp hr
      obtain ⟨pp,pe⟩ := mem_filter.mp hp
      obtain ⟨rm,ri,_⟩ := mem_monicIrredFinsetK_iff.mp (mem_product.mp rp).1
      obtain ⟨sm,_,_⟩ := mem_monicIrredFinsetK_iff.mp (mem_product.mp rp).2
      obtain ⟨pm,pi,_⟩ := mem_monicIrredFinsetK_iff.mp (mem_product.mp pp).1
      obtain ⟨qm,qi,_⟩ := mem_monicIrredFinsetK_iff.mp (mem_product.mp pp).2
      rcases Part53RoughRayProducts.two_products_unique rm sm pm qm ri pi qi (re.trans pe.symm) with H|H
      · exact mem_insert.mpr (Or.inl (Prod.ext H.1 H.2))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext H.1 H.2)))
    exact (card_le_card S).trans card_le_two
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

private def leftWeight (a : ℕ) (F : MonicDegK K a) : ℂ :=
  if F.1 ∈ monicIrredFinsetK K a then 1 else 0

private def rightWeight {b c : ℕ} (F : MonicDegK K (b+c)) : ℂ :=
  ((pairFibre F).card : ℂ)

private theorem left_eq {I : Type*} (R : I→CharacterRow K) (a : ℕ) (i : I) :
    charLayer R (leftWeight a) i = primeLayer a (R i).2 := by
  let e : {P // P ∈ monicIrredFinsetK K a} → MonicDegK K a := fun P =>
    ⟨P, (mem_monicIrredFinsetK_iff.mp P.2).1, (mem_monicIrredFinsetK_iff.mp P.2).2.2⟩
  have inj : Function.Injective e := fun x y h => Subtype.ext (congrArg (fun F : MonicDegK K a => F.val) h)
  have ims : (univ : Finset {P // P∈monicIrredFinsetK K a}).image e =
      (univ : Finset (MonicDegK K a)).filter (fun x=>x.1 ∈ monicIrredFinsetK K a) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨y,rfl⟩; exact y.2
    · intro hx
      exact ⟨⟨x,hx⟩, Subtype.ext rfl⟩
  unfold charLayer leftWeight primeLayer
  simp only [ite_mul,one_mul,zero_mul,←sum_filter]
  rw [←ims,sum_image inj.injOn]
  exact (sum_subtype _ (p:=fun P=> P∈monicIrredFinsetK K a) (fun _=>Iff.rfl) _).symm

private theorem right_eq {I : Type*} (R : I→CharacterRow K) (b c : ℕ) (i : I) :
    charLayer R (rightWeight (b:=b) (c:=c)) i =
      primeLayer b (R i).2 * primeLayer c (R i).2 := by
  let S := pairBox K b c
  let prod : S → MonicDegK K (b+c) := fun p =>
    have h₁ := mem_monicIrredFinsetK_iff.mp (mem_product.mp p.2).1
    have h₂ := mem_monicIrredFinsetK_iff.mp (mem_product.mp p.2).2
    ⟨p.1.1*p.1.2,h₁.1.mul h₂.1,by rw [h₁.1.natDegree_mul h₂.1,h₁.2.2,h₂.2.2]⟩
  let v (p : K[X] × K[X]) := (R i).2.value (p.1*p.2)
  have side (F : MonicDegK K (b+c)) :
      (∑ p∈S.attach.filter (fun p=>prod p=F),v p.1) =
        rightWeight F * (R i).2.value F.1 := by
    let U := S.attach.filter (fun p=>prod p=F)
    have Umap : U.image Subtype.val=pairFibre F := by
      ext p
      simp only [U,pairFibre,mem_image,mem_filter,mem_attach,true_and]
      constructor
      · rintro ⟨p,h,rfl⟩
        exact ⟨p.2,congrArg Subtype.val h⟩
      · rintro ⟨hp,hq⟩
        exact ⟨⟨p,hp⟩,Subtype.ext hq,rfl⟩
    rw [←sum_image Subtype.val_injective.injOn,Umap]
    unfold rightWeight
    trans ∑ _p∈pairFibre F, (R i).2.value F.1
    · apply sum_congr rfl
      intro p hp
      exact congrArg _ (mem_filter.mp hp).2
    · rw [sum_const,nsmul_eq_mul]
  have agg : (∑ F : MonicDegK K (b+c), ∑ p∈S.attach.filter (fun p=>prod p=F),v p.1) =
      ∑ p∈S,v p := by
    rw [sum_fiberwise_of_maps_to (fun _ _=>mem_univ _) (fun p : S=>v p.1),sum_attach]
  unfold charLayer
  simp_rw [←side]
  rw [agg]
  unfold primeLayer
  simp_rw [sum_mul,mul_sum,←map_mul]
  exact sum_product ..

/-- Actual switched three-prime character sum on primitive conductor rows.
The grouped two-prime sequence has pointwise coefficient at most two, so
the full bilinear large sieve applies without a divisor-moment loss. -/
theorem primitive_triple {I : Type*} [Fintype I] (R : I→CharacterRow K)
    (inj : Function.Injective R) {D a b c : ℕ}
    (degree : ∀ i,(R i).1.natDegree=D)
    (monic : ∀ i,(R i).1.Monic) (prim : ∀ i,Primitive (R i).2) :
    (∑ i, (residueUnitCount (R i).1:ℝ)⁻¹ *
      ‖primeLayer a (R i).2‖ * ‖primeLayer b (R i).2 * primeLayer c (R i).2‖)
       ≤  2*(qK K:ℝ)^(blockExponent D a (b+c)) := by
  have lh : (∑ F : MonicDegK K a, ‖leftWeight a F‖^2)  ≤  (qK K:ℝ)^a := by
    calc _  ≤  ∑ _F : MonicDegK K a, (1:ℝ) := by
           apply sum_le_sum; intro F _; unfold leftWeight; split <;> simp
      _ = _ := by simp [card_monicDegK]
  have rh : (∑ F : MonicDegK K (b+c), ‖rightWeight F‖^2)  ≤  (2:ℝ)^2*(qK K:ℝ)^(b+c) := by
    calc _  ≤  ∑ _F : MonicDegK K (b+c), (2:ℝ)^2 := by
           apply sum_le_sum
           intro F _
           apply pow_le_pow_left₀ (norm_nonneg _)
           rw [rightWeight, Complex.norm_natCast]
           exact_mod_cast pairFibre_card F
      _ = _ := by simp [card_monicDegK, mul_comm]
  simpa only [left_eq,right_eq] using
    bilinear_large_sieve R inj degree monic prim (leftWeight a) (rightWeight (b:=b) (c:=c))
      (by norm_num : (0:ℝ) ≤ 2) lh rh

/-- For the half-level endpoint 49999/100000, the large conductor
range saves `E` degrees as soon as the three layers exceed `2*E`.
This uses the true modulus normalization in the imported large sieve. -/
theorem primitive_triple_saving {I : Type*} [Fintype I] (R : I→CharacterRow K)
    (inj : Function.Injective R) {D a b c : ℕ} {E : ℝ}
    (degree : ∀ i,(R i).1.natDegree=D)
    (monic : ∀ i,(R i).1.Monic) (prim : ∀ i,Primitive (R i).2)
    (hD : E  ≤  D) (ha : 2*E  ≤  a) (hb : 2*E  ≤  (b:ℝ)+c)
    (hlevel : (D:ℝ)+E  ≤  ((a:ℝ)+b+c)/2) :
    (∑ i, (residueUnitCount (R i).1:ℝ)⁻¹ *
      ‖primeLayer a (R i).2‖ * ‖primeLayer b (R i).2 * primeLayer c (R i).2‖)
       ≤  2*(qK K:ℝ)^((a:ℝ)+b+c-E) := by
  apply (primitive_triple R inj degree monic prim).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have q : (1:ℝ)  ≤  qK K := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  apply Real.rpow_le_rpow_of_exponent_le q
  have H := Part55SieveLevel.repository_block_exponent hD ha (show 2*E ≤ ((b+c:ℕ):ℝ) by push_cast; exact hb)
    (show (D:ℝ)+E ≤ ((a:ℝ)+(b+c:ℕ))/2 by push_cast; linarith)
  push_cast at H
  linarith

/-- The two-row average also controls the corrections with exactly two
surviving prime factors. -/
theorem primitive_pair {I : Type*} [Fintype I] (R : I→CharacterRow K)
    (inj : Function.Injective R) {D a b : ℕ}
    (degree : ∀ i,(R i).1.natDegree=D)
    (monic : ∀ i,(R i).1.Monic) (prim : ∀ i,Primitive (R i).2) :
    (∑ i, (residueUnitCount (R i).1:ℝ)⁻¹ *
      ‖primeLayer a (R i).2‖ * ‖primeLayer b (R i).2‖)
       ≤  (qK K:ℝ)^(blockExponent D a b) := by
  have lh (j : ℕ) : (∑ F : MonicDegK K j, ‖leftWeight j F‖^2)  ≤  (qK K:ℝ)^j := by
    calc _  ≤  ∑ _F : MonicDegK K j, (1:ℝ) := by
           apply sum_le_sum; intro F _; unfold leftWeight; split <;> simp
      _ = _ := by simp [card_monicDegK]
  simpa only [left_eq, one_pow, one_mul] using
    bilinear_large_sieve R inj degree monic prim (leftWeight a) (leftWeight b)
      (by norm_num : (0:ℝ) ≤ 1) (lh a) (by simpa only [one_pow,one_mul] using lh b)

theorem primitive_single {I : Type*} [Fintype I] (R : I→CharacterRow K)
    (inj : Function.Injective R) {D a : ℕ}
    (degree : ∀ i,(R i).1.natDegree=D)
    (monic : ∀ i,(R i).1.Monic) (prim : ∀ i,Primitive (R i).2) :
    (∑ i, (residueUnitCount (R i).1:ℝ)⁻¹ * ‖primeLayer a (R i).2‖)
       ≤  (qK K:ℝ)^(((max (2*D) a:ℕ):ℝ)/2+(a:ℝ)/2) := by
  have lh : (∑ F : MonicDegK K a, ‖leftWeight a F‖^2)  ≤  (qK K:ℝ)^a := by
    calc _  ≤  ∑ _F : MonicDegK K a, (1:ℝ) := by
           apply sum_le_sum; intro F _; unfold leftWeight; split <;> simp
      _ = _ := by simp [card_monicDegK]
  let unitW : MonicDegK K 0 → ℂ := fun _=>1
  have uh : (∑ F : MonicDegK K 0, ‖unitW F‖^2)  ≤  (1:ℝ)^2*(qK K:ℝ)^0 := by
    simp [unitW,card_monicDegK]
  have eu (i : I) : charLayer R unitW i = 1 := by
    unfold charLayer
    have eo (F : MonicDegK K 0) : F.val=1 := eq_one_of_monic_natDegree_zero F.2.1 F.2.2
    simp [unitW,eo,card_monicDegK]
  have X : blockExponent D a 0 = (((max (2*D) a:ℕ):ℝ)/2+(a:ℝ)/2) := by
    unfold blockExponent
    simp
    ring
  simpa only [left_eq, eu, norm_one, mul_one, one_mul, X] using
    bilinear_large_sieve R inj degree monic prim (leftWeight a) unitW
      (by norm_num : (0:ℝ) ≤ 1) lh uh

/-- The actual prime divisors of a monic modulus cost at most its
degree, even at the short layers of the switched sequence. -/
theorem omitted_primes_card {m : K[X]} (hm : m.Monic) (a : ℕ) :
    ((monicIrredFinsetK K a).filter (fun P=>P∣m)).card  ≤  m.natDegree := by
  have S : (monicIrredFinsetK K a).filter (fun P=>P∣m) ⊆ irredSuppK m := by
    intro P hP
    obtain ⟨hp,hd⟩ := mem_filter.mp hP
    obtain ⟨hP,hi,_⟩ := mem_monicIrredFinsetK_iff.mp hp
    exact (mem_irredSuppK_iff hm.ne_zero).mpr ⟨hP,hi,hd⟩
  have hprod : (∏ P∈irredSuppK m,P) ∣ m :=
    (prod_monic_primes_dvd_iff_K (fun _ hp=>monic_of_mem_irredSuppK hp)
      (fun _ hp=>prime_of_mem_irredSuppK hp) m).mpr
      (fun P hp=>((mem_irredSuppK_iff hm.ne_zero).mp hp).2.2)
  have hd := natDegree_le_of_dvd hprod hm.ne_zero
  rw [natDegree_prod_of_monic _ _ (fun _ hp=>monic_of_mem_irredSuppK hp)] at hd
  apply (card_le_card S).trans
  refine le_trans ?_ hd
  calc _ = ∑ _P∈irredSuppK m, (1:ℕ) := by simp
    _  ≤  _ := sum_le_sum (fun P hp=>Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hp))

/-- Passing from a character of the original modulus to its primitive
inducing character changes a prime sum only at actual deleted primes. -/
theorem imprimitive_prime_error {m d : K[X]} (hm : m.Monic)
    (χ : PolynomialCharacter m) (ψ : PolynomialCharacter d)
    (agreement : ∀ P, IsCoprime P m → χ.value P=ψ.value P) (a : ℕ) :
    ‖primeLayer a χ - primeLayer a ψ‖  ≤  (m.natDegree:ℝ) := by
  unfold primeLayer
  rw [←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have e (P) (hp : P∈monicIrredFinsetK K a) :
      ‖χ.value P - ψ.value P‖  ≤  if P∣m then (1:ℝ) else 0 := by
    have ip := (mem_monicIrredFinsetK_iff.mp hp).2.1
    by_cases div : P∣m
    · have bad : ¬IsCoprime P m := fun h=>(ip.coprime_iff_not_dvd.mp h) div
      have cz : χ.value P=0 := norm_eq_zero.mp (by rw [χ.norm_eq,ite_eq_right bad])
      rw [ite_eq_left div,cz,zero_sub,norm_neg,ψ.norm_eq]
      split <;> norm_num
    · rw [ite_eq_right div,agreement _ (ip.coprime_iff_not_dvd.mpr div),sub_self,norm_zero]
  apply (sum_le_sum e).trans
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast omitted_primes_card hm a

open Part52ConductorCRT Part52PrimeRegroup Part46l4

/-- Expand the excluded-prime errors by the number of surviving factors. -/
def cutoffBudget (r x y z : ℝ) : ℝ := (x+r)*(y+r)*(z+r)

theorem cutoffBudget_nonneg {r x y z : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0  ≤  cutoffBudget r x y z := by unfold cutoffBudget; positivity

theorem cutoffBudget_expand (r x y z : ℝ) :
    cutoffBudget r x y z =
      x*y*z+r*(x*y+x*z+y*z)+r^2*(x+y+z)+r^3 := by unfold cutoffBudget; ring

theorem imprimitive_triple_bound {m d : K[X]} (hm : m.Monic)
    (χ : PolynomialCharacter m) (ψ : PolynomialCharacter d)
    (agreement : ∀ P, IsCoprime P m → χ.value P=ψ.value P)
    (a b c : ℕ) {r : ℝ} (hR : (m.natDegree:ℝ)  ≤  r) :
    ‖primeLayer a χ * primeLayer b χ * primeLayer c χ‖  ≤ 
      cutoffBudget r ‖primeLayer a ψ‖ ‖primeLayer b ψ‖ ‖primeLayer c ψ‖ := by
  have bound (j : ℕ) : ‖primeLayer j χ‖  ≤  ‖primeLayer j ψ‖ + r := by
    have H := (norm_add_le (primeLayer j χ-primeLayer j ψ) _).trans
      (add_le_add (imprimitive_prime_error hm χ ψ agreement j |>.trans hR) (le_rfl : ‖primeLayer j ψ‖ ≤ _))
    simpa [sub_add_cancel,add_comm] using H
  rw [norm_mul,norm_mul]
  unfold cutoffBudget
  have rr : 0 ≤ r := (Nat.cast_nonneg _).trans hR
  exact mul_le_mul (mul_le_mul (bound a) (bound b) (norm_nonneg _) (by positivity))
    (bound c) (norm_nonneg _) (by positivity)

omit [Fintype K] in
private theorem positive_inducing_degree {m d : K[X]} (dm : d.Monic)
    {χ : MulChar (AdjoinRoot m) ℂ} (hχ : χ ≠ 1)
    (ψ : MulChar (AdjoinRoot d) ℂ)
    (eq : ∀ F : K[X], IsCoprime F m → χ (AdjoinRoot.mk m F) = ψ (AdjoinRoot.mk d F)) :
    0 < d.natDegree := by
  by_contra! h
  have one : d=1 := eq_one_of_monic_natDegree_zero dm (by omega)
  subst d
  apply hχ
  apply MulChar.ext
  intro u
  obtain ⟨F,hF⟩ := AdjoinRoot.mk_surjective (u:AdjoinRoot m)
  have hu := (unit_mk_iff m F).mp (hF ▸ u.isUnit)
  rw [←hF, eq F hu]
  have he : AdjoinRoot.mk (1:K[X]) F = AdjoinRoot.mk 1 1 :=
    AdjoinRoot.mk_eq_mk.mpr (one_dvd _)
  rw [he,map_one,map_one]
  have h1 : (1 : MulChar (AdjoinRoot m) ℂ) (u:AdjoinRoot m) = 1 := MulChar.one_apply u.isUnit
  rw [hF,h1]

def rowBudget {k : ℕ} (r : ℝ) (a b c : ℕ) (i : ConductorRows K k) : ℝ :=
  cutoffBudget r (primeNorm a i) (primeNorm b i) (primeNorm c i)

/-- Actual fixed-modulus primitive regrouping for a product of three
prime rows; no restriction relating the lengths to the modulus is made. -/
theorem switched_modulus_regroup {k : ℕ} (m : SquarefreeModuli K k) (a b c : ℕ)
    {r : ℝ} (hk : (k:ℝ) ≤ r) :
    (∑ χ : {χ : MulChar (AdjoinRoot m.1.1) ℂ // χ ≠ 1},
      ‖(∑ P∈monicIrredFinsetK K a, χ.1 (AdjoinRoot.mk m.1.1 P)) *
        (∑ P∈monicIrredFinsetK K b, χ.1 (AdjoinRoot.mk m.1.1 P)) *
        (∑ P∈monicIrredFinsetK K c, χ.1 (AdjoinRoot.mk m.1.1 P))‖)  ≤ 
    ∑ i ∈ (univ : Finset (ConductorRows K k)).filter
        (fun i => 0 < (i.1 : ℕ) ∧ conductor i ∣ m.1.1), rowBudget r a b c i := by
  let M := m.1.1
  let C := {χ : MulChar (AdjoinRoot M) ℂ // χ ≠ 1}
  have rm : 0 ≤ r := (Nat.cast_nonneg k).trans hk
  have create (χ : C) : ∃ i : ConductorRows K k,
      (0 < (i.1 : ℕ) ∧ conductor i ∣ M) ∧
      ∀ F : K[X], IsCoprime F M → χ.1 (AdjoinRoot.mk M F) = inducingValue i F := by
    obtain ⟨d,dm,ds,hd,ψ,hp,eq⟩ := exists_primitive_divisor m.1.2.1 m.2 χ.1
    have deg : d.natDegree ≤ k := (natDegree_le_of_dvd hd m.1.2.1.ne_zero).trans_eq m.1.2.2
    let j : Fin (k+1) := ⟨d.natDegree,by omega⟩
    let dd : SquarefreeModuli K j.val := ⟨⟨d,dm,rfl⟩,ds⟩
    let i : ConductorRows K k := ⟨j,⟨dd,⟨ψ,(@primitiveAt_iff K _ d (residueFintype dm) ψ).mp hp⟩⟩⟩
    exact ⟨i,⟨positive_inducing_degree dm χ.2 ψ eq,hd⟩,eq⟩
  choose e he eq using create
  have inj : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    have hy := eq y
    rw [←h] at hy
    exact eq_of_shared_inducing_character (e x).2.2.1 (eq x) hy
  have point (χ : C) :
      ‖(∑ P∈monicIrredFinsetK K a, χ.1 (AdjoinRoot.mk M P)) *
        (∑ P∈monicIrredFinsetK K b, χ.1 (AdjoinRoot.mk M P)) *
        (∑ P∈monicIrredFinsetK K c, χ.1 (AdjoinRoot.mk M P))‖  ≤  rowBudget r a b c (e χ) := by
    let : Fintype (AdjoinRoot M) := residueFintype m.1.2.1
    let χ' := liftCharacter M χ.1
    let ψ := (squarefreeRow (e χ).2).2
    have eq' (P : K[X]) (h : IsCoprime P M) : χ'.value P=ψ.value P := eq χ P h
    have hr : (M.natDegree:ℝ) ≤ r := by rw [m.1.2.2]; exact hk
    exact imprimitive_triple_bound m.1.2.1 χ' ψ eq' a b c hr
  calc _  ≤  ∑ χ : C, rowBudget r a b c (e χ) := sum_le_sum fun χ _=>point χ
    _ = ∑ i∈(univ : Finset C).image e, rowBudget r a b c i := (sum_image inj.injOn).symm
    _  ≤  _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨χ,_,rfl⟩ := mem_image.mp hi
        exact mem_filter.mpr ⟨mem_univ _,he χ⟩
      · intro i _ _
        exact cutoffBudget_nonneg rm (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)

/-- Fourier inversion for the switched ordered triple, with its exact
principal contribution the product of the three reduced row counts. -/
def switchedCount (a b c : ℕ) (m h : K[X]) : ℕ :=
  ((((monicIrredFinsetK K a) ×ˢ (monicIrredFinsetK K b)) ×ˢ
    (monicIrredFinsetK K c)).filter (fun P=>m ∣ P.1.1*P.1.2*P.2-h)).card

private def unitPrimeCount (a : ℕ) (m : K[X]) : ℕ :=
  ((monicIrredFinsetK K a).filter (fun P=>IsCoprime P m)).card

theorem switched_discrepancy_le [CharP K 2] {k : ℕ} (m : SquarefreeModuli K k)
    (a b c : ℕ) (h : K[X]) (hh : IsCoprime h m.1.1) :
    ‖(switchedCount a b c m.1.1 h:ℂ) -
      ((unitPrimeCount a m.1.1:ℂ)*unitPrimeCount b m.1.1*unitPrimeCount c m.1.1) /
        (residueUnitCount m.1.1:ℂ)‖  ≤ 
     (residueUnitCount m.1.1:ℝ)⁻¹ *
     ∑ χ : {χ : MulChar (AdjoinRoot m.1.1) ℂ // χ ≠ 1},
      ‖(∑ P∈monicIrredFinsetK K a, χ.1 (AdjoinRoot.mk m.1.1 P)) *
        (∑ P∈monicIrredFinsetK K b, χ.1 (AdjoinRoot.mk m.1.1 P)) *
        (∑ P∈monicIrredFinsetK K c, χ.1 (AdjoinRoot.mk m.1.1 P))‖ := by
  let M := m.1.1
  let u := ((unit_mk_iff M h).mpr hh).unit
  let C := MulChar (AdjoinRoot M) ℂ
  let w (χ : C) := χ (↑(u⁻¹) : AdjoinRoot M)
  let S (a : ℕ) (χ : C) := ∑ P∈monicIrredFinsetK K a, χ (AdjoinRoot.mk M P)
  let T (χ : C) := S a χ*S b χ*S c χ
  let N := switchedCount a b c M h
  let φ := residueUnitCount M
  have φpos : 0 < (φ:ℝ) := Part48e.totient_pos m.1.2.1
  have nonzero : (φ:ℂ)≠0 := by exact_mod_cast φpos.ne'
  let B := ((monicIrredFinsetK K a) ×ˢ (monicIrredFinsetK K b)) ×ˢ (monicIrredFinsetK K c)
  let prod (P : (K[X]×K[X])×K[X]) := P.1.1*P.1.2*P.2
  have sep (χ : C) : T χ = ∑ P∈B,χ (AdjoinRoot.mk M (prod P)) := by
    unfold T S B prod
    simp only [sum_product, map_mul]
    simp only [←mul_sum, ←sum_mul]
  have H : (∑ χ : C,w χ*T χ)=(φ:ℂ)*(N:ℂ) := by
    simp_rw [sep,mul_sum]
    rw [sum_comm]
    have rows (P) : (∑ χ : C,w χ*χ (AdjoinRoot.mk M (prod P))) =
        if M∣prod P-h then (φ:ℂ) else 0 := by
      have eq : φ=Nat.card (AdjoinRoot M)ˣ :=
        Part46l5.residue_unit_count_eq_card_units m.1.2.1
      rw [eq]
      exact Part48f2.class_fourier hh (prod P)
    simp_rw [rows]
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_comm _ _
  have prin (j : ℕ) : S j 1 = (unitPrimeCount j M:ℂ) := by
    have each (P : K[X]) : (1:C) (AdjoinRoot.mk M P) =
        if IsCoprime P M then 1 else 0 := by
      by_cases cop : IsCoprime P M
      · exact (MulChar.one_apply ((unit_mk_iff M P).mpr cop)).trans (ite_eq_left cop).symm
      · exact (MulChar.map_nonunit _ (fun h => cop ((unit_mk_iff M P).mp h))).trans (ite_eq_right cop).symm
    unfold S unitPrimeCount
    simp_rw [each]
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  let X : ℂ := (unitPrimeCount a M:ℂ)*unitPrimeCount b M*unitPrimeCount c M
  have hx : w 1*T 1=X := by
    rw [show w 1=1 from MulChar.one_apply (u⁻¹).isUnit,one_mul]
    unfold T X
    rw [prin,prin,prin]
  have rest : (∑ χ∈(univ:Finset C).erase 1,w χ*T χ)=(φ:ℂ)*(N:ℂ)-X := by
    apply eq_sub_of_add_eq
    rw [←hx,sum_erase_add _ _ (mem_univ _)]
    exact H
  change ‖(N:ℂ)-X/(φ:ℂ)‖  ≤  _
  have eq : (N:ℂ)-X/(φ:ℂ)=(∑ χ∈(univ:Finset C).erase 1,w χ*T χ)/(φ:ℂ) := by
    rw [rest]; field_simp
  rw [eq,norm_div,Complex.norm_natCast,div_eq_mul_inv,mul_comm _ (φ:ℝ)⁻¹]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr φpos.le)
  apply (norm_sum_le _ _).trans
  have f (χ : C) : ‖w χ*T χ‖=‖T χ‖ := by
    rw [norm_mul,show ‖w χ‖=1 from
      Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity (u⁻¹)),one_mul]
  simp_rw [f]
  exact (sum_subtype _ (p:=fun χ : C=>χ≠1) (fun _=>by simp) _).le

/-- Weighted cofactor regrouping is insensitive to the shape of the prime
tuple statistic. All modulus dependence in the deleted-prime bound
can be majorized by the common parameter r before regrouping. -/
theorem switched_degree_regroup [CharP K 2] (k a b c : ℕ) {r : ℝ}
    (hk : (k:ℝ) ≤ r) :
    (∑ m : SquarefreeModuli K k, (residueUnitCount m.1.1:ℝ)⁻¹ *
      ∑ χ : {χ : MulChar (AdjoinRoot m.1.1) ℂ // χ ≠ 1},
        ‖(∑ P∈monicIrredFinsetK K a, χ.1 (AdjoinRoot.mk m.1.1 P)) *
          (∑ P∈monicIrredFinsetK K b, χ.1 (AdjoinRoot.mk m.1.1 P)) *
          (∑ P∈monicIrredFinsetK K c, χ.1 (AdjoinRoot.mk m.1.1 P))‖)  ≤ 
    Real.exp 3 * ∑ i ∈ (univ : Finset (ConductorRows K k)).filter (fun i => 0 < (i.1 : ℕ)),
      (residueUnitCount (conductor i):ℝ)⁻¹ * rowBudget r a b c i := by
  let A := (univ : Finset (ConductorRows K k)).filter (fun i => 0 < (i.1 : ℕ))
  let B (i : ConductorRows K k) := (univ : Finset (SquarefreeModuli K k)).filter
    (fun m => conductor i ∣ m.1.1)
  let w (m : SquarefreeModuli K k) := (residueUnitCount m.1.1:ℝ)⁻¹
  let t := rowBudget (K:=K) (k:=k) r a b c
  have reindex :
      (∑ m : SquarefreeModuli K k, w m *
        ∑ i ∈ univ.filter (fun i : ConductorRows K k => 0 < (i.1 : ℕ) ∧ conductor i ∣ m.1.1),
          t i) =
        ∑ i ∈ A, (∑ m ∈ B i,w m)*t i := by
    simp only [A,B,sum_filter,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    by_cases hp : 0 < (i.1 : ℕ)
    · rw [ite_eq_left hp]
      apply sum_congr rfl
      intro m _
      by_cases hd : conductor i ∣ m.1.1 <;> simp [hp,hd]
    · simp [hp]
  calc
    _  ≤  ∑ m : SquarefreeModuli K k, w m *
        ∑ i ∈ univ.filter (fun i : ConductorRows K k => 0 < (i.1 : ℕ) ∧ conductor i ∣ m.1.1),
          t i :=
      sum_le_sum (fun m _ => mul_le_mul_of_nonneg_left (switched_modulus_regroup m a b c hk) (by positivity))
    _ = _ := reindex
    _  ≤  _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (cofactor_mass i)
        (cutoffBudget_nonneg ((Nat.cast_nonneg k).trans hk) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _))

/-- Uniform correction cap for local exclusions. The terms with two
surviving factors are bilinear; those with one are the length-zero
specialization of the same large sieve. -/
theorem conductor_row_budget [CharP K 2] (D a b c : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (E₃ E₂ E₁ : ℝ)
    (h₃ : blockExponent D a (b+c) ≤ E₃)
    (hab : blockExponent D a b ≤ E₂) (hac : blockExponent D a c ≤ E₂)
    (hbc : blockExponent D b c ≤ E₂)
    (ha : (((max (2*D) a:ℕ):ℝ)+(a:ℝ))/2 ≤ E₁)
    (hb : (((max (2*D) b:ℕ):ℝ)+(b:ℝ))/2 ≤ E₁)
    (hc : (((max (2*D) c:ℕ):ℝ)+(c:ℝ))/2 ≤ E₁) :
    (∑ i : SquarefreeRows K D, (residueUnitCount (squarefreeRow i).1:ℝ)⁻¹ *
      cutoffBudget r ‖primeLayer a (squarefreeRow i).2‖ ‖primeLayer b (squarefreeRow i).2‖
        ‖primeLayer c (squarefreeRow i).2‖)  ≤ 
      2*(qK K:ℝ)^E₃+3*r*(qK K:ℝ)^E₂+3*r^2*(qK K:ℝ)^E₁+r^3*(qK K:ℝ)^D := by
  let R := squarefreeRow (K:=K) (r:=D)
  let w (i : SquarefreeRows K D) := (residueUnitCount (R i).1:ℝ)⁻¹
  let N (j : ℕ) (i : SquarefreeRows K D) := ‖primeLayer j (R i).2‖
  let q : ℝ := qK K
  have q1 : 1 ≤ q := by dsimp [q]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card K)
  have hd (i : SquarefreeRows K D) : (R i).1.natDegree=D := i.1.1.2.2
  have hm (i : SquarefreeRows K D) : (R i).1.Monic := i.1.1.2.1
  have hp (i : SquarefreeRows K D) : Primitive (R i).2 := i.2.2
  have inj : Function.Injective R := squarefreeRow_injective
  have B₃ : (∑ i,w i*(N a i*N b i*N c i))  ≤  2*q^E₃ := by
    have H := (primitive_triple R inj hd hm hp (a:=a) (b:=b) (c:=c)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q1 h₃) (by norm_num))
    simp only [norm_mul, mul_assoc] at H ⊢
    exact H
  have B₂ {s t : ℕ} (h : blockExponent D s t ≤ E₂) :
      (∑ i,w i*(N s i*N t i))  ≤  q^E₂ := by
    have H := (primitive_pair R inj hd hm hp (a:=s) (b:=t)).trans (Real.rpow_le_rpow_of_exponent_le q1 h)
    simpa only [mul_assoc] using H
  have B₁ {j : ℕ} (h : (((max (2*D) j:ℕ):ℝ)+(j:ℝ))/2 ≤ E₁) :
      (∑ i,w i*N j i)  ≤  q^E₁ := by
    have E : (((max (2*D) j:ℕ):ℝ)/2+(j:ℝ)/2) ≤ E₁ := by linarith
    exact (primitive_single R inj hd hm hp (a:=j)).trans (Real.rpow_le_rpow_of_exponent_le q1 E)
  have B₀ : (∑ i,w i) ≤ q^D := primitive_weight_cap D
  change (∑ i,w i*cutoffBudget r (N a i) (N b i) (N c i)) ≤ _
  rw [show (∑ i,w i*cutoffBudget r (N a i) (N b i) (N c i)) =
    (∑ i,w i*(N a i*N b i*N c i)) +
    r*((∑ i,w i*(N a i*N b i))+(∑ i,w i*(N a i*N c i))+(∑ i,w i*(N b i*N c i))) +
    r^2*((∑ i,w i*N a i)+(∑ i,w i*N b i)+(∑ i,w i*N c i)) + r^3*(∑ i,w i) by
      simp only [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [cutoffBudget_expand]
      ring]
  have P₂ := mul_le_mul_of_nonneg_left ((add_le_add (add_le_add (B₂ hab) (B₂ hac)) (B₂ hbc))) hr
  have P₁ := mul_le_mul_of_nonneg_left ((add_le_add (add_le_add (B₁ ha) (B₁ hb)) (B₁ hc))) (pow_nonneg hr 2)
  have P₀ := mul_le_mul_of_nonneg_left B₀ (pow_nonneg hr 3)
  linarith only [B₃,P₂,P₁,P₀]

/-- The numeric half-level condition 49999/100000 leaves an explicit
saving for the deleted-prime corrections, in every active-max case. -/
theorem halflevel_exponents {D a b c z n : ℕ} {e : ℝ}
    (hn : a+b+c=n) (ha : z ≤ a) (hb : z ≤ b) (hc : z ≤ c)
    (lev : 100000*D ≤ 49999*n)
    (he : 0 ≤ e) (ez : 2*e ≤ (z:ℝ)) (ed : e ≤ D)
    (eh : 100000*e ≤ (n:ℝ)) :
    blockExponent D a (b+c)  ≤  (n:ℝ)-e ∧
    blockExponent D a b  ≤  (n:ℝ)-e ∧
    blockExponent D a c  ≤  (n:ℝ)-e ∧
    blockExponent D b c  ≤  (n:ℝ)-e ∧
    (((max (2*D) a:ℕ):ℝ)+(a:ℝ))/2  ≤  (n:ℝ)-e ∧
    (((max (2*D) b:ℕ):ℝ)+(b:ℝ))/2  ≤  (n:ℝ)-e ∧
    (((max (2*D) c:ℕ):ℝ)+(c:ℝ))/2  ≤  (n:ℝ)-e := by
  have hn' : (a:ℝ)+b+c=n := by exact_mod_cast hn
  have hl : 100000*(D:ℝ) ≤ 49999*(n:ℝ) := by exact_mod_cast lev
  have hD : (D:ℝ)+e ≤ (n:ℝ)/2 := by linarith
  have A : (z:ℝ) ≤ a := by exact_mod_cast ha
  have B : (z:ℝ) ≤ b := by exact_mod_cast hb
  have C : (z:ℝ) ≤ c := by exact_mod_cast hc
  have tw {s t : ℕ} (h : (s:ℝ)+t ≤ n) (hs : (z:ℝ) ≤ s) (ht : (z:ℝ) ≤ t) :
      blockExponent D s t  ≤  (n:ℝ)-e := by
    unfold blockExponent
    rcases le_total (2*D) s with h₁|h₁ <;> rcases le_total (2*D) t with h₂|h₂ <;>
      simp only [max_eq_right,max_eq_left,h₁,h₂,Nat.cast_mul,Nat.cast_ofNat]
    all_goals linarith
  have sg (t : ℕ) (h : (t:ℝ) ≤ (n:ℝ)-2*(z:ℝ)) :
      (((max (2*D) t:ℕ):ℝ)+(t:ℝ))/2  ≤  (n:ℝ)-e := by
    have H := Part55SieveLevel.single_factor_exponent he (show (t:ℝ) ≤ (n:ℝ)-2*e by linarith)
      (show (D:ℝ) ≤ (n:ℝ)/2 by linarith)
    rw [Nat.cast_max,Nat.cast_mul,Nat.cast_ofNat,max_comm]
    linarith
  refine ⟨tw (s:=a) (t:=b+c) (by push_cast; linarith) A (by push_cast; linarith),?_,?_,?_,?_,?_,?_⟩
  · exact tw (by linarith) A B
  · exact tw (by linarith) A C
  · exact tw (by linarith) B C
  · exact sg a (by linarith)
  · exact sg b (by linarith)
  · exact sg c (by linarith)

private theorem primeLayer_le_pow [CharP K 2] {m : K[X]} {j : ℕ}
    (hj : 0<j) (χ : PolynomialCharacter m) : ‖primeLayer j χ‖  ≤  (qK K:ℝ)^j := by
  unfold primeLayer
  apply (norm_sum_le _ _).trans
  calc _  ≤  ∑ _P∈monicIrredFinsetK K j,(1:ℝ) := by
          apply sum_le_sum
          intro P _
          rw [χ.norm_eq]
          split <;> norm_num
    _  ≤  _ := by
          rw [sum_const,nsmul_eq_mul,mul_one]
          change (Iq K j:ℝ)  ≤  _
          exact_mod_cast (Nat.le_mul_of_pos_left (Iq K j) hj).trans (Iq_upper_bound (K:=K) hj)

/-- Small positive conductor rows, with the inherited elementary
squarefree primitive zero-free estimate at one prime side. -/
theorem low_primitive_triple [CharP K 2] {D T a b c : ℕ}
    (Dp : 0<D) (DT : D ≤ T) (T2 : 2 ≤ T) (room : 6*T ≤ a)
    (cube : T^3 ≤ a) (logsize : 224*Real.log (qK K:ℝ) ≤ (T:ℝ))
    (bp : 0<b) (cp : 0<c) :
    (∑ i : SquarefreeRows K D,(residueUnitCount (squarefreeRow i).1:ℝ)⁻¹*
      (‖primeLayer a (squarefreeRow i).2‖ * ‖primeLayer b (squarefreeRow i).2‖ *
        ‖primeLayer c (squarefreeRow i).2‖))  ≤ 
      ((T:ℝ)+((a:ℝ)+1)^4+(a:ℝ))*(qK K:ℝ)^(a+b+c-T) := by
  let q : ℝ := qK K
  let R := squarefreeRow (K:=K) (r:=D)
  let w (i : SquarefreeRows K D) : ℝ := (residueUnitCount (R i).1:ℝ)⁻¹
  let f (i : SquarefreeRows K D) := ‖primeLayer a (R i).2‖
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have H := Part52PrimeAverage.conductor_budget (K:=K) Dp DT (show 0<T by omega) room
  have B := Part52PrimeBudget.scaledBudget_simplify (K:=K) T2 cube room logsize
  unfold Part52PrimeSieveError.scaledBudget at B
  have factor : 0 < Real.exp 3 * ((T:ℝ)+1)^2 := by positivity
  have H' : q^T*(T:ℝ)*(Part52PrimeAverage.rate K T)^a+
      ((a:ℝ)+1)^4*q^(a-T)+q^T*Part52PrimeAverage.sqrtCost K a  ≤ 
      ((T:ℝ)+((a:ℝ)+1)^4+a)*q^(a-T) := by
    apply le_of_mul_le_mul_left _ factor
    simpa only [mul_assoc] using B
  have H'' : (∑ i,w i*f i)  ≤  ((T:ℝ)+((a:ℝ)+1)^4+a)*q^(a-T) := by
    have comp : (∑ i,w i*f i) ≤ ∑ i,w i*((a:ℝ)*f i) := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right a1 (norm_nonneg _)
    exact comp.trans (H.trans H')
  have product (i : SquarefreeRows K D) :
      w i * (f i * ‖primeLayer b (R i).2‖ * ‖primeLayer c (R i).2‖)  ≤ 
      w i*f i*(q^b*q^c) := by
    rw [mul_assoc (f i),←mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul (primeLayer_le_pow bp _) (primeLayer_le_pow cp _) (norm_nonneg _) (by positivity)
  calc _  ≤  ∑ i,w i*f i*(q^b*q^c) := sum_le_sum fun i _=>product i
    _ = (∑ i,w i*f i)*(q^b*q^c) := by rw [sum_mul]
    _  ≤  (((T:ℝ)+((a:ℝ)+1)^4+a)*q^(a-T))*(q^b*q^c) := mul_le_mul_of_nonneg_right H'' (by positivity)
    _ = _ := by rw [mul_assoc,←pow_add,←pow_add,show a-T+(b+c)=a+b+c-T by omega]

/-- All omitted-prime terms on low conductor rows are small already by
the trivial prime cardinality bound; only the true cubic term needs
the elementary root gap. -/
theorem low_conductor_switch_budget [CharP K 2] {D T a b c z n : ℕ}
    (Dp : 0<D) (DT : D ≤ T) (T2 : 2 ≤ T) (room : 6*T ≤ a)
    (cube : T^3 ≤ a) (logsize : 224*Real.log (qK K:ℝ) ≤ (T:ℝ))
    (hn : a+b+c=n) (ha : z ≤ a) (hb : z ≤ b) (hc : z ≤ c)
    (hz : 2*T ≤ z) {r : ℝ} (hr : 0 ≤ r) :
    (∑ i : SquarefreeRows K D, (residueUnitCount (squarefreeRow i).1:ℝ)⁻¹ *
      cutoffBudget r ‖primeLayer a (squarefreeRow i).2‖ ‖primeLayer b (squarefreeRow i).2‖
        ‖primeLayer c (squarefreeRow i).2‖)  ≤ 
      ((T:ℝ)+((a:ℝ)+1)^4+a+3*r+3*r^2+r^3)*(qK K:ℝ)^(n-T) := by
  let R := squarefreeRow (K:=K) (r:=D)
  let w (i : SquarefreeRows K D) := (residueUnitCount (R i).1:ℝ)⁻¹
  let N (j : ℕ) (i : SquarefreeRows K D) := ‖primeLayer j (R i).2‖
  let q : ℝ := qK K
  have q1 : 1 ≤ q := by dsimp [q]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card K)
  have cnt : (∑ i,w i) ≤ q^D := primitive_weight_cap D
  have pair {s t : ℕ} (p : 0<s) (q' : 0<t) (h : D+s+t ≤ n-T) :
      (∑ i,w i*(N s i*N t i))  ≤  q^(n-T) := by
    calc _  ≤  ∑ i,w i*q^(s+t) := by
           apply sum_le_sum
           intro i _
           rw [pow_add]
           exact mul_le_mul_of_nonneg_left
             (mul_le_mul (primeLayer_le_pow p _) (primeLayer_le_pow q' _) (norm_nonneg _) (by positivity)) (by positivity)
      _  ≤  q^(D+s+t) := by
        rw [←sum_mul,show D+s+t=D+(s+t) by omega,pow_add q D]
        exact mul_le_mul_of_nonneg_right cnt (by positivity)
      _  ≤  _ := pow_le_pow_right₀ q1 h
  have single {s : ℕ} (p : 0<s) (h : D+s ≤ n-T) :
      (∑ i,w i*N s i)  ≤  q^(n-T) := by
    calc _  ≤  ∑ i,w i*q^s := sum_le_sum fun i _=>
          mul_le_mul_of_nonneg_left (primeLayer_le_pow p _) (by positivity)
      _  ≤  q^(D+s) := by rw [←sum_mul,pow_add]; exact mul_le_mul_of_nonneg_right cnt (by positivity)
      _  ≤  _ := pow_le_pow_right₀ q1 h
  have B₀ := cnt.trans (pow_le_pow_right₀ q1 (show D ≤ n-T by omega))
  have B₃ := low_primitive_triple (K:=K) Dp DT T2 room cube logsize (show 0<b by omega) (show 0<c by omega)
  rw [hn] at B₃
  change (∑ i,w i*cutoffBudget r (N a i) (N b i) (N c i)) ≤ _
  rw [show (∑ i,w i*cutoffBudget r (N a i) (N b i) (N c i)) =
    (∑ i,w i*(N a i*N b i*N c i)) +
    r*((∑ i,w i*(N a i*N b i))+(∑ i,w i*(N a i*N c i))+(∑ i,w i*(N b i*N c i))) +
    r^2*((∑ i,w i*N a i)+(∑ i,w i*N b i)+(∑ i,w i*N c i)) + r^3*(∑ i,w i) by
      simp only [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [cutoffBudget_expand]
      ring]
  have P₂ := mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (pair (s:=a) (t:=b) (by omega) (by omega) (by omega))
      (pair (s:=a) (t:=c) (by omega) (by omega) (by omega)))
    (pair (s:=b) (t:=c) (by omega) (by omega) (by omega))) hr
  have P₁ := mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (single (s:=a) (by omega) (by omega)) (single (s:=b) (by omega) (by omega)))
    (single (s:=c) (by omega) (by omega))) (pow_nonneg hr 2)
  have P₀ := mul_le_mul_of_nonneg_left B₀ (pow_nonneg hr 3)
  linarith only [B₃,P₂,P₁,P₀]

/-- Per-modulus difference between the restricted principal row and the
unrestricted product. No wild characteristic-two arithmetic enters. -/
theorem principal_cutoff_loss [CharP K 2] {m : K[X]} (hm : m.Monic)
    {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    ‖((Iq K a:ℂ)*Iq K b*Iq K c) -
      ((unitPrimeCount a m:ℂ)*unitPrimeCount b m*unitPrimeCount c m)‖  ≤ 
      (m.natDegree:ℝ)*((qK K:ℝ)^(a+b)+(qK K:ℝ)^(a+c)+(qK K:ℝ)^(b+c)) := by
  let q : ℝ := qK K
  have om (j : ℕ) : (Iq K j:ℝ)-(unitPrimeCount j m:ℝ)  ≤  (m.natDegree:ℝ) := by
    have he : ((monicIrredFinsetK K j).filter (fun P=>¬IsCoprime P m)) =
          ((monicIrredFinsetK K j).filter (fun P=>P∣m)) := by
      ext P
      simp only [mem_filter]
      constructor
      · rintro ⟨hP,cP⟩
        have hp := (mem_monicIrredFinsetK_iff.mp hP).2.1
        exact ⟨hP, by by_contra hp'; exact cP (hp.coprime_iff_not_dvd.mpr hp')⟩
      · rintro ⟨hP,dp⟩
        have hp := (mem_monicIrredFinsetK_iff.mp hP).2.1
        exact ⟨hP,fun r => (hp.coprime_iff_not_dvd.mp r) dp⟩
    have eq : unitPrimeCount j m + ((monicIrredFinsetK K j).filter (fun P=>P∣m)).card=Iq K j := by
      rw [←he]
      exact card_filter_add_card_filter_not _
    have H := omitted_primes_card hm j
    have eq' : (unitPrimeCount j m:ℝ)+(((monicIrredFinsetK K j).filter (fun P=>P∣m)).card:ℝ)=Iq K j := by exact_mod_cast eq
    have H' : (((monicIrredFinsetK K j).filter (fun P=>P∣m)).card:ℝ) ≤ m.natDegree := by exact_mod_cast H
    linarith
  have cut (j : ℕ) : unitPrimeCount j m  ≤  Iq K j :=
    card_le_card (filter_subset _ _)
  have caps (j : ℕ) (hj : 0<j) : (Iq K j:ℝ) ≤ q^j := by
    dsimp [q]
    exact_mod_cast (Nat.le_mul_of_pos_left (Iq K j) hj).trans (Iq_upper_bound (K:=K) hj)
  let A : ℝ := Iq K a
  let B : ℝ := Iq K b
  let C : ℝ := Iq K c
  let x : ℝ := unitPrimeCount a m
  let y : ℝ := unitPrimeCount b m
  let z : ℝ := unitPrimeCount c m
  have xa : x ≤ A := by dsimp [x,A]; exact_mod_cast cut a
  have yb : y ≤ B := by dsimp [y,B]; exact_mod_cast cut b
  have zc : z ≤ C := by dsimp [z,C]; exact_mod_cast cut c
  have eq : ((Iq K a:ℂ)*Iq K b*Iq K c)-((unitPrimeCount a m:ℂ)*unitPrimeCount b m*unitPrimeCount c m) =
      ((A*B*C-x*y*z:ℝ):ℂ) := by simp [A,B,C,x,y,z]
  rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  · rw [show A*B*C-x*y*z=(A-x)*B*C + x*(B-y)*C + x*y*(C-z) by ring]
    rw [pow_add,pow_add,pow_add,mul_add,mul_add]
    have b1 : (A-x)*B*C  ≤  (m.natDegree:ℝ)*(q^b*q^c) := by
      rw [←mul_assoc]; apply mul_le_mul (mul_le_mul (om a) (caps b hb) (by positivity) (by positivity)) (caps c hc) (by positivity) (by positivity)
    have b2 : x*(B-y)*C  ≤  (m.natDegree:ℝ)*(q^a*q^c) := by
      rw [mul_comm x (B-y),←mul_assoc]
      exact mul_le_mul (mul_le_mul (om b) (xa.trans (caps a ha)) (by positivity) (by positivity))
        (caps c hc) (by positivity) (by positivity)
    have b3 : x*y*(C-z)  ≤  (m.natDegree:ℝ)*(q^a*q^b) := by
      rw [mul_comm]
      exact mul_le_mul (om c) (mul_le_mul (xa.trans (caps a ha)) (yb.trans (caps b hb)) (by positivity) (by positivity)) (by positivity) (by positivity)
    linarith only [b1,b2,b3]
  · exact sub_nonneg.mpr (mul_le_mul (mul_le_mul xa yb (by positivity) (by positivity)) zc (by positivity) (by positivity))

/-- Uniform all-conductor budget with the actual switched half-level. -/
theorem all_conductor_switch_budget [CharP K 2] {D T a b c z n : ℕ}
    (Dp : 0<D) (T2 : 2 ≤ T) (room : 6*T ≤ a)
    (cube : T^3 ≤ a) (logsize : 224*Real.log (qK K:ℝ) ≤ (T:ℝ))
    (hn : a+b+c=n) (ha : z ≤ a) (hb : z ≤ b) (hc : z ≤ c)
    (hz : 2*T ≤ z) (step : 100000*T ≤ n)
    (lev : 100000*D ≤ 49999*n) {r : ℝ} (hr : 0 ≤ r) :
    (∑ i : SquarefreeRows K D, (residueUnitCount (squarefreeRow i).1:ℝ)⁻¹ *
      cutoffBudget r ‖primeLayer a (squarefreeRow i).2‖ ‖primeLayer b (squarefreeRow i).2‖
        ‖primeLayer c (squarefreeRow i).2‖)  ≤ 
      ((T:ℝ)+((a:ℝ)+1)^4+a+2+3*r+3*r^2+r^3)*(qK K:ℝ)^(n-T) := by
  by_cases H : D ≤ T
  · apply (low_conductor_switch_budget Dp H T2 room cube logsize hn ha hb hc hz hr).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  · have ep := halflevel_exponents hn ha hb hc lev (Nat.cast_nonneg (α:=ℝ) T)
      (by exact_mod_cast hz) (by exact_mod_cast (by omega : T ≤ D)) (by exact_mod_cast step)
    obtain ⟨h₃,hab,hac,hbc,e₁,e₂,e₃⟩ := ep
    apply (conductor_row_budget D a b c r hr _ _ _ h₃ hab hac hbc e₁ e₂ e₃).trans
    have BD : D ≤ n-T := by omega
    have q1 : (1:ℝ)  ≤  qK K := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card K)
    have pc := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1 BD) (pow_nonneg hr 3)
    rw [←Nat.cast_sub (by omega : T ≤ n),Real.rpow_natCast]
    have X : 0  ≤  ((T:ℝ)+((a:ℝ)+1)^4+a)*(qK K:ℝ)^(n-T) := by positivity
    nlinarith only [pc,X]

def switchedDiscrepancy (a b c : ℕ) (M h : K[X]) : ℝ :=
  ‖(switchedCount a b c M h:ℂ)-((Iq K a:ℂ)*Iq K b*Iq K c)/(residueUnitCount M:ℂ)‖

/-- At a fixed modulus the unrestricted principal mass can replace the
exact restricted principal row, at the cost of the actual deleted
prime factors. -/
theorem switched_full_discrepancy_le [CharP K 2] {k : ℕ} (m : SquarefreeModuli K k)
    {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : K[X]) (hh : IsCoprime h m.1.1) :
    switchedDiscrepancy a b c m.1.1 h  ≤ 
      (residueUnitCount m.1.1:ℝ)⁻¹ *
      (∑ χ : {χ : MulChar (AdjoinRoot m.1.1) ℂ // χ ≠ 1},
        ‖(∑ P∈monicIrredFinsetK K a, χ.1 (AdjoinRoot.mk m.1.1 P)) *
          (∑ P∈monicIrredFinsetK K b, χ.1 (AdjoinRoot.mk m.1.1 P)) *
          (∑ P∈monicIrredFinsetK K c, χ.1 (AdjoinRoot.mk m.1.1 P))‖) +
      (residueUnitCount m.1.1:ℝ)⁻¹ * (k*((qK K:ℝ)^(a+b)+(qK K:ℝ)^(a+c)+(qK K:ℝ)^(b+c))) := by
  unfold switchedDiscrepancy
  let u : ℂ := (unitPrimeCount a m.1.1:ℂ)*unitPrimeCount b m.1.1*unitPrimeCount c m.1.1
  let v : ℂ := (Iq K a:ℂ)*Iq K b*Iq K c
  let N : ℂ := switchedCount a b c m.1.1 h
  let φ : ℂ := residueUnitCount m.1.1
  change ‖N-v/φ‖  ≤  _
  rw [show N-v/φ=(N-u/φ)-(v-u)/φ by rw [sub_div]; ring]
  apply (norm_sub_le _ _).trans
  apply add_le_add (switched_discrepancy_le m a b c h hh)
  rw [norm_div,show ‖φ‖=(residueUnitCount m.1.1:ℝ) from Complex.norm_natCast _,
      div_eq_mul_inv,mul_comm _ ((residueUnitCount m.1.1:ℝ)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have H := principal_cutoff_loss m.1.2.1 ha hb hc
  rw [m.1.2.2] at H
  exact H

/-- Summed max-residue discrepancy for the actual ordered triple at the
exact rational level 49999/100000, for any independent choices of reduced
residues. The auxiliary cube-root split can be taken with T³ ≤ z. -/
theorem switched_bv_49999_bound [CharP K 2] {R T a b c z n : ℕ}
    (T2 : 2 ≤ T) (room : 6*T ≤ a) (cube : T^3 ≤ a)
    (logsize : 224*Real.log (qK K:ℝ) ≤ (T:ℝ))
    (hn : a+b+c=n) (ha : z ≤ a) (hb : z ≤ b) (hc : z ≤ c)
    (hz : 2*T ≤ z) (step : 100000*T ≤ n)
    (lev : 100000*R ≤ 49999*n)
    (h : ∀ k : Fin (R+1), SquarefreeModuli K k.val → K[X])
    (hr : ∀ k m, IsCoprime (h k m) m.1.1) :
    (∑ k : Fin (R+1), ∑ m : SquarefreeModuli K k.val,
      switchedDiscrepancy a b c m.1.1 (h k m))  ≤ 
    Real.exp 3 * ((R:ℝ)+1)^2 *
      ((T:ℝ)+((a:ℝ)+1)^4+a+2+6*(R:ℝ)+3*(R:ℝ)^2+(R:ℝ)^3) *
      (qK K:ℝ)^(n-T) := by
  let q : ℝ := qK K
  let L : ℝ := (T:ℝ)+((a:ℝ)+1)^4+a+2+3*(R:ℝ)+3*(R:ℝ)^2+(R:ℝ)^3
  let B : ℝ := L*q^(n-T)
  have q1 : 1 ≤ q := by dsimp [q]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card K)
  have B0 : 0 ≤ B := by unfold B L; positivity
  have caps : q^(a+b)+q^(a+c)+q^(b+c) ≤ 3*q^(n-T) := by
    have ab := pow_le_pow_right₀ q1 (show a+b ≤ n-T by omega)
    have ac := pow_le_pow_right₀ q1 (show a+c ≤ n-T by omega)
    have bc := pow_le_pow_right₀ q1 (show b+c ≤ n-T by omega)
    linarith
  have row (k : Fin (R+1)) :
      (∑ m : SquarefreeModuli K k.val, switchedDiscrepancy a b c m.1.1 (h k m))  ≤ 
        Real.exp 3 * (((R:ℝ)+1)*B + 3*(R:ℝ)*q^(n-T)) := by
    have kr : k.val ≤ R := by omega
    have kr' : (k.val:ℝ) ≤ R := by exact_mod_cast kr
    have cofac := switched_degree_regroup (K:=K) k.val a b c kr'
    have pieces : (∑ i∈(univ : Finset (ConductorRows K k.val)).filter (fun i => 0 < (i.1 : ℕ)),
            (residueUnitCount (conductor i):ℝ)⁻¹ * rowBudget (R:ℝ) a b c i)  ≤  ((R:ℝ)+1)*B := by
      rw [sum_filter,Fintype.sum_sigma]
      calc
        _  ≤  ∑ _j : Fin (k.val+1), B := by
          apply sum_le_sum
          intro j _
          by_cases jp : 0<j.val
          · simp only [jp,ite_true,conductor,rowBudget,primeNorm,inducingValue]
            exact all_conductor_switch_budget jp T2 room cube logsize hn ha hb hc hz step
              (by have v := j.isLt; omega) (by positivity)
          · simp [jp,B0]
        _  ≤  _ := by
          rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
          exact mul_le_mul_of_nonneg_right (add_le_add kr' (le_refl (1:ℝ))) B0
    have recip : (∑ m : SquarefreeModuli K k.val,(residueUnitCount m.1.1:ℝ)⁻¹)  ≤  Real.exp 3 := by
      let f : SquarefreeModuli K k.val → MonicDegK K k.val := Subtype.val
      have e : (∑ m : SquarefreeModuli K k.val,(residueUnitCount m.1.1:ℝ)⁻¹) =
          ∑ t∈univ.image f,(residueUnitCount t.1:ℝ)⁻¹ :=
        by rw [sum_image (show Function.Injective f from Subtype.val_injective).injOn]
      rw [e]
      exact Part48e.restricted_totient_layer _ _
    have kin : (k.val:ℝ)*(q^(a+b)+q^(a+c)+q^(b+c))  ≤  3*(R:ℝ)*q^(n-T) := by
      have I := mul_le_mul kr' caps (by positivity : 0 ≤ q^(a+b)+q^(a+c)+q^(b+c)) (by positivity : 0 ≤ (R:ℝ))
      linarith
    have corr : (∑ m : SquarefreeModuli K k.val,(residueUnitCount m.1.1:ℝ)⁻¹ *
        ((k.val:ℝ)*(q^(a+b)+q^(a+c)+q^(b+c))))  ≤  Real.exp 3 * (3*(R:ℝ)*q^(n-T)) := by
      rw [←sum_mul]
      exact mul_le_mul recip kin (by positivity) (Real.exp_pos _).le
    apply (sum_le_sum (fun m _=>switched_full_discrepancy_le m (by omega) (by omega)
      (by omega) (h k m) (hr k m))).trans
    rw [sum_add_distrib]
    calc _  ≤  Real.exp 3*(((R:ℝ)+1)*B) + Real.exp 3*(3*(R:ℝ)*q^(n-T)) :=
          add_le_add (cofac.trans (mul_le_mul_of_nonneg_left pieces (Real.exp_pos _).le)) corr
      _ = _ := by ring
  apply (sum_le_sum (fun k _=>row k)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have H : 0 ≤ Real.exp 3*((R:ℝ)+1)*(3*(R:ℝ)^2*q^(n-T)) := by positivity
  dsimp [B,L,q] at H ⊢
  nlinarith only [H]

open Filter
open scoped Topology

/-- Analytic asymptotic form of the actual switched BV theorem. The
explicit budget beats all inverse powers for linear prime layers.
The mild eventual constraints on T=cubeCut(a) are only degree
arithmetic, not circulation or an unproved distribution input. -/
theorem switched_bv_49999 [CharP K 2] (A : ℕ) (R a b c z : ℕ→ℕ)
    (degree : ∀ᶠ n in atTop, a n+b n+c n=n)
    (linear : ∀ᶠ n in atTop, n ≤ 20*z n)
    (layers : ∀ᶠ n in atTop, z n ≤ a n ∧ z n ≤ b n ∧ z n ≤ c n)
    (lev : ∀ᶠ n in atTop,100000*R n ≤ 49999*n)
    (h : ∀ n : ℕ, ∀ k : Fin (R n+1), SquarefreeModuli K k.val → K[X])
    (hr : ∀ n k m,IsCoprime (h n k m) m.1.1) :
    Tendsto (fun n : ℕ => ((∑ k : Fin (R n+1), ∑ m : SquarefreeModuli K k.val,
      switchedDiscrepancy (a n) (b n) (c n) m.1.1 (h n k m)) /
      (qK K:ℝ)^n)*(n:ℝ)^A) atTop (𝓝 0) := by
  let q : ℝ := qK K
  have q1 : 1<q := by
    dsimp [q]
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card K)
  have qp : 0<q := zero_lt_one.trans q1
  let T (n : ℕ) := Part52PrimeBudget.cubeCut (a n)
  have az : Tendsto a atTop atTop := by
    refine tendsto_atTop.mpr (fun d=>?_ )
    filter_upwards [linear,layers,eventually_ge_atTop (20*d)] with n H L nn
    omega
  have Tc : Tendsto T atTop atTop := by
    have base : Tendsto Part52PrimeBudget.cubeCut atTop atTop := by
      unfold Part52PrimeBudget.cubeCut
      exact (tendsto_nat_floor_atTop (α:=ℝ)).comp
         ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop)
    exact base.comp az
  have Tr : Tendsto (fun n : ℕ => (T n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Tc
  have Tp : Tendsto (fun n : ℕ => (T n:ℝ)+1) atTop atTop := by
    refine tendsto_atTop.mpr (fun x=>?_ )
    filter_upwards [Tr.eventually_ge_atTop x] with n hn
    linarith
  let B := 3*(A+6)
  let C : ℝ := (18*Real.exp 3)*(21:ℝ)^(A+6)
  let g (n : ℕ) : ℝ :=
    C*q*((T n:ℝ)+1)^B*Real.exp (-Real.log q*((T n:ℝ)+1))
  have hg : Tendsto g atTop (𝓝 0) := by
    have ee := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (B:ℝ) (Real.log q)
        (Real.log_pos q1)).comp Tp).const_mul (C*q)
    simpa only [g, Function.comp_apply, Real.rpow_natCast, mul_zero,mul_assoc] using ee
  apply squeeze_zero' (Eventually.of_forall fun n => by
    apply mul_nonneg _ (by positivity)
    apply div_nonneg _ (by positivity)
    exact sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>norm_nonneg _))) _ hg
  filter_upwards [degree,linear,layers,lev,Tc.eventually_ge_atTop 500,
    Tr.eventually_ge_atTop (224*Real.log q)] with n dn lin la lv t5 lg
  obtain ⟨za,zb,zc⟩ := la
  have cubes := Part52PrimeBudget.cubeCut_cubes (a n)
  change T n^3 ≤ a n ∧ a n+1 ≤ (T n+1)^3 at cubes
  have small : 100000*(T n) ≤ a n := by
    have e : 100000 ≤ (T n)^2 := by nlinarith
    exact (by simpa only [pow_succ, Nat.mul_comm 100000] using Nat.mul_le_mul_right (T n) e :
      100000*T n ≤ T n^3).trans cubes.1
  have tn : T n ≤ n := by omega
  have bound := switched_bv_49999_bound (K:=K) (show 2 ≤ T n by omega)
    (room:=show 6*T n ≤ a n by omega) cubes.1 lg dn za zb zc
    (by omega : 2*T n ≤ z n) (by omega : 100000*T n ≤ n) lv (h n) (hr n)
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right bound (by positivity)) (by positivity)).trans
  let P : ℝ := (T n:ℝ)+((a n:ℝ)+1)^4+(a n:ℝ)+2+6*(R n:ℝ)+3*(R n:ℝ)^2+(R n:ℝ)^3
  change Real.exp 3*((R n:ℝ)+1)^2*P*q^(n-T n)/q^n*(n:ℝ)^A ≤ g n
  have qshift : q^(n-T n)/q^n = (q^T n)⁻¹ := by
    have eq : q^n=q^(n-T n)*q^T n := by rw [←pow_add,Nat.sub_add_cancel tn]
    rw [eq]
    field_simp [pow_ne_zero _ qp.ne']
  rw [mul_div_assoc,qshift]
  have nR : (R n:ℝ) ≤ n := by exact_mod_cast (by omega : R n ≤ n)
  have nT : (T n:ℝ) ≤ n := by exact_mod_cast tn
  have na : (a n:ℝ) ≤ n := by exact_mod_cast (by omega : a n ≤ n)
  have n1 : (1:ℝ) ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have N : (n:ℝ) ≤ ((n:ℝ)+1)^4 :=
    (le_add_of_nonneg_right zero_le_one).trans (by simpa only [pow_one] using
      (pow_le_pow_right₀ n1 (by decide : 1 ≤ 4)))
  have N2 : ((n:ℝ)+1)^2 ≤ ((n:ℝ)+1)^4 := pow_le_pow_right₀ n1 (by decide)
  have N3 : ((n:ℝ)+1)^3 ≤ ((n:ℝ)+1)^4 := pow_le_pow_right₀ n1 (by decide)
  have c4 : (1:ℝ) ≤ ((n:ℝ)+1)^4 := one_le_pow₀ n1
  have H4 : P ≤ 18*((n:ℝ)+1)^4 := by
    unfold P
    have pa := pow_le_pow_left₀ (show (0:ℝ) ≤ (a n:ℝ)+1 by positivity) (by linarith : (a n:ℝ)+1 ≤ (n:ℝ)+1) 4
    have pr2 := (pow_le_pow_left₀ (Nat.cast_nonneg (R n)) (show (R n:ℝ) ≤ (n:ℝ)+1 by linarith) 2).trans N2
    have pr3 := (pow_le_pow_left₀ (Nat.cast_nonneg (R n)) (show (R n:ℝ) ≤ (n:ℝ)+1 by linarith) 3).trans N3
    linarith only [nT,nR,na,N,c4,pa,pr2,pr3]
  have zN : (n:ℝ)+1  ≤  21*((T n:ℝ)+1)^3 := by
    have H : n+1 ≤ 21*(T n+1)^3 := by omega
    exact_mod_cast H
  have eq : q*Real.exp (-Real.log q*((T n:ℝ)+1))=(q^T n)⁻¹ := by
    rw [show -Real.log q*((T n:ℝ)+1) =
      -((T n:ℝ)*Real.log q)+(-Real.log q) by ring]
    simp only [Real.exp_add,Real.exp_neg,Real.exp_nat_mul,Real.exp_log qp]
    field_simp [qp.ne']
  calc _  ≤  Real.exp 3*((n:ℝ)+1)^2*(18*((n:ℝ)+1)^4)*(q^T n)⁻¹*
           ((n:ℝ)+1)^A := by
           gcongr
           linarith
    _ = (18*Real.exp 3)*((n:ℝ)+1)^(A+6)*(q^T n)⁻¹ := by
          rw [show A+6=2+4+A by omega,pow_add,pow_add]
          ring
    _  ≤  (18*Real.exp 3)*(21*((T n:ℝ)+1)^3)^(A+6)*(q^T n)⁻¹ := by gcongr
    _ = _ := by
          rw [mul_pow,←pow_mul,←eq]
          unfold g B C
          ring

end
end SuperPolyChar2.Part55SwitchArithmetic
#print axioms SuperPolyChar2.Part55SwitchArithmetic.primitive_triple
#print axioms SuperPolyChar2.Part55SwitchArithmetic.primitive_triple_saving

#print axioms SuperPolyChar2.Part55SwitchArithmetic.primitive_pair
#print axioms SuperPolyChar2.Part55SwitchArithmetic.primitive_single
#print axioms SuperPolyChar2.Part55SwitchArithmetic.imprimitive_prime_error

#print axioms SuperPolyChar2.Part55SwitchArithmetic.switched_modulus_regroup

#print axioms SuperPolyChar2.Part55SwitchArithmetic.switched_discrepancy_le
#print axioms SuperPolyChar2.Part55SwitchArithmetic.switched_degree_regroup

#print axioms SuperPolyChar2.Part55SwitchArithmetic.conductor_row_budget
#print axioms SuperPolyChar2.Part55SwitchArithmetic.halflevel_exponents

#print axioms SuperPolyChar2.Part55SwitchArithmetic.low_conductor_switch_budget

#print axioms SuperPolyChar2.Part55SwitchArithmetic.principal_cutoff_loss

#print axioms SuperPolyChar2.Part55SwitchArithmetic.all_conductor_switch_budget
#print axioms SuperPolyChar2.Part55SwitchArithmetic.switched_full_discrepancy_le

#print axioms SuperPolyChar2.Part55SwitchArithmetic.switched_bv_49999_bound

#print axioms SuperPolyChar2.Part55SwitchArithmetic.switched_bv_49999
