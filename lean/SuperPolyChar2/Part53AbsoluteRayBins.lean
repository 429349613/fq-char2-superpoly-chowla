import SuperPolyChar2.Part53AbsoluteBins
import SuperPolyChar2.Part52ConductorCRT

/-! # The absolute principal main term in reduced ray boxes -/
namespace SuperPolyChar2.Part53AbsoluteRayBins
open Polynomial Finset
open scoped Classical BigOperators

section Count

variable {I : Type*} [Fintype I]
variable (F : I → Type*) [∀ i, Field (F i)] [∀ i, Fintype (F i)]

/-- The pair of permitted residue conditions factors over every CRT
component. The top digits are unrestricted in the principal main term. -/
theorem split_count (k : ℕ) (K : Type*) [Fintype K] (h : ∀ i, F i) :
    (univ.filter (fun a : (∀ i, F i) × (Fin k → K) =>
      ∀ i, a.1 i ≠ 0 ∧ a.1 i + h i ≠ 0)).card =
        (Fintype.card K)^k *
          ∏ i, (Fintype.card (F i) - if h i = 0 then 1 else 2) := by
  classical
  let T (i : I) := {x : F i // x ≠ 0 ∧ x + h i ≠ 0}
  let e : {a : (∀ i, F i) × (Fin k → K) //
                 ∀ i, a.1 i ≠ 0 ∧ a.1 i + h i ≠ 0} ≃
      (Fin k → K) × (∀ i, T i) :=
    ⟨fun a => (a.1.2, fun i => ⟨a.1.1 i, a.2 i⟩),
     fun a => ⟨(fun i => (a.2 i).1,a.1),fun i => (a.2 i).2⟩,
     by intro a; cases a; rfl,
     by intro a; cases a; rfl⟩
  have hs := Fintype.card_congr e
  have hc (i : I) : Fintype.card (T i) =
      Fintype.card (F i) - if h i = 0 then 1 else 2 := by
    rw [Fintype.card_subtype]
    exact Part53AbsoluteBins.local_units_pair_count (h i)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_pi] at hs
  simp_rw [hc] at hs
  simpa only [Fintype.card_subtype] using hs

end Count

section CRT

variable {K I : Type*} [Field K] [Fintype I]

/-- The finite coordinate of a reduced ray class is the actual
coprime-polynomial CRT, not an abstract equicardinality assertion. -/
noncomputable def crtProduct (p : I → K[X])
    (cop : Pairwise (Function.onFun IsCoprime p)) :
    AdjoinRoot (∏ i, p i) ≃+* (∀ i, AdjoinRoot (p i)) := by
  classical
  let J (i : I) : Ideal K[X] := Ideal.span {p i}
  have hc : Pairwise (Function.onFun IsCoprime J) :=
    fun i j hij => (Ideal.isCoprime_span_singleton_iff _ _).mpr (cop hij)
  have hspan (s : Finset I) : Ideal.span {(∏ i ∈ s, p i)} =
      ∏ i ∈ s, J i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi, prod_insert hi, ← Ideal.span_singleton_mul_span_singleton, ih]
  have he : Ideal.span {(∏ i, p i)} = ⨅ i, J i := by
    rw [hspan, Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · simp
    · exact fun _ _ _ _ hij => hc hij
  exact (Ideal.quotEquivOfEq he).trans (Ideal.quotientInfRingEquivPiQuotient J hc)


@[simp] theorem crtProduct_mk (p : I → K[X])
    (cop : Pairwise (Function.onFun IsCoprime p)) (x : K[X]) (i : I) :
    crtProduct p cop (AdjoinRoot.mk (∏ i, p i) x) i = AdjoinRoot.mk (p i) x := rfl

/-- Exact number of actual reduced residue/top digit pairs, not just
of an abstract product model. -/
theorem actual_count [Fintype K] (p : I → K[X])
    (cop : Pairwise (Function.onFun IsCoprime p))
    [∀ i, Fact (Irreducible (p i))] [Fintype (AdjoinRoot (∏ i, p i))]
    [∀ i, Fintype (AdjoinRoot (p i))] (k : ℕ) (h : AdjoinRoot (∏ i, p i)) :
    (univ.filter (fun a : AdjoinRoot (∏ i, p i) × (Fin k → K) =>
      IsUnit a.1 ∧ IsUnit (a.1+h))).card =
      (Fintype.card K)^k *
        ∏ i, (Fintype.card (AdjoinRoot (p i)) -
          if crtProduct p cop h i = 0 then 1 else 2) := by
  classical
  let e := crtProduct p cop
  have prop (a : AdjoinRoot (∏ i, p i)) :
      (IsUnit a ∧ IsUnit (a+h)) ↔
      ∀ i, e a i ≠ 0 ∧ e a i + e h i ≠ 0 := by
    have isU (x : AdjoinRoot (∏ i, p i)) : IsUnit x ↔ IsUnit (e x) := by
      constructor
      · exact fun hx => hx.map e.toRingHom
      · intro hx
        simpa using hx.map e.symm.toRingHom
    rw [isU a, isU (a+h), Pi.isUnit_iff, Pi.isUnit_iff, map_add]
    simp only [isUnit_iff_ne_zero, Pi.add_apply, forall_and]
  let E : {a : AdjoinRoot (∏ i, p i) × (Fin k → K) // IsUnit a.1 ∧ IsUnit (a.1+h)} ≃
      {a : (∀ i, AdjoinRoot (p i)) × (Fin k → K) //
        ∀ i, a.1 i ≠ 0 ∧ a.1 i + e h i ≠ 0} :=
    ((e.toEquiv.prodCongr (Equiv.refl _))).subtypeEquiv (fun a => prop a.1)
  have hc := Fintype.card_congr E
  simp only [Fintype.card_subtype] at hc
  rw [hc]
  exact split_count (fun i => AdjoinRoot (p i)) k K (e h)


/-- Principal box convolution with arbitrary real class scales.
These inputs are main-term templates, not estimates for the prime or
rough class masses themselves. -/
theorem actual_principal_convolution [Fintype K] (p : I → K[X])
    (cop : Pairwise (Function.onFun IsCoprime p))
    [∀ i, Fact (Irreducible (p i))] [Fintype (AdjoinRoot (∏ i, p i))]
    [∀ i, Fintype (AdjoinRoot (p i))] (k : ℕ) (h : AdjoinRoot (∏ i, p i))
    (U V : ℝ) :
    (∑ a : AdjoinRoot (∏ i, p i) × (Fin k → K),
      (if IsUnit a.1 then U else 0) * (if IsUnit (a.1+h) then V else 0)) =
      (((Fintype.card K)^k *
        ∏ i, (Fintype.card (AdjoinRoot (p i)) -
          if crtProduct p cop h i = 0 then 1 else 2) : ℕ) : ℝ) * (U*V) := by
  classical
  simp_rw [show ∀ a : AdjoinRoot (∏ i, p i) × (Fin k → K),
      (if IsUnit a.1 then U else 0) * (if IsUnit (a.1+h) then V else 0) =
      if IsUnit a.1 ∧ IsUnit (a.1+h) then U*V else 0 by
    intro a
    by_cases h₁ : IsUnit a.1 <;> by_cases h₂ : IsUnit (a.1+h) <;> simp [h₁,h₂]]
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, actual_count p cop k h]

end CRT

section Singular

/-- Real normalized local singular factor. -/
noncomputable def singular (s : ℝ) (zeroShift : Bool) : ℝ :=
  s * (s - if zeroShift then 1 else 2) / (s-1)^2

/-- The bad factor at a nonzero shift is already quadratic in the
inverse size, while a zero-shift factor can only increase the product. -/
theorem singular_ge_one_sub (s : ℝ) (hs : 1 < s) (z : Bool) :
    1 - 1/(s-1)^2 ≤ singular s z := by
  unfold singular
  have hp : 0 < (s-1)^2 := by positivity
  rw [le_div_iff₀ hp]
  have hf : (1-1/(s-1)^2)*(s-1)^2 = (s-1)^2-1 := by
    field_simp
  rw [hf]
  cases z <;> simp <;> nlinarith

/-- A finite sum of the quadratic local losses directly controls the
full singular product. The hypotheses are purely finite. -/
theorem prod_one_sub_ge {I : Type*} (S : Finset I) (x : I → ℝ)
    (h0 : ∀ i ∈ S, 0 ≤ x i) (h1 : ∀ i ∈ S, x i ≤ 1) :
    1 - ∑ i ∈ S, x i ≤ ∏ i ∈ S, (1-x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hx0 := h0 a (mem_insert_self a S)
    have hx1 := h1 a (mem_insert_self a S)
    have hs0 : 0 ≤ ∑ i ∈ S, x i :=
      sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    have hih := ih (fun i hi => h0 i (mem_insert_of_mem hi))
      (fun i hi => h1 i (mem_insert_of_mem hi))
    rw [sum_insert ha, prod_insert ha]
    exact (by nlinarith [mul_nonneg hx0 hs0] :
      1 - (x a + ∑ i ∈ S, x i) ≤ (1-x a)*(1-∑ i ∈ S, x i)).trans
      (mul_le_mul_of_nonneg_left hih (sub_nonneg.mpr hx1))


/-- The sharp local loss can be inserted directly in a deterministic
finite uniform lower bound. Zero shifts contribute no negative loss. -/
theorem prod_singular_ge {I : Type*} (S : Finset I) (size : I → ℝ)
    (zeroShift : I → Bool) (hsize : ∀ i ∈ S, 2 ≤ size i) :
    1 - (∑ i ∈ S, if zeroShift i then 0 else 1/(size i-1)^2) ≤
      ∏ i ∈ S, singular (size i) (zeroShift i) := by
  classical
  let x (i : I) : ℝ := if zeroShift i then 0 else 1/(size i-1)^2
  have hx0 (i : I) (_ : i ∈ S) : 0 ≤ x i := by dsimp [x]; split <;> positivity
  have hx1 (i : I) (hi : i ∈ S) : x i ≤ 1 := by
    have hp : 0 < (size i-1)^2 := by
      have : 1 < size i := by linarith [hsize i hi]
      positivity
    dsimp [x]
    split
    · norm_num
    · rw [div_le_iff₀ hp]
      nlinarith [hsize i hi, sq_nonneg (size i-2)]
  refine (prod_one_sub_ge S x hx0 hx1).trans ?_
  refine prod_le_prod₀ (fun i hi => sub_nonneg.mpr (hx1 i hi)) (fun i hi => ?_)
  have hh : 1 < size i := by linarith [hsize i hi]
  cases hz : zeroShift i
  · simpa [x,hz] using singular_ge_one_sub (size i) hh false
  · simp only [x,hz,ite_true,sub_zero]
    unfold singular
    simp only [ite_true]
    rw [le_div_iff₀ (by positivity : 0 < (size i-1)^2)]
    nlinarith

/-- In particular the absolute principal singular factor is at least
one ninth whenever the finite quadratic local-loss budget is 8/9. -/
theorem prod_singular_one_ninth {I : Type*} (S : Finset I) (size : I → ℝ)
    (zeroShift : I → Bool) (hsize : ∀ i ∈ S, 2 ≤ size i)
    (budget : (∑ i ∈ S, if zeroShift i then 0 else 1/(size i-1)^2) ≤ 8/9) :
    (1:ℝ)/9 ≤ ∏ i ∈ S, singular (size i) (zeroShift i) :=
  (by linarith : (1:ℝ)/9 ≤ 1-∑ i ∈ S, if zeroShift i then 0 else 1/(size i-1)^2).trans
    (prod_singular_ge S size zeroShift hsize)

end Singular


section DegreeTail
open Char2Chowla.Part27a1
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

theorem monic_degree_bin_le (S : Finset K[X]) (d : ℕ)
    (hm : ∀ P ∈ S, P.Monic) :
    (S.filter fun P => P.natDegree = d).card ≤ (Fintype.card K)^d := by
  classical
  let T := S.filter fun P => P.natDegree = d
  let e (P : T) : MonicDegK K d :=
    ⟨P.1, hm P.1 (mem_filter.mp P.2).1, (mem_filter.mp P.2).2⟩
  have he : Function.Injective e := fun P Q h =>
    Subtype.ext (congrArg (fun a : MonicDegK K d => a.1) h)
  have H := Fintype.card_le_of_injective e he
  rwa [Fintype.card_coe, card_monicDegK] at H

/-- The finite local inverse-square mass is controlled by the full
geometric tail, using only the elementary monic count in each degree. -/
theorem monic_geometric_loss (S : Finset K[X]) (m : ℕ)
    (hq : 1 < Fintype.card K) (hm : ∀ P ∈ S, P.Monic)
    (hd : ∀ P ∈ S, m ≤ P.natDegree) :
    let r : ℝ := (Fintype.card K : ℝ)⁻¹
    ∑ P ∈ S, r^(2*P.natDegree) ≤ r^m/(1-r) := by
  classical
  dsimp only
  let q : ℝ := Fintype.card K
  let r : ℝ := q⁻¹
  have hq1 : 1 < q := by
    dsimp [q]
    exact_mod_cast hq
  have hq0 : 0 < q := by linarith
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by simpa [r] using (inv_lt_one_of_one_lt₀ hq1)
  let g (P : K[X]) : ℕ := P.natDegree-m
  let T := S.image g
  change ∑ P ∈ S, r^(2*P.natDegree) ≤ r^m/(1-r)
  have hf : (∑ P ∈ S, r^(2*P.natDegree)) =
      ∑ j ∈ T, ∑ P ∈ S.filter (fun P => g P = j), r^(2*P.natDegree) := by
    exact (sum_fiberwise_of_maps_to (s:=S) (t:=T) (g:=g)
      (fun P hP => mem_image.mpr ⟨P,hP,rfl⟩) (fun P => r^(2*P.natDegree))).symm
  rw [hf]
  calc
    _ ≤ ∑ j ∈ T, r^(m+j) := by
      apply sum_le_sum
      intro j hj
      have he : S.filter (fun P => g P = j) =
          S.filter (fun P => P.natDegree=m+j) := by
        ext P
        simp only [mem_filter]
        constructor
        · rintro ⟨hP,he⟩
          have hD := hd P hP
          exact ⟨hP, by dsimp [g] at he; omega⟩
        · rintro ⟨hP,hPe⟩
          exact ⟨hP, by dsimp [g]; omega⟩
      rw [he]
      have H (P : K[X]) (hP : P ∈ S.filter (fun P => P.natDegree=m+j)) :
          r^(2*P.natDegree) = r^(2*(m+j)) := by rw [(mem_filter.mp hP).2]
      rw [sum_congr rfl H,sum_const,nsmul_eq_mul]
      have bound : ((S.filter (fun P => P.natDegree=m+j)).card : ℝ) ≤ q^(m+j) := by
        dsimp [q]
        exact_mod_cast monic_degree_bin_le S (m+j) hm
      refine (mul_le_mul_of_nonneg_right bound (by positivity)).trans_eq ?_
      rw [two_mul, pow_add r, ← mul_assoc, ← mul_pow, show q*r=1 by
        dsimp [r]; exact mul_inv_cancel₀ hq0.ne', one_pow, one_mul]
    _ = r^m * ∑ j ∈ T, r^j := by simp_rw [pow_add, mul_sum]
    _ ≤ r^m * (∑' j : ℕ, r^j) :=
      mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum T (fun _ _ => by positivity))
        (by positivity)
    _ = _ := by rw [tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]


/-- Uniform absolute singular lower bound for any finite set of
distinct monic positive-degree places. For the binary field, the
admissibility input is precisely that no degree-one place has a
nonzero shift. No prime distribution bound is an input. -/
theorem monic_singular_one_ninth (S : Finset K[X]) (zeroShift : K[X] → Bool)
    (hqN : 2 ≤ Fintype.card K) (hm : ∀ P ∈ S, P.Monic)
    (hp : ∀ P ∈ S, 0 < P.natDegree)
    (jad : Fintype.card K < 4 →
      ∀ P ∈ S, P.natDegree = 1 → zeroShift P = true) :
    (1:ℝ)/9 ≤ ∏ P ∈ S, singular ((Fintype.card K : ℝ)^P.natDegree) (zeroShift P) := by
  classical
  let q : ℝ := Fintype.card K
  let r : ℝ := q⁻¹
  have hq2 : 2 ≤ q := by dsimp [q]; exact_mod_cast hqN
  have q0 : 0 < q := by linarith
  have r0 : 0 ≤ r := by dsimp [r]; positivity
  have r2 : r ≤ 1/2 := by
    dsimp [r]
    rw [← one_div, div_le_div_iff₀ q0 (by norm_num)]
    linarith
  let T := S.filter fun P => zeroShift P = false
  let m : ℕ := if 4 ≤ Fintype.card K then 1 else 2
  have dT (P : K[X]) (hP : P ∈ T) : m ≤ P.natDegree := by
    obtain ⟨hs, hz⟩ := mem_filter.mp hP
    by_cases hlarge : 4 ≤ Fintype.card K
    · simp only [m,hlarge,ite_true]; exact hp P hs
    · have hn : P.natDegree ≠ 1 := fun eq => by
        have ht := jad (Nat.lt_of_not_ge hlarge) P hs eq
        simp [ht] at hz
      simp only [m,hlarge,ite_false]
      have := hp P hs
      omega
  have qm : (4:ℝ) ≤ q^m := by
    by_cases hlarge : 4 ≤ Fintype.card K
    · simp only [m,hlarge,ite_true,pow_one,q]
      exact_mod_cast hlarge
    · simp only [m,hlarge,ite_false]
      nlinarith [sq_nonneg (q-2)]
  have gm : r^m/(1-r) ≤ 1/2 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-r)]
    by_cases hlarge : 4 ≤ Fintype.card K
    · have h4 : 4 ≤ q := by dsimp [q]; exact_mod_cast hlarge
      have r4 : r ≤ 1/4 := by dsimp [r]; rw [← one_div, div_le_div_iff₀ q0 (by norm_num)]; linarith
      simp only [m,hlarge,ite_true,pow_one]
      linarith
    · simp only [m,hlarge,ite_false]
      have rs : r^2 ≤ (1/2:ℝ)^2 := by gcongr
      linarith
  have loss_eq : (∑ P ∈ S, if zeroShift P then (0:ℝ) else 1/(q^P.natDegree-1)^2) =
      ∑ P ∈ T, 1/(q^P.natDegree-1)^2 := by
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro P _
    cases zeroShift P <;> rfl
  have point (P : K[X]) (hP : P ∈ T) :
      1/(q^P.natDegree-1)^2 ≤ (16/9:ℝ)*r^(2*P.natDegree) := by
    have qd := qm.trans (pow_le_pow_right₀ (by linarith : 1 ≤ q) (dT P hP))
    have hD : 0 < q^P.natDegree-1 := by linarith
    have hb : (3/4:ℝ)*q^P.natDegree ≤ q^P.natDegree-1 := by linarith
    have hs : ((3/4:ℝ)*q^P.natDegree)^2 ≤ (q^P.natDegree-1)^2 := by
      gcongr
    have hB : 1/(q^P.natDegree-1)^2 ≤ (16/9:ℝ)/(q^P.natDegree)^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [mul_pow] at hs
      nlinarith
    simpa only [r, inv_pow, pow_mul, Nat.mul_comm 2, div_eq_mul_inv] using hB
  apply prod_singular_one_ninth S _ zeroShift
  · intro P hP
    change 2 ≤ q^P.natDegree
    have hdeg : 1 ≤ P.natDegree := hp P hP
    have hh := pow_le_pow_right₀ (by linarith : 1 ≤ q) hdeg
    exact hq2.trans (by simpa only [pow_one] using hh)
  · change (∑ P ∈ S, if zeroShift P then (0:ℝ) else 1/(q^P.natDegree-1)^2) ≤ 8/9
    rw [loss_eq]
    calc
      _ ≤ (16/9:ℝ)*∑ P ∈ T, r^(2*P.natDegree) := by
        rw [mul_sum]
        exact sum_le_sum point
      _ ≤ (16/9:ℝ)*(1/2) := mul_le_mul_of_nonneg_left
        ((monic_geometric_loss T m (by omega) (fun P hP => hm P (mem_filter.mp hP).1) dT).trans gm)
        (by norm_num)
      _ = _ := by norm_num

end DegreeTail

end SuperPolyChar2.Part53AbsoluteRayBins
#print axioms SuperPolyChar2.Part53AbsoluteRayBins.split_count
#print axioms SuperPolyChar2.Part53AbsoluteRayBins.crtProduct
#print axioms SuperPolyChar2.Part53AbsoluteRayBins.singular_ge_one_sub
#print axioms SuperPolyChar2.Part53AbsoluteRayBins.prod_one_sub_ge

#print axioms SuperPolyChar2.Part53AbsoluteRayBins.actual_count


#print axioms SuperPolyChar2.Part53AbsoluteRayBins.actual_principal_convolution


#print axioms SuperPolyChar2.Part53AbsoluteRayBins.prod_singular_one_ninth


#print axioms SuperPolyChar2.Part53AbsoluteRayBins.monic_geometric_loss



#print axioms SuperPolyChar2.Part53AbsoluteRayBins.monic_singular_one_ninth


