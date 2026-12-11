import SuperPolyChar2.Part55SwitchSieveAssembly

/-! # Exact switched Selberg profile and finite Euler correction -/
namespace SuperPolyChar2.Part55SwitchProfile

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b1A
open Part32a Part46l5 Part47e Part48e Part55SwitchSieveAssembly
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK
set_option linter.unusedSectionVars false

noncomputable def allPlaces (K : Type*) [Field K] [Fintype K] (z : ℕ) : Finset K[X] :=
  (smoothPrimesK K z).filter (fun p => p.natDegree < z)

theorem mem_allPlaces {z : ℕ} {p : K[X]} :
    p∈allPlaces K z ↔ p.Monic ∧ Irreducible p ∧ p.natDegree<z := by
  constructor
  · intro H
    obtain ⟨A,B⟩ := mem_filter.mp H
    exact ⟨(mem_smoothPrimesK_iff.mp A).1,(mem_smoothPrimesK_iff.mp A).2.1,B⟩
  · rintro ⟨a,b,c⟩
    exact mem_filter.mpr ⟨mem_smoothPrimesK_iff.mpr ⟨a,b,c.le⟩,c⟩

theorem sievePlaces_filter (z : ℕ) (h : K[X]) :
    sievePlaces z h = (allPlaces K z).filter (fun p => ¬p∣h ∧ 1<residueUnitCount p) := by
  ext p
  simp only [sievePlaces,allPlaces,mem_filter]
  tauto

noncomputable def residueRecip (p : K[X]) : ℝ := ((qK K:ℝ)^p.natDegree)⁻¹

noncomputable def sieveOdds (h p : K[X]) : ℝ :=
  if ¬p∣h ∧ 1<residueUnitCount p then ((residueUnitCount p:ℝ)-1)⁻¹ else 0

noncomputable def smallEuler (z : ℕ) (h : K[X]) : ℝ[X] :=
  ∏ p∈allPlaces K z, (1+C (sieveOdds h p)*X^p.natDegree)

noncomputable def zetaInverse (K : Type*) [Field K] [Fintype K] (z : ℕ) : ℝ[X] :=
  ∏ p∈allPlaces K z, (1-C (residueRecip p)*X^p.natDegree)

noncomputable def eulerCorrection (z : ℕ) (h : K[X]) : ℝ[X] :=
  smallEuler z h * zetaInverse K z

noncomputable def localSieveProduct (z : ℕ) (h : K[X]) : ℝ :=
  ∏ p∈sievePlaces z h, (1-localDensity p)

noncomputable def universalMertensProduct (K : Type*) [Field K] [Fintype K] (z : ℕ) : ℝ :=
  ∏ p∈allPlaces K z, (1-residueRecip p)

noncomputable def prefixCoeff (F : ℝ[X]) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), F.coeff j

private theorem finsum_coeff {I : Type*} (S : Finset I) (f : I → ℝ[X]) (n : ℕ) :
    (∑ i∈S,f i).coeff n = ∑ i∈S,(f i).coeff n := by
  simpa only [lcoeff_apply] using map_sum (lcoeff ℝ n) f S

private theorem euler_expand (S : Finset K[X]) (u : K[X]→ℝ) :
    (∏ p∈S, (1+C (u p)*X^p.natDegree)) =
      ∑ A∈S.powerset,C (∏ p∈A,u p)*X^(∑ p∈A,p.natDegree) := by
  rw [prod_one_add]
  refine sum_congr rfl (fun A _ => ?_)
  rw [prod_mul_distrib,←map_prod,prod_pow_eq_pow_sum]

private theorem euler_prefix (S : Finset K[X]) (u : K[X]→ℝ) (L : ℕ) :
    prefixCoeff (∏ p∈S,(1+C (u p)*X^p.natDegree)) L =
      ∑ A∈S.powerset.filter (fun A => (∑ p∈A,p.natDegree) ≤ L), ∏ p∈A,u p := by
  rw [euler_expand,prefixCoeff]
  simp_rw [finsum_coeff]
  rw [sum_comm,sum_filter]
  refine sum_congr rfl (fun A _ => ?_)
  let d := ∑ p∈A,p.natDegree
  let c := ∏ p∈A,u p
  have expr (j : ℕ) : (C c*X^d : ℝ[X]).coeff j = if d=j then c else 0 := by
    rw [coeff_C_mul,coeff_X_pow]
    by_cases h : j=d
    · rw [ite_eq_left h,ite_eq_left h.symm,mul_one]
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h),mul_zero]
  change (∑ j∈range (L+1),(C c*X^d : ℝ[X]).coeff j) = if d ≤ L then c else 0
  simp_rw [expr]
  by_cases h : d≤L
  · rw [ite_eq_left h, sum_eq_single d]
    · simp
    · intro i _ hi
      exact ite_eq_right hi.symm
    · intro hbad
      exact (hbad (mem_range.mpr (by omega))).elim
  · rw [ite_eq_right h]
    exact sum_eq_zero (fun i hi => ite_eq_right (fun eq => h (by
      have := mem_range.mp hi
      omega)))

private theorem odds_of_place {z : ℕ} {p h : K[X]} (hp : p∈sievePlaces z h) :
    sieveOdds h p = ((localDensity p)⁻¹-1)⁻¹ := by
  rw [sievePlaces_filter] at hp
  rw [sieveOdds,ite_eq_left (mem_filter.mp hp).2,localDensity,inv_inv]

/-- Actual finite Selberg denominator as a truncated Euler polynomial. -/
theorem profile_prefix (z L : ℕ) (h : K[X]) :
    profile z L h = prefixCoeff (smallEuler z h) L := by
  rw [smallEuler,euler_prefix,profile,supports]
  let S := (sievePlaces z h).powerset.filter (fun A => (∑ p∈A,p.natDegree) ≤ L)
  let T := (allPlaces K z).powerset.filter (fun A => (∑ p∈A,p.natDegree) ≤ L)
  have sub : S ⊆ T := by
    intro A ha
    obtain ⟨hu,hd⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hu).trans ?_),hd⟩
    rw [sievePlaces_filter]
    exact filter_subset ..
  have eq (A : Finset K[X]) (ha : A∈S) :
      (∏ p∈A,((localDensity p)⁻¹-1))⁻¹ = ∏ p∈A,sieveOdds h p := by
    rw [←Finset.prod_inv_distrib]
    exact prod_congr rfl (fun p hp => (odds_of_place (mem_powerset.mp (mem_filter.mp ha).1 hp)).symm)
  change (∑ A∈S,(∏ p∈A,((localDensity p)⁻¹-1))⁻¹) = ∑ A∈T,∏ p∈A,sieveOdds h p
  rw [sum_congr rfl eq]
  apply sum_subset sub
  intro A hT hS
  have ns : ¬ A ⊆ sievePlaces z h := by
    intro ss
    exact hS (mem_filter.mpr ⟨mem_powerset.mpr ss,(mem_filter.mp hT).2⟩)
  obtain ⟨p,hp,hq⟩ := not_subset.mp ns
  apply prod_eq_zero hp
  rw [sieveOdds,ite_eq_right]
  intro e
  apply hq
  rw [sievePlaces_filter]
  exact mem_filter.mpr ⟨mem_powerset.mp (mem_filter.mp hT).1 hp,e⟩

/-- The h-dependent Euler factor cancels exactly against the product
of the actual switched local sieve densities. -/
theorem correction_eval_cancel (z : ℕ) (h : K[X]) :
    (eulerCorrection z h).eval 1 * localSieveProduct z h =
      universalMertensProduct K z := by
  have hloc :
      (smallEuler z h).eval 1 =
        ∏ p∈sievePlaces z h, (1+sieveOdds h p) := by
    unfold smallEuler
    simp only [eval_prod,eval_add,eval_one,eval_mul,eval_C,eval_X_pow,one_pow,mul_one]
    rw [sievePlaces_filter,prod_filter]
    refine prod_congr rfl (fun p hp => ?_)
    by_cases e : ¬p∣h ∧ 1<residueUnitCount p
    · simp [e]
    · simp [e,sieveOdds]
  have loc_eq (p : K[X]) (hp : p∈sievePlaces z h) :
      (1+sieveOdds h p)*(1-localDensity p)=1 := by
    have one : (1:ℝ)<residueUnitCount p := by
      rw [sievePlaces_filter] at hp
      exact_mod_cast (mem_filter.mp hp).2.2
    rw [odds_of_place hp,localDensity,inv_inv]
    have n0 : (residueUnitCount p:ℝ)≠0 := by linarith
    have n1 : (residueUnitCount p:ℝ)-1≠0 := by linarith
    field_simp [n0,n1]
    ring
  have hI : (smallEuler z h).eval 1 * localSieveProduct z h = 1 := by
    rw [hloc,localSieveProduct,←prod_mul_distrib]
    simp_rw [prod_congr rfl loc_eq,prod_const_one]
  calc _ = ((smallEuler z h).eval 1 * localSieveProduct z h)*(zetaInverse K z).eval 1 := by
          rw [eulerCorrection,eval_mul,mul_right_comm]
       _ = _ := by
          rw [hI,one_mul]
          simp [zetaInverse,universalMertensProduct,eval_prod]

/-- Exact normalized zeta inverse below the prime cutoff. This is
inclusion-exclusion over the irreducible support of each monic. -/
theorem zeta_prefix (z n : ℕ) (hz : n<z) :
    prefixCoeff (zetaInverse K z) n = if n=0 then 1 else 0 := by
  let q : ℝ := qK K
  have qp : 0<q := qK_cast_pos (K:=K)
  let S := allPlaces K z
  let T := S.powerset.filter (fun A => (∑ p∈A,p.natDegree)≤n)
  let D (A : Finset K[X]) := ∏ p∈A,p
  let dist (A : Finset K[X]) := ∑ p∈A,p.natDegree
  have ft {A : Finset K[X]} (hA : A∈T) {p : K[X]} (hp : p∈A) :=
    mem_allPlaces.mp (mem_powerset.mp (mem_filter.mp hA).1 hp)
  have Dm {A : Finset K[X]} (hA : A∈T) : (D A).Monic :=
    monic_prod_of_monic _ _ (fun _ hp => (ft hA hp).1)
  have Dd {A : Finset K[X]} (hA : A∈T) : (D A).natDegree=dist A :=
    natDegree_prod_of_monic _ _ (fun _ hp => (ft hA hp).1)
  have cap (A : Finset K[X]) (ha : A∈T) :
      (∑ F : MonicDegK K n, if D A∣F.1 then (1:ℝ) else 0) = q^(n-dist A) := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have cardD := Part33a.card_monicDegK_ap_dvd (N:=n) (Q:=1) (C:=0)
      (Dm ha) isCoprime_one_left (show (D A).natDegree ≤ n by
        rw [Dd ha]; exact (mem_filter.mp ha).2)
    rw [Dd ha] at cardD
    have cd : ((univ : Finset (MonicDegK K n)).filter (fun F=>D A∣F.1)).card =
        qK K^(n-dist A) := by simpa only [one_mul,add_zero] using cardD
    dsimp [q]
    exact_mod_cast cd
  have term (A : Finset K[X]) (ha : A∈T) :
      (∏ p∈A, -residueRecip p) =
        (q^n)⁻¹ * (∑ F : MonicDegK K n, if D A∣F.1 then (-1:ℝ)^A.card else 0) := by
    have rew : (∑ F : MonicDegK K n, if D A∣F.1 then (-1:ℝ)^A.card else 0) =
        (-1:ℝ)^A.card * q^(n-dist A) := by
      rw [←cap A ha,mul_sum]
      refine sum_congr rfl (fun F _ => ?_)
      split_ifs <;> simp
    have hn : dist A ≤ n := (mem_filter.mp ha).2
    have qeq : q^n = q^(n-dist A)*q^(dist A) := by rw [←pow_add,Nat.sub_add_cancel hn]
    have C : (∏ p∈A,-residueRecip p) = (-1:ℝ)^A.card*(q^(dist A))⁻¹ := by
      have X : ∀ p : K[X], -residueRecip p = (-1:ℝ)*(q^p.natDegree)⁻¹ := by
        intro p; simp [q,residueRecip]
      simp only [X,prod_mul_distrib,prod_const]
      rw [prod_inv_distrib,prod_pow_eq_pow_sum]
    rw [rew,C,qeq,mul_inv]
    field_simp [(pow_pos qp (n-dist A)).ne']
  have inner (F : MonicDegK K n) :
      (∑ A∈T, if D A∣F.1 then (-1:ℝ)^A.card else 0) = if n=0 then 1 else 0 := by
    have support : irredSuppK F.1 ⊆ S := by
      intro p hp
      obtain ⟨a,b,c⟩ := (mem_irredSuppK_iff F.2.1.ne_zero).mp hp
      exact mem_allPlaces.mpr ⟨a,b,(natDegree_le_of_dvd c F.2.1.ne_zero).trans_lt (show F.1.natDegree<z by rw [F.2.2]; exact hz)⟩
    have eq : T.filter (fun A=>D A∣F.1) = (irredSuppK F.1).powerset := by
      ext A
      simp only [mem_filter,mem_powerset]
      constructor
      · rintro ⟨a,b⟩ p hp
        exact (mem_irredSuppK_iff F.2.1.ne_zero).mpr
          ⟨(ft a hp).1,(ft a hp).2.1,(dvd_prod_of_mem _ hp).trans b⟩
      · intro a
        have d : D A∣F.1 := (prod_monic_primes_dvd_iff_K
          (fun p hp => monic_of_mem_irredSuppK (a hp))
          (fun p hp => prime_of_mem_irredSuppK (a hp)) F.1).mpr
          (fun p hp => ((mem_irredSuppK_iff F.2.1.ne_zero).mp (a hp)).2.2)
        have deg := (natDegree_le_of_dvd d F.2.1.ne_zero).trans_eq F.2.2
        rw [show (D A).natDegree=dist A from
          natDegree_prod_of_monic _ _ (fun p hp => monic_of_mem_irredSuppK (a hp))] at deg
        exact ⟨mem_filter.mpr ⟨mem_powerset.mpr (a.trans support),deg⟩,d⟩
    rw [←sum_filter,eq]
    have pe : (∑ A ∈ (irredSuppK F.1).powerset, (-1:ℝ)^A.card) =
        ∏ _p ∈ irredSuppK F.1, (1+(-1:ℝ)) := by
      rw [prod_one_add]
      simp only [prod_const]
    rw [pe]
    by_cases hn : n=0
    · have emp : irredSuppK F.1 = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        have dp := (irreducible_of_mem_irredSuppK hp).natDegree_pos
        have dv := ((mem_irredSuppK_iff F.2.1.ne_zero).mp hp).2.2
        have dd := natDegree_le_of_dvd dv F.2.1.ne_zero
        rw [F.2.2,hn] at dd
        omega
      simp [emp,hn]
    · have ne : irredSuppK F.1 ≠ ∅ := by
        intro em
        have I := monic_eq_prod_irredSuppK F.2.1
        rw [em,prod_empty] at I
        exact hn (by simpa [I] using F.2.2.symm)
      obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr ne
      rw [ite_eq_right hn]
      exact prod_eq_zero hp (by norm_num)
  have ep : zetaInverse K z =
      ∏ p∈S, (1+C (-residueRecip p)*X^p.natDegree) := by
    apply prod_congr rfl
    intro p hp
    rw [map_neg,neg_mul,sub_eq_add_neg]
  rw [ep,euler_prefix,sum_congr rfl term,←mul_sum,sum_comm]
  simp_rw [inner,sum_const,card_univ,card_monicDegK,nsmul_eq_mul,Nat.cast_pow]
  change (q^n)⁻¹*(q^n*(if n=0 then 1 else 0)) = _
  rw [←mul_assoc,inv_mul_cancel₀ (pow_pos qp _).ne',one_mul]

noncomputable def zetaTrunc (L : ℕ) : ℝ[X] := ∑ i∈range (L+1), X^i

private theorem zetaTrunc_coeff (L i : ℕ) (h : i≤L) :
    (zetaTrunc L).coeff i = 1 := by
  unfold zetaTrunc
  rw [finsum_coeff,sum_eq_single i,coeff_X_pow]
  · simp
  · intro j _ j_i
    rw [coeff_X_pow,ite_eq_right j_i.symm]
  · intro hnot
    exact (hnot (mem_range.mpr (by omega))).elim

private theorem coeff_mul_zetaTrunc (F : ℝ[X]) (L j : ℕ) (hj : j≤L) :
    (F*zetaTrunc L).coeff j = prefixCoeff F j := by
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,prefixCoeff]
  refine sum_congr rfl (fun i hi => ?_)
  rw [zetaTrunc_coeff _ _ (le_trans (Nat.sub_le ..) hj),mul_one]

/-- The exact first-order coefficient formula for the actual Selberg
profile, with no infinite Euler-product hypothesis. -/
theorem profile_correction_linear (z L : ℕ) (h : K[X]) (hz : L<z) :
    profile z L h = ∑ j∈range (L+1), ((L+1-j:ℕ):ℝ)*(eulerCorrection z h).coeff j := by
  let G := eulerCorrection z h
  have eq (j : ℕ) (hj : j≤L) : (G*zetaTrunc L).coeff j = (smallEuler z h).coeff j := by
    rw [show G = smallEuler z h * zetaInverse K z by rfl,mul_assoc,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have cZ (i : ℕ) (hi : i≤L) :
        ((zetaInverse K z)*zetaTrunc L).coeff i = if i=0 then 1 else 0 :=
      (coeff_mul_zetaTrunc _ L i hi).trans (zeta_prefix z i (hi.trans_lt hz))
    rw [sum_eq_single j]
    · rw [Nat.sub_self,cZ 0 (Nat.zero_le _),ite_eq_left rfl,mul_one]
    · intro i hi nij
      have ile : i≤j := by have := mem_range.mp hi; omega
      have d0 : j-i≠0 := by omega
      rw [cZ _ ((Nat.sub_le ..).trans hj),ite_eq_right d0,mul_zero]
    · intro bad
      exact (bad (mem_range.mpr (by omega))).elim
  calc profile z L h = ∑ j∈range (L+1),(smallEuler z h).coeff j := profile_prefix z L h
       _ = ∑ j∈range (L+1),(G*zetaTrunc L).coeff j :=
          sum_congr rfl (fun j hj => (eq j (Nat.le_of_lt_succ (mem_range.mp hj))).symm)
       _ = ∑ j∈range (L+1),∑ i∈(range (L+1)).filter (fun i => i≤j),G.coeff i := by
          refine sum_congr rfl (fun j hj => ?_)
          rw [coeff_mul_zetaTrunc _ _ _ (Nat.le_of_lt_succ (mem_range.mp hj)),prefixCoeff]
          congr 1
          ext i
          simp only [mem_range,mem_filter]
          have K := mem_range.mp hj
          omega
       _ = ∑ i∈range (L+1), ((L+1-i:ℕ):ℝ)*G.coeff i := by
          simp_rw [sum_filter]
          rw [sum_comm]
          refine sum_congr rfl (fun i hi => ?_)
          rw [←sum_filter,sum_const,nsmul_eq_mul]
          have id : (range (L+1)).filter (fun j => i≤j) = Icc i L := by
            ext j; simp only [mem_filter,mem_range,mem_Icc]; omega
          rw [id,Nat.card_Icc]

def CoeffMajorizes (F U : ℝ[X]) : Prop :=
  ∀ j, |F.coeff j| ≤ U.coeff j

theorem coeffMajorizes_add {F G U V : ℝ[X]}
    (hF : CoeffMajorizes F U) (hG : CoeffMajorizes G V) :
    CoeffMajorizes (F+G) (U+V) := by
  intro j
  rw [coeff_add,coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (hF j) (hG j))

theorem coeffMajorizes_mul {F G U V : ℝ[X]}
    (hF : CoeffMajorizes F U) (hG : CoeffMajorizes G V) :
    CoeffMajorizes (F*G) (U*V) := by
  intro j
  rw [Polynomial.coeff_mul,Polynomial.coeff_mul]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum (fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hF x.1) (hG x.2) (abs_nonneg _) ((abs_nonneg _).trans (hF x.1))

theorem coeffMajorizes_one : CoeffMajorizes 1 1 := by
  intro j
  rw [coeff_one]
  split_ifs <;> norm_num

theorem coeffMajorizes_monomial (a : ℝ) (n : ℕ) :
    CoeffMajorizes (C a*X^n) (C |a| *X^n) := by
  intro j
  simp only [coeff_C_mul,coeff_X_pow]
  split_ifs <;> simp

theorem coeffMajorizes_prod {I : Type*} (S : Finset I) (p u : I → ℝ[X])
    (H : ∀ i∈S,CoeffMajorizes (p i) (u i)) :
    CoeffMajorizes (∏ i∈S,p i) (∏ i∈S,u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [prod_empty] using coeffMajorizes_one
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact coeffMajorizes_mul (H i (mem_insert_self ..))
      (ih (fun j hj => H j (mem_insert_of_mem hj)))

noncomputable def correctionMajorant (z : ℕ) (h : K[X]) : ℝ[X] :=
  ∏ p∈allPlaces K z,
    (1+C |sieveOdds h p-residueRecip p| *X^p.natDegree+
      C |sieveOdds h p*residueRecip p| *X^(2*p.natDegree))

/-- The apparent O(1/q^d) terms cancel inside each good-prime local
Euler factor before taking absolute coefficients. -/
theorem correction_majorizes (z : ℕ) (h : K[X]) :
    CoeffMajorizes (eulerCorrection z h) (correctionMajorant z h) := by
  rw [eulerCorrection,smallEuler,zetaInverse,←prod_mul_distrib,correctionMajorant]
  apply coeffMajorizes_prod
  intro p hp
  let u := sieveOdds h p
  let v := residueRecip p
  let d := p.natDegree
  have e : (1+C u*X^d)*(1-C v*X^d) =
      (1+C (u-v)*X^d+C (-(u*v))*X^(2*d) : ℝ[X]) := by
    rw [map_sub,map_neg,map_mul,two_mul,pow_add]
    ring
  change CoeffMajorizes ((1+C u*X^d)*(1-C v*X^d))
    (1+C |u-v| *X^d+C |u*v| *X^(2*d))
  rw [e,←abs_neg (u*v)]
  exact coeffMajorizes_add
    (coeffMajorizes_add coeffMajorizes_one (coeffMajorizes_monomial (u-v) d))
    (coeffMajorizes_monomial (-(u*v)) _)

private theorem radius_degree (j : ℕ) : (j:ℝ)+1 ≤ 4*(5/4:ℝ)^j := by
  have h : (j:ℝ)+4 ≤ 4*(5/4:ℝ)^j := by
    induction j with
    | zero => norm_num
    | succ j h =>
      rw [Nat.cast_succ,pow_succ,←mul_assoc]
      have H := mul_le_mul_of_nonneg_right h (show (0:ℝ)≤5/4 by norm_num)
      linarith [Nat.cast_nonneg (α:=ℝ) j]
  linarith

theorem finite_linear_error {F U : ℝ[X]} (h : CoeffMajorizes F U) (L : ℕ) :
    |(∑ j∈range (L+1),((L+1-j:ℕ):ℝ)*F.coeff j)-((L:ℝ)+1)*F.eval 1| ≤
      4*U.eval (5/4) := by
  let N := max (L+1) (max (F.natDegree+1) (U.natDegree+1))
  have H1 : F.natDegree<N := by
    apply lt_of_lt_of_le (Nat.lt_succ_self _)
    exact le_max_of_le_right (le_max_left ..)
  have H2 : U.natDegree<N := by
    apply lt_of_lt_of_le (Nat.lt_succ_self _)
    exact le_max_of_le_right (le_max_right ..)
  have ext :
      (∑ j∈range (L+1),((L+1-j:ℕ):ℝ)*F.coeff j) =
        ∑ j∈range N,((L+1-j:ℕ):ℝ)*F.coeff j := by
    refine sum_subset (range_mono (le_max_left ..)) (fun j hj hnot => ?_)
    have jj : L+1≤j := le_of_not_gt (fun e => hnot (mem_range.mpr e))
    rw [Nat.sub_eq_zero_of_le jj,Nat.cast_zero,zero_mul]
  rw [ext,eval_eq_sum_range' H1,eval_eq_sum_range' H2,mul_sum,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum (fun j _ => ?_)
  rw [one_pow,mul_one,←sub_mul,abs_mul]
  have d0 : 0≤(L:ℝ)+1 - ((L+1-j:ℕ):ℝ) := by
    have I : ((L+1-j:ℕ):ℝ) ≤ (L+1:ℕ) := by exact_mod_cast Nat.sub_le (L+1) j
    push_cast at I
    linarith
  have d1 : (L:ℝ)+1 - ((L+1-j:ℕ):ℝ) ≤ j := by
    by_cases hj : j≤L+1
    · rw [Nat.cast_sub hj,Nat.cast_add,Nat.cast_one]
      linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hj),Nat.cast_zero,sub_zero]
      exact_mod_cast (show L+1≤j by omega)
  rw [abs_sub_comm,abs_of_nonneg d0]
  have jj : (j:ℝ) ≤ 4*(5/4:ℝ)^j := by linarith [radius_degree j]
  calc _ ≤ (4*(5/4:ℝ)^j)*(U.coeff j) :=
         mul_le_mul (d1.trans jj) (h j) (abs_nonneg _) (by positivity)
       _ = _ := by ring

theorem actual_profile_finite_error (z L : ℕ) (h : K[X]) (hz : L<z) :
    |profile z L h-((L:ℝ)+1)*(eulerCorrection z h).eval 1| ≤
      4*(correctionMajorant z h).eval (5/4) := by
  rw [profile_correction_linear z L h hz]
  exact finite_linear_error (correction_majorizes z h) L

private theorem prime_phi_real {z : ℕ} {p : K[X]} (hp : p∈allPlaces K z) :
    (residueUnitCount p:ℝ) = (qK K:ℝ)^p.natDegree-1 := by
  have H := mem_allPlaces.mp hp
  have E := totient_prime_power H.1 H.2.1 (e:=1) (by decide)
  rw [pow_one,one_mul,Nat.sub_self,pow_zero] at E
  have one : 1≤ qK K ^ p.natDegree := Nat.one_le_pow _ _ Fintype.card_pos
  rw [E,Nat.cast_sub one,Nat.cast_pow,Nat.cast_one]

private noncomputable def majorantValue (h p : K[X]) : ℝ :=
  1+|sieveOdds h p-residueRecip p| *(5/4:ℝ)^p.natDegree+
      |sieveOdds h p*residueRecip p| *(5/4:ℝ)^(2*p.natDegree)

private theorem value_good {z : ℕ} {h p : K[X]} (hp : p∈allPlaces K z)
    (hg : ¬p∣h ∧ 1<residueUnitCount p) :
    majorantValue h p ≤ 1+9*((5/4:ℝ)^2/(qK K:ℝ)^2)^p.natDegree := by
  let q : ℝ := qK K
  let P := q^p.natDegree
  let w := (5/4:ℝ)^p.natDegree
  have eq := prime_phi_real hp
  change (residueUnitCount p:ℝ)=P-1 at eq
  have size : 3≤P := by
    have L : (2:ℝ)≤residueUnitCount p := by exact_mod_cast (show 2≤residueUnitCount p by omega)
    linarith
  have P0 : 0<P := by linarith
  have P2 : 0<P-2 := by linarith
  have c1 : |(P-2)⁻¹-P⁻¹| ≤ 6/P^2 := by
    have form : (P-2)⁻¹-P⁻¹ = 2/(P*(P-2)) := by
      field_simp [P0.ne',P2.ne']; ring
    rw [form,abs_of_nonneg (by positivity)]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg P0.le (sub_nonneg.mpr size)]
  have c2 : |(P-2)⁻¹*P⁻¹| ≤ 3/P^2 := by
    rw [abs_of_nonneg (by positivity),←mul_inv,←one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg P0.le (sub_nonneg.mpr size)]
  have v : residueRecip p = P⁻¹ := rfl
  have U : sieveOdds h p=(P-2)⁻¹ := by rw [sieveOdds,ite_eq_left hg,eq]; ring_nf
  have w1 : 1≤w := one_le_pow₀ (by norm_num)
  have ww : w≤w^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr w1) (by linarith : 0≤w)]
  have j (X Y : ℝ) (L : X≤6/P^2) (R : Y≤3/P^2) :
      1+X*w+Y*w^2 ≤ 1+9*w^2/P^2 := by
    have Z := mul_le_mul_of_nonneg_right L (show 0≤w by positivity)
    have Y' := mul_le_mul_of_nonneg_right R (sq_nonneg w)
    have X' := mul_le_mul_of_nonneg_left ww (show 0≤6/P^2 by positivity)
    calc _ ≤ 1+(6/P^2)*w^2+(3/P^2)*w^2 := add_le_add (add_le_add (le_refl 1) (Z.trans X')) Y'
         _ = _ := by ring
  unfold majorantValue
  rw [U,v,two_mul,pow_add,←sq]
  convert j _ _ c1 c2 using 1
  dsimp [P,w,q]
  rw [div_pow,←pow_mul,Nat.mul_comm 2, pow_mul]
  ring

private theorem value_bad {h p : K[X]} (hb : ¬ (¬p∣h ∧ 1<residueUnitCount p)) :
    majorantValue h p ≤ 2 := by
  have q : (5/4:ℝ)≤qK K := by linarith [qK_cast_ge_two (K:=K)]
  have pos : (0:ℝ)<qK K := qK_cast_pos (K:=K)
  have r : residueRecip p * (5/4:ℝ)^p.natDegree ≤ 1 := by
    unfold residueRecip
    rw [mul_comm,←div_eq_mul_inv]
    exact (div_le_one (pow_pos pos _)).mpr (pow_le_pow_left₀ (by norm_num) q _)
  unfold majorantValue
  rw [sieveOdds,ite_eq_right hb,zero_sub,abs_neg,abs_of_nonneg (by unfold residueRecip; positivity),zero_mul,abs_zero]
  simp only [zero_mul,add_zero]
  linarith

private theorem bad_count {z : ℕ} {h : K[X]} (hn : h≠0) :
    ((allPlaces K z).filter (fun p => ¬ (¬p∣h ∧ 1<residueUnitCount p))).card ≤
      (irredSuppK h).card+(allPlaces K 2).card := by
  apply (card_le_card (t:=irredSuppK h ∪ allPlaces K 2) ?_).trans (card_union_le _ _)
  intro p hp
  have F := mem_filter.mp hp
  obtain ⟨pm,pi,pz⟩ := mem_allPlaces.mp F.1
  by_cases dvd : p∣h
  · exact mem_union_left _ ((mem_irredSuppK_iff hn).mpr ⟨pm,pi,dvd⟩)
  apply mem_union_right _
  apply mem_allPlaces.mpr
  refine ⟨pm,pi,?_⟩
  by_contra nn
  have k : 2≤p.natDegree := by omega
  have lower : (4:ℝ)≤(qK K:ℝ)^p.natDegree := by
    calc (4:ℝ) = 2^2 := by norm_num
      _ ≤ (qK K:ℝ)^2 := pow_le_pow_left₀ (by norm_num) qK_cast_ge_two _
      _ ≤ _ := pow_le_pow_right₀ (by linarith [qK_cast_ge_two (K:=K)]) k
  have N := prime_phi_real F.1
  have R : (1:ℝ)<residueUnitCount p := by linarith
  exact F.2 ⟨dvd,by exact_mod_cast R⟩

private theorem prime_degree_budget (z : ℕ) :
    (∑ p∈allPlaces K z, ((5/4:ℝ)^2/(qK K:ℝ)^2)^p.natDegree) ≤ 32/7 := by
  let q : ℝ := qK K
  let u := (5/4:ℝ)^2/q^2
  let S := allPlaces K z
  have q2 : 2≤q := qK_cast_ge_two
  have qp : 0<q := by linarith
  have maps : ∀ p∈S, p.natDegree∈range z :=
    fun p hp => mem_range.mpr (mem_allPlaces.mp hp).2.2
  change ∑ p∈S,u^p.natDegree ≤ _
  rw [←sum_fiberwise_of_maps_to (g:=natDegree) maps]
  have row (j : ℕ) : (∑ p∈S.filter (fun p=>p.natDegree=j),u^p.natDegree) ≤ (25/32:ℝ)^j := by
    let A := S.filter (fun p =>p.natDegree=j)
    have H : A ⊆ (univ : Finset (MonicDegK K j)).image Subtype.val := by
      intro p hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      exact mem_image.mpr ⟨⟨p,(mem_allPlaces.mp a).1,b⟩,mem_univ _,rfl⟩
    have card : (A.card:ℝ) ≤ q^j := by
      have Z := card_le_card H
      rw [card_image_of_injective _ Subtype.val_injective,card_univ,card_monicDegK] at Z
      dsimp [q]
      exact_mod_cast Z
    have sc : ∑ p∈A,u^p.natDegree = ∑ _p∈A,u^j := by
      exact sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2])
    change _ ≤ _
    rw [sc,sum_const,nsmul_eq_mul]
    calc _ ≤ q^j*u^j := mul_le_mul_of_nonneg_right card (by positivity)
       _ = (q*u)^j := by rw [mul_pow]
       _ ≤ (25/32:ℝ)^j := by
         apply pow_le_pow_left₀ (by positivity)
         have hu : q*u = (25/16:ℝ)/q := by
           dsimp [u]
           field_simp
           ring
         rw [hu,div_le_iff₀ qp]
         linarith
  apply (sum_le_sum (fun j _=>row j)).trans
  have hr : (25/32:ℝ) < 1 := by norm_num
  rw [geom_sum_eq hr.ne]
  have e : (25/32:ℝ)^z-1 ≤ 0 := by
    have H : (25/32:ℝ)^z ≤ 1 := pow_le_one₀ (by norm_num) hr.le
    linarith
  have pz : 0≤(25/32:ℝ)^z := by positivity
  rw [div_le_iff_of_neg (by norm_num : (25/32:ℝ)-1<0)]
  linarith

/-- A uniform absolute first-moment majorant, independent of z and L. -/
theorem majorant_uniform (z : ℕ) (h : K[X]) (hn : h≠0) :
    (correctionMajorant z h).eval (5/4) ≤
      (2:ℝ)^((irredSuppK h).card+(allPlaces K 2).card)*Real.exp (9*(32/7)) := by
  let S := allPlaces K z
  let good (p : K[X]) := ¬p∣h ∧ 1<residueUnitCount p
  let B := S.filter (fun p => ¬good p)
  let A := S.filter good
  let u := (5/4:ℝ)^2/(qK K:ℝ)^2
  have ev : (correctionMajorant z h).eval (5/4) = ∏ p∈S,majorantValue h p := by
    simp only [correctionMajorant,eval_prod,majorantValue,S,eval_add,eval_C,eval_one,eval_mul,eval_X_pow]
  rw [ev,←prod_filter_mul_prod_filter_not S good]
  have BU : (∏ p∈B,majorantValue h p) ≤ (2:ℝ)^((irredSuppK h).card+(allPlaces K 2).card) := by
    calc _ ≤ ∏ _∈B,(2:ℝ) := by
           apply prod_le_prod₀
           · intro p hp; unfold majorantValue; positivity
           · intro p hp; exact value_bad (mem_filter.mp hp).2
       _ = (2:ℝ)^B.card := prod_const _
       _ ≤ _ := pow_le_pow_right₀ (by norm_num) (bad_count (z:=z) hn)
  have AU : (∏ p∈A,majorantValue h p) ≤ Real.exp (9*(32/7)) := by
    calc _ ≤ ∏ p∈A, Real.exp (9*u^p.natDegree) := by
          apply prod_le_prod₀
          · intro p hp; unfold majorantValue; positivity
          · intro p hp
            exact (value_good (mem_filter.mp hp).1 (mem_filter.mp hp).2).trans
              (by simpa only [add_comm] using Real.add_one_le_exp (9*u^p.natDegree))
       _ = Real.exp (9*∑ p∈A,u^p.natDegree) := by rw [mul_sum,Real.exp_sum]
       _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
            (fun _ _ _ => by positivity)).trans (prime_degree_budget (K:=K) z)
  exact (mul_le_mul AU BU (prod_nonneg (fun _ _ => by unfold majorantValue; positivity))
    (Real.exp_pos _).le).trans_eq (mul_comm _ _)

theorem localSieveProduct_nonneg (z : ℕ) (h : K[X]) : 0≤localSieveProduct z h := by
  unfold localSieveProduct
  refine prod_nonneg (fun p hp => ?_)
  rw [sievePlaces_filter] at hp
  have one : (1:ℝ)<residueUnitCount p := by exact_mod_cast (mem_filter.mp hp).2.2
  unfold localDensity
  exact sub_nonneg.mpr (inv_lt_one_of_one_lt₀ one).le

theorem localSieveProduct_le_universal (z : ℕ) (h : K[X]) (hn : h≠0) :
    localSieveProduct z h ≤
      (2:ℝ)^((irredSuppK h).card+(allPlaces K 2).card)*universalMertensProduct K z := by
  let S := allPlaces K z
  let good (p : K[X]) := ¬ p∣h ∧ 1<residueUnitCount p
  let A := S.filter good
  let B := S.filter (fun p => ¬good p)
  let V := (2:ℝ)^((irredSuppK h).card+(allPlaces K 2).card)
  have comp (p : K[X]) (hp : p∈S) : (1/2:ℝ) ≤ 1-residueRecip p := by
    have d := (mem_allPlaces.mp hp).2.1.natDegree_pos
    have q : (2:ℝ)≤qK K := qK_cast_ge_two
    have Q : (2:ℝ)≤(qK K:ℝ)^p.natDegree := q.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ)≤qK K by linarith) d)
    unfold residueRecip
    have I : ((qK K:ℝ)^p.natDegree)⁻¹ ≤ (2:ℝ)⁻¹ := (inv_le_inv₀ (by positivity) (by norm_num)).mpr Q
    linarith
  have A0 : 0≤∏ p∈A, (1-residueRecip p) :=
    prod_nonneg (fun p hp => (by norm_num : (0:ℝ)≤1/2).trans (comp p (mem_filter.mp hp).1))
  have C : localSieveProduct z h ≤ ∏ p∈A, (1-residueRecip p) := by
    rw [localSieveProduct,sievePlaces_filter]
    refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · have one : (1:ℝ)<residueUnitCount p := by exact_mod_cast (mem_filter.mp hp).2.2
      unfold localDensity
      exact sub_nonneg.mpr (inv_lt_one_of_one_lt₀ one).le
    · have one : (1:ℝ)<residueUnitCount p := by exact_mod_cast (mem_filter.mp hp).2.2
      unfold localDensity residueRecip
      apply sub_le_sub_left
      apply (inv_le_inv₀ (pow_pos (qK_cast_pos (K:=K)) _) (by linarith)).mpr
      linarith [prime_phi_real (mem_filter.mp hp).1]
  have B1 : 1 ≤ V*(∏ p∈B, (1-residueRecip p)) := by
    have B0 : 0≤∏ p∈B, (1-residueRecip p) :=
      prod_nonneg (fun p hp => (by norm_num : (0:ℝ)≤1/2).trans (comp p (mem_filter.mp hp).1))
    have H : ((1/2:ℝ)^B.card) ≤ ∏ p∈B, (1-residueRecip p) := by
      rw [←prod_const]
      exact prod_le_prod₀ (fun _ _=>by norm_num) (fun p hp => comp p (mem_filter.mp hp).1)
    calc (1:ℝ) = (2:ℝ)^B.card*((1/2:ℝ)^B.card) := by
             rw [←mul_pow]; norm_num
         _ ≤ (2:ℝ)^B.card*(∏ p∈B,(1-residueRecip p)) := mul_le_mul_of_nonneg_left H (by positivity)
         _ ≤ _ := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (bad_count (z:=z) hn)) B0
  apply C.trans
  rw [universalMertensProduct,←prod_filter_mul_prod_filter_not S good]
  change _ ≤ V*((∏ p∈A,(1-residueRecip p))*(∏ p∈B,(1-residueRecip p)))
  calc _ = (∏ p∈A,(1-residueRecip p))*1 := by rw [mul_one]
       _ ≤ (∏ p∈A,(1-residueRecip p))*(V*(∏ p∈B,(1-residueRecip p))) :=
          mul_le_mul_of_nonneg_left B1 A0
       _ = _ := by ring

/-- Unconditional uniform normalized switched Selberg main term.
The remaining universal factor is the polynomial-ring Mertens product,
not an assumed dimension-one sieve function. -/
theorem switched_profile_mertens_reduction (z L : ℕ) (h : K[X]) (hn : h≠0) (hz : L<z) :
    |profile z L h * localSieveProduct z h - ((L:ℝ)+1)*universalMertensProduct K z| ≤
      (4*(2:ℝ)^(2*((irredSuppK h).card+(allPlaces K 2).card))*Real.exp (9*(32/7))) *
        universalMertensProduct K z := by
  let J := profile z L h
  let V := localSieveProduct z h
  let U := universalMertensProduct K z
  let C := (2:ℝ)^((irredSuppK h).card+(allPlaces K 2).card)
  let G := (eulerCorrection z h).eval 1
  have F : G*V=U := correction_eval_cancel z h
  change |J*V-((L:ℝ)+1)*U| ≤ _
  rw [←F,←mul_assoc,←sub_mul,abs_mul,abs_of_nonneg (localSieveProduct_nonneg z h)]
  calc _ ≤ (4*(correctionMajorant z h).eval (5/4))*V :=
          mul_le_mul_of_nonneg_right (actual_profile_finite_error z L h hz) (localSieveProduct_nonneg z h)
       _ ≤ (4*C*Real.exp (9*(32/7)))*V := by
          apply mul_le_mul_of_nonneg_right _ (localSieveProduct_nonneg z h)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (majorant_uniform z h hn) (by norm_num)
       _ ≤ (4*C*Real.exp (9*(32/7)))*(C*U) := by
          apply mul_le_mul_of_nonneg_left (localSieveProduct_le_universal z h hn) _
          dsimp [C]; positivity
       _ = _ := by
          change _ = (4*(2:ℝ)^(2*((irredSuppK h).card+(allPlaces K 2).card))*_)*U
          rw [two_mul,pow_add]
          dsimp [C]
          ring

end SuperPolyChar2.Part55SwitchProfile

#print axioms SuperPolyChar2.Part55SwitchProfile.profile_prefix
#print axioms SuperPolyChar2.Part55SwitchProfile.zeta_prefix
#print axioms SuperPolyChar2.Part55SwitchProfile.profile_correction_linear
#print axioms SuperPolyChar2.Part55SwitchProfile.majorant_uniform
#print axioms SuperPolyChar2.Part55SwitchProfile.switched_profile_mertens_reduction
