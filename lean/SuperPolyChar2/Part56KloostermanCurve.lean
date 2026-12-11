import SuperPolyChar2.Part43aPrimeComposition

/-! # The characteristic-two Kloosterman sum is an exact cubic point-count error -/
namespace SuperPolyChar2.Part56KloostermanCurve
open Finset Char2Chowla.Part27a1 Char2Chowla.Part1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def ellipticCount (c : K) : ℕ :=
  1 + ∑ u : K, ((univ : Finset K).filter (fun v=>v^2+u*v=u^3+c)).card

def kloosterman (a b : K) : ℤ :=
  ∑ x : {x : K // x≠0}, signZ2 (trK (a*x.val+b/x.val))

theorem as_fibre_card (t : K) :
    ((univ : Finset K).filter (fun y=>y^2+y=t)).card =
      if trK t=0 then 2 else 0 := by
  have H := Char2Chowla.Part18b2.artin_schreier_surj_ker_tr trK trK_sq trK_ne_zero t
  by_cases z : trK t=0
  · obtain ⟨w,hw⟩ := H.mp z
    have E : (univ.filter (fun y : K=>y^2+y=t))={w,w+1} := by
      ext y
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,←hw]
      constructor
      · intro h
        have e : (y+w)*(y+w+1)=0 := by
          have H' : (y+w)*(y+w+1)=(y^2+y)+(w^2+w) := by
            have two : (2:K)=0 := CharP.cast_eq_zero K 2
            linear_combination (y*w)*two
          rw [H',h,CharTwo.add_self_eq_zero]
        rcases mul_eq_zero.mp e with e|e
        · left
          have r : y= -w := eq_neg_of_add_eq_zero_left e
          simpa only [CharTwo.neg_eq] using r
        · right
          have r : y= -(w+1) := eq_neg_of_add_eq_zero_left (by rwa [←add_assoc])
          simpa only [CharTwo.neg_eq] using r
      · rintro (rfl|rfl)
        · rfl
        · rw [CharTwo.add_sq]
          have one : (1:K)^2=1 := by simp
          rw [one]
          calc _ = w^2+w+((1:K)+1) := by ring
            _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]
    have hne : w≠w+1 := by
      intro h
      have e : (0:K)=1 := add_left_cancel (by simpa only [add_zero] using h : w+0=w+1)
      exact zero_ne_one e
    rw [ite_eq_left z,E,card_insert_of_notMem (by simpa only [mem_singleton] using hne),card_singleton]
  · have E : (univ.filter (fun y : K=>y^2+y=t))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact z (H.mpr ⟨y,(mem_filter.mp hy).2⟩)
    simp [z,E]

/-- The correct affine substitution is u=a*x, V=u*y+ab.
The curve parameter on this model is (ab)^2. -/
def scaled_fibre_equiv (c u : K) (hu : u≠0) :
    {y : K // y^2+y=u+c/u} ≃ {v : K // v^2+u*v=u^3+c^2} := by
  have uc : u^2*(c/u)=u*c := by field_simp
  have F (y : K) : (u*y+c)^2+u*(u*y+c) =
      u^2*(y^2+y)+u*c+c^2 := by
    rw [CharTwo.add_sq,mul_pow]
    ring
  have iff' (y : K) : (u*y+c)^2+u*(u*y+c)=u^3+c^2 ↔ y^2+y=u+c/u := by
    rw [F]
    constructor
    · intro h
      apply mul_left_cancel₀ (pow_ne_zero 2 hu)
      simp only [mul_add,uc]
      linear_combination h - u*c*(CharP.cast_eq_zero K 2)
    · intro h
      rw [h,mul_add,uc]
      linear_combination u*c*(CharP.cast_eq_zero K 2)
  refine ⟨fun y=>⟨u*y.val+c,(iff' y.val).mpr y.property⟩,
    fun v=>⟨(v.val+c)/u,?_⟩,?_ ,?_⟩
  · apply (iff' _).mp
    have E : u*((v.val+c)/u)+c=v.val := by
      rw [mul_div_cancel₀ _ hu,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    simpa only [E] using v.property
  · intro y
    apply Subtype.ext
    change (u*y.val+c+c)/u=y.val
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
    exact mul_div_cancel_left₀ _ hu
  · intro v
    apply Subtype.ext
    change u*((v.val+c)/u)+c=v.val
    rw [mul_div_cancel₀ _ hu,add_assoc,CharTwo.add_self_eq_zero,add_zero]

/-- The degree-form discriminant requires no analytic estimates.
Instantiating the integer degree form at (−t,2) gives the sharp bound. -/
theorem hasse_degree_discriminant (t q : ℤ)
    (quad : ∀ m n : ℤ, 0≤m^2+t*m*n+q*n^2) : t^2≤4*q := by
  have h := quad (-t) 2
  nlinarith only [h]

private def cube_fibre_square_equiv (u c : K) :
    {v : K // v^2+u*v=u^3+c} ≃ {v : K // v^2+(frobEquivK u)*v=(frobEquivK u)^3+frobEquivK c} := by
  let e : K ≃+* K := frobEquivK
  apply Equiv.subtypeEquiv e.toEquiv
  intro v
  change v^2+u*v=u^3+c ↔ (e v)^2+e u*e v=(e u)^3+e c
  constructor
  · intro h
    exact (by simpa only [map_add,map_mul,map_pow] using congrArg e h)
  · intro h
    apply e.injective
    simpa only [map_add,map_mul,map_pow] using h

theorem elliptic_frobenius (c : K) : ellipticCount (frobEquivK c)=ellipticCount c := by
  unfold ellipticCount
  congr 1
  symm
  apply Fintype.sum_equiv (frobEquivK (K:=K)).toEquiv
  intro u
  change ((univ : Finset K).filter (fun v=>v^2+u*v=u^3+c)).card =
    ((univ : Finset K).filter (fun v=>v^2+frobEquivK u*v=(frobEquivK u)^3+frobEquivK c)).card
  simpa only [Fintype.card_subtype] using Fintype.card_congr (cube_fibre_square_equiv u c)

private theorem as_fibre_int (t : K) :
    (((univ : Finset K).filter (fun y=>y^2+y=t)).card:ℤ)= 1+signZ2 (trK t) := by
  rw [as_fibre_card]
  rcases (by decide : ∀ v : ZMod 2, v=0 ∨ v=1) (trK t) with h|h
  · simp [h,signZ2_zero]
  · simp [h,signZ2_one]

/-- The signed Kloosterman count for x↦x+c/x is #E_c - q - 1.
The opposite sign convention gives q+1-#E_c and the same bound. -/
theorem normalized_kloosterman_point_error (c : K) :
    kloosterman 1 c = (ellipticCount c:ℤ) - Fintype.card K - 1 := by
  have ez : (frobEquivK c)=c^2 := rfl
  rw [←elliptic_frobenius c,ez]
  let cnt (u : K) := ((univ : Finset K).filter (fun v=>v^2+u*v=u^3+c^2)).card
  have f0 : cnt 0=1 := by
    have E : (univ.filter (fun v : K=>v^2+(0:K)*v=(0:K)^3+c^2))={c} := by
      ext v
      simp only [mem_filter,mem_univ,true_and,zero_mul,add_zero,zero_pow (by decide : (3:ℕ)≠0),
        zero_add,mem_singleton]
      exact ⟨fun h=>(frobEquivK (K:=K)).injective (show frobEquivK v=frobEquivK c from h),
        fun h=>h ▸ rfl⟩
    change (univ.filter _).card=_
    rw [E,card_singleton]
  have f1 (u : K) (hu : u≠0) : (cnt u:ℤ)=1+signZ2 (trK (u+c/u)) := by
    have D := Fintype.card_congr (scaled_fibre_equiv c u hu)
    change Fintype.card {y : K // y^2+y=u+c/u} =
      Fintype.card {v : K // v^2+u*v=u^3+c^2} at D
    simp only [Fintype.card_subtype] at D
    change (cnt u:ℤ) = _
    rw [show cnt u=(univ.filter (fun y : K=>y^2+y=u+c/u)).card from D.symm]
    exact as_fibre_int _
  change (∑ x : {x : K // x≠0},signZ2 (trK (1*x.val+c/x.val))) =
    ((1+∑ u : K,cnt u:ℕ):ℤ)-Fintype.card K-1
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_sum,←sum_erase_add univ _ (mem_univ (0:K)),f0,Nat.cast_one]
  rw [Finset.sum_subtype (p:=fun u : K=>u≠0) (univ.erase 0) (fun u=>by simp)
    (fun u=> (cnt u:ℤ))]
  simp only [one_mul]
  have S : (∑ u : {x : K // x≠0}, (cnt u.val:ℤ)) =
      ∑ u : {x : K // x≠0}, (1+signZ2 (trK (u.val+c/u.val))) := by
    apply sum_congr rfl
    intro u _
    exact f1 u.val u.property
  rw [S,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  have C : Fintype.card {u : K // u≠0}=Fintype.card K-1 := by
    rw [Fintype.card_subtype]
    have E : univ.filter (fun u : K=>u≠0)=univ.erase 0 := by ext u; simp
    rw [E,card_erase_of_mem (mem_univ _),card_univ]
  have cardpos : 1≤Fintype.card K := by exact Fintype.card_pos
  rw [card_univ,C,Nat.cast_sub cardpos,Nat.cast_one]
  ring

/-- Scaling the nonzero variable by a reduces the general Kloosterman
sum to the one-parameter model c=ab. -/
theorem scale_kloosterman {a : K} (ha : a≠0) (b : K) :
    kloosterman a b=kloosterman 1 (a*b) := by
  unfold kloosterman
  let e : {x : K // x≠0} ≃ {x : K // x≠0} :=
    ⟨fun x=>⟨a*x.val,mul_ne_zero ha x.property⟩,
      fun u=>⟨u.val/a,div_ne_zero u.property ha⟩,
      fun x=>Subtype.ext (mul_div_cancel_left₀ _ ha),
      fun u=>Subtype.ext (mul_div_cancel₀ _ ha)⟩
  apply Fintype.sum_equiv e
  intro x
  change signZ2 (trK (a*x.val+b/x.val)) =
    signZ2 (trK (1*(a*x.val)+(a*b)/(a*x.val)))
  rw [one_mul,mul_div_mul_left _ _ ha]

theorem kloosterman_point_error {a : K} (ha : a≠0) (b : K) :
    kloosterman a b=(ellipticCount (a*b):ℤ)-Fintype.card K-1 := by
  rw [scale_kloosterman ha,normalized_kloosterman_point_error]

end
end SuperPolyChar2.Part56KloostermanCurve
#print axioms SuperPolyChar2.Part56KloostermanCurve.as_fibre_card
#print axioms SuperPolyChar2.Part56KloostermanCurve.scaled_fibre_equiv
#print axioms SuperPolyChar2.Part56KloostermanCurve.hasse_degree_discriminant
#print axioms SuperPolyChar2.Part56KloostermanCurve.kloosterman_point_error

