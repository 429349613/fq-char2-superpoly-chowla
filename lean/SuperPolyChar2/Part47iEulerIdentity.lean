import SuperPolyChar2.Part47cDirichletInput

/-! # Newton's recurrence from prime-power divisors on the monic layers -/

namespace SuperPolyChar2.Part47i

open Polynomial Finset UniqueFactorizationMonoid Char2Chowla.Part27a1
open Part47c
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

private theorem group_primes {j : ℕ} (hj : 0 < j) {F : K[X]} (hF : F ≠ 0) :
    (∑ d ∈ j.divisors, ∑ P ∈ monicIrredFinsetK K d, if P^(j/d) ∣ F then d else 0) =
    ∑ P ∈ irredSuppK F, if P.natDegree ∣ j ∧ P^(j/P.natDegree) ∣ F then P.natDegree else 0 := by
  classical
  symm
  rw [← sum_filter]
  let S := (irredSuppK F).filter (fun P => P.natDegree ∣ j ∧ P^(j/P.natDegree) ∣ F)
  change (∑ P ∈ S, P.natDegree) = _
  rw [← sum_fiberwise_of_maps_to (s:=S) (t:=j.divisors) (g:=Polynomial.natDegree)
    (fun P hp => Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2.1,hj.ne'⟩)]
  apply sum_congr rfl
  intro d hd
  obtain ⟨dvd,_⟩ := Nat.mem_divisors.mp hd
  have pos := Nat.pos_of_mem_divisors hd
  have expPos := Nat.div_pos (Nat.le_of_dvd hj dvd) pos
  rw [← sum_filter]
  have eq : S.filter (fun P => P.natDegree=d) =
      (monicIrredFinsetK K d).filter (fun P => P^(j/d) ∣ F) := by
    ext P
    simp only [S,mem_filter,mem_irredSuppK_iff hF,mem_monicIrredFinsetK]
    constructor
    · rintro ⟨⟨⟨hm,hi,_⟩,_,hp⟩,hdeg⟩
      exact ⟨⟨hm,hdeg,hi⟩,hdeg ▸ hp⟩
    · rintro ⟨⟨hm,hdeg,hi⟩,hp⟩
      exact ⟨⟨⟨hm,hi,(dvd_pow_self P expPos.ne').trans hp⟩,hdeg ▸ dvd,hdeg ▸ hp⟩,hdeg⟩
  rw [eq]
  apply sum_congr rfl
  intro P hP
  exact (mem_monicIrredFinsetK.mp (mem_filter.mp hP).1).2.1

omit [Fintype K] in
private theorem power_marks {F P : K[X]} (hm : F.Monic) (hp : P ∈ irredSuppK F) :
    (∑ j ∈ Icc 1 F.natDegree,
        if P.natDegree ∣ j ∧ P^(j/P.natDegree) ∣ F then P.natDegree else 0) =
      multK F P * P.natDegree := by
  classical
  have pm := monic_of_mem_irredSuppK hp
  have pp := prime_of_mem_irredSuppK hp
  have pos := (irreducible_of_mem_irredSuppK hp).natDegree_pos
  have count (k : ℕ) := pow_dvd_iff_multK_le pm pp hm.ne_zero k
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 1
  rw [← show (Icc 1 (multK F P)).card = multK F P by rw [Nat.card_Icc]; omega]
  symm
  refine card_bij (fun k _ => k*P.natDegree) ?_ ?_ ?_
  · intro k hk
    obtain ⟨low,high⟩ := mem_Icc.mp hk
    have powdvd := (count k).mpr high
    have hd := natDegree_le_of_dvd powdvd hm.ne_zero
    rw [pm.natDegree_pow] at hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos low pos,hd⟩,
      dvd_mul_left .., by rwa [Nat.mul_div_cancel _ pos]⟩
  · intro i _ k _ he
    exact Nat.eq_of_mul_eq_mul_right pos he
  · intro j hj
    obtain ⟨hi,div,powdvd⟩ := mem_filter.mp hj
    refine ⟨j/P.natDegree,mem_Icc.mpr ⟨?_,(count _).mp powdvd⟩,Nat.div_mul_cancel div⟩
    exact Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hi).1 div) pos

/-- Counting all powers of each monic irreducible divisor with weight its
degree gives the degree of the polynomial. Repeated factors are counted
with their full multiplicity. -/
theorem prime_power_degree {F : K[X]} (hm : F.Monic) :
    (∑ j ∈ Icc 1 F.natDegree, ∑ d ∈ j.divisors, ∑ P ∈ monicIrredFinsetK K d,
      if P^(j/d) ∣ F then d else 0) = F.natDegree := by
  classical
  rw [sum_congr rfl (fun j hj => group_primes (mem_Icc.mp hj).1 hm.ne_zero),sum_comm]
  rw [sum_congr rfl (fun P hp => power_marks hm hp)]
  conv_rhs => rw [monic_eq_prod_irredSuppK hm]
  rw [natDegree_prod_of_monic _ _ (fun _ hp => (monic_of_mem_irredSuppK hp).pow _)]
  exact sum_congr rfl fun _ hp => ((monic_of_mem_irredSuppK hp).natDegree_pow _).symm

/-- Multiplication by a monic divisor transports the entire cofactor
layer without changing the counting measure. -/
private theorem divisor_sum {m b : K[X]} (χ : PolynomialCharacter m) (hb : b.Monic)
    {j n : ℕ} (dj : b.natDegree=j) (hjn : j≤n) :
    (∑ F : MonicDegK K n, if b ∣ F.1 then χ.value F.1 else 0) =
      χ.value b * χ.monicSum (n-j) := by
  classical
  let lift (a : MonicDegK K (n-j)) : MonicDegK K n :=
    ⟨b*a.1,hb.mul a.2.1,by rw [hb.natDegree_mul a.2.1,dj,a.2.2];omega⟩
  have inj : Function.Injective lift := fun _ _ h =>
    Subtype.ext (mul_left_cancel₀ hb.ne_zero (congrArg Subtype.val h))
  have heq : univ.filter (fun F : MonicDegK K n => b ∣ F.1) = univ.image lift := by
    ext F
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨a,ha⟩
      have am := Monic.of_mul_monic_left hb (ha ▸ F.2.1)
      have deg := F.2.2
      rw [ha,hb.natDegree_mul am,dj] at deg
      exact ⟨⟨a,am,by omega⟩,Subtype.ext ha.symm⟩
    · rintro ⟨a,rfl⟩
      exact dvd_mul_right ..
  rw [← sum_filter,heq,sum_image inj.injOn,PolynomialCharacter.monicSum,mul_sum]
  exact sum_congr rfl fun a _ => χ.value.map_mul b a.1

/-- Exact coefficient identity for a polynomial character, including
principal and imprimitive characters. -/
theorem monicSum_recurrence {m : K[X]} (χ : PolynomialCharacter m) (n : ℕ) :
    (n:ℂ)*χ.monicSum n = ∑ j ∈ Icc 1 n, χ.eulerTrace j * χ.monicSum (n-j) := by
  classical
  calc
    _ = ∑ F : MonicDegK K n, ∑ j ∈ Icc 1 n, ∑ d ∈ j.divisors,
        ∑ P ∈ monicIrredFinsetK K d, if P^(j/d) ∣ F.1 then (d:ℂ)*χ.value F.1 else 0 := by
      rw [PolynomialCharacter.monicSum,mul_sum]
      apply sum_congr rfl
      intro F _
      have H := prime_power_degree F.2.1
      rw [F.2.2] at H
      have HC := congrArg (Nat.cast : ℕ→ℂ) H
      simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero] at HC
      rw [← HC]
      simp only [sum_mul,ite_mul,zero_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [PolynomialCharacter.eulerTrace,sum_mul,sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [sum_mul,sum_comm]
      apply sum_congr rfl
      intro P hP
      obtain ⟨hp,hdeg,_⟩ := mem_monicIrredFinsetK.mp hP
      have powerDeg : (P^(j/d)).natDegree=j := by
        rw [hp.natDegree_pow,hdeg,Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1]
      have H := divisor_sum χ (hp.pow (j/d)) powerDeg (mem_Icc.mp hj).2
      calc _ = (d:ℂ) * ∑ F : MonicDegK K n, if P^(j/d) ∣ F.1 then χ.value F.1 else 0 := by
                 simp only [mul_sum,mul_ite,mul_zero]
           _ = _ := by rw [H,map_pow,mul_assoc]

end SuperPolyChar2.Part47i
