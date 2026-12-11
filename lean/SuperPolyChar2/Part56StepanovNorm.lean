import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic
import SuperPolyChar2.Part56StepanovBudget

/-! # Dimension-free degree and nonvanishing of a binary quadratic norm -/
namespace SuperPolyChar2.Part56StepanovNorm

open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

private theorem add_degree_of_lt {a b : RatFunc K} (h : b.intDegree < a.intDegree)
    (ha : a ≠ 0) : a+b ≠ 0 ∧ (a+b).intDegree = a.intDegree := by
  have hab : a+b ≠ 0 := by
    intro H
    have A : a = -b := eq_neg_of_add_eq_zero_left H
    have B := congrArg RatFunc.intDegree A
    rw [RatFunc.intDegree_neg] at B
    omega
  have H := RatFunc.intDegree_add_le hab
  have E : (a+b)+(-b)=a := by ring
  have h' : (a+b)+(-b) ≠ 0 := by rwa [E]
  have H' := RatFunc.intDegree_add_le h'
  rw [E,RatFunc.intDegree_neg] at H'
  constructor
  · exact hab
  · rw [max_eq_left h.le] at H
    by_contra hh
    have Y : (a+b).intDegree < a.intDegree := by omega
    exact (not_lt_of_ge H') (max_lt Y h)

def norm (f : RatFunc K) (p : RatFunc K × RatFunc K) : RatFunc K :=
  p.1^2+p.1*p.2+f*p.2^2

theorem norm_degree_both {f A B : RatFunc K} (hf : f.intDegree=1)
    (hA : A ≠ 0) (hB : B ≠ 0) :
    norm f (A,B) ≠ 0 ∧ (norm f (A,B)).intDegree =
      max (2*A.intDegree) (2*B.intDegree+1) := by
  have hf0 : f ≠ 0 := by intro h; simp [h] at hf
  have dA : (A^2).intDegree=2*A.intDegree := by
    rw [sq,RatFunc.intDegree_mul hA hA]; omega
  have dB : (f*B^2).intDegree=2*B.intDegree+1 := by
    rw [RatFunc.intDegree_mul hf0 (pow_ne_zero _ hB),sq,RatFunc.intDegree_mul hB hB,hf]
    omega
  have dC := RatFunc.intDegree_mul hA hB
  have h : 2*A.intDegree ≠ 2*B.intDegree+1 := by omega
  have hcross : A.intDegree+B.intDegree < max (2*A.intDegree) (2*B.intDegree+1) := by
    rcases lt_or_gt_of_ne h with hh|hh
    · rw [max_eq_right hh.le]; omega
    · rw [max_eq_left hh.le]; omega
  have H : A^2+f*B^2≠0 ∧ (A^2+f*B^2).intDegree =
      max (2*A.intDegree) (2*B.intDegree+1) := by
    rcases lt_or_gt_of_ne h with hh|hh
    · rw [add_comm,max_eq_right hh.le]
      exact (add_degree_of_lt (by rwa [dA,dB]) (mul_ne_zero hf0 (pow_ne_zero _ hB))).imp_right
        fun e=>e.trans dB
    · rw [max_eq_left hh.le]
      exact (add_degree_of_lt (by rwa [dA,dB]) (pow_ne_zero _ hA)).imp_right
        fun e=>e.trans dA
  have J := add_degree_of_lt (a:=A^2+f*B^2) (b:=A*B)
    (by rw [H.2,dC]; exact hcross) H.1
  simpa only [norm,add_assoc,add_comm,add_left_comm,H.2] using J

/-- In usual infinity valuation convention, the leading orders are
2v(A) and 2v(B)−1. The cross term has larger valuation. -/
theorem infinity_value {f A B : RatFunc K} (hf : f.intDegree=1) (hA : A≠0) (hB : B≠0) :
    -(norm f (A,B)).intDegree = min (2*(-A.intDegree)) (2*(-B.intDegree)-1) := by
  rw [(norm_degree_both hf hA hB).2]
  by_cases h : 2*A.intDegree ≤ 2*B.intDegree+1
  · rw [max_eq_right h,min_eq_right (by omega)]; ring
  · rw [max_eq_left (by omega),min_eq_left (by omega)]; ring

theorem norm_degree_left {f A : RatFunc K} (hA : A≠0) :
    (norm f (A,0)).intDegree=2*A.intDegree := by
  simp only [norm,mul_zero,zero_pow (by decide : 2≠0),add_zero,sq,RatFunc.intDegree_mul hA hA]
  omega

theorem norm_degree_right {f B : RatFunc K} (hf : f.intDegree=1) (hB : B≠0) :
    (norm f (0,B)).intDegree=2*B.intDegree+1 := by
  have hf0 : f ≠ 0 := by intro h; simp [h] at hf
  change (0^2+0*B+f*B^2).intDegree=_
  rw [zero_pow (by decide : 2≠0),zero_mul,zero_add,zero_add,
    RatFunc.intDegree_mul hf0 (pow_ne_zero _ hB),sq,RatFunc.intDegree_mul hB hB,hf]
  omega

theorem norm_ne_zero {f : RatFunc K} (hf : f.intDegree=1)
    {p : RatFunc K × RatFunc K} (hp : p≠0) : norm f p≠0 := by
  obtain ⟨A,B⟩ := p
  by_cases hA : A=0
  · subst A
    have hB : B≠0 := fun h=>hp (by simp [h])
    have hf0 : f ≠ 0 := by intro h; simp [h] at hf
    simpa [norm] using mul_ne_zero hf0 (pow_ne_zero 2 hB)
  · by_cases hB : B=0
    · subst B; simpa [norm] using pow_ne_zero 2 hA
    · exact (norm_degree_both hf hA hB).1

theorem coord_le {f : RatFunc K} (hf : f.intDegree=1) (p : RatFunc K × RatFunc K) :
    (p.1≠0 → 2*p.1.intDegree≤(norm f p).intDegree) ∧
    (p.2≠0 → 2*p.2.intDegree+1≤(norm f p).intDegree) := by
  obtain ⟨A,B⟩ := p
  constructor
  · intro hA
    by_cases hB : B=0
    · subst B; exact (norm_degree_left hA).ge
    · rw [(norm_degree_both hf hA hB).2]; exact le_max_left _ _
  · intro hB
    by_cases hA : A=0
    · subst A; exact (norm_degree_right hf hB).ge
    · rw [(norm_degree_both hf hA hB).2]; exact le_max_right _ _

section Pair

variable [CharP K 2]

private def degLE (a : RatFunc K) (n : ℤ) : Prop := a=0 ∨ a.intDegree≤n

omit [CharP K 2] in
private theorem degLE.add {a b : RatFunc K} {n : ℤ}
    (h : degLE a n) (g : degLE b n) : degLE (a+b) n := by
  rcases h with h|h <;> rcases g with g|g
  · simp [degLE,h,g]
  · simp only [h,zero_add]; exact Or.inr g
  · simp only [g,add_zero]; exact Or.inr h
  · by_cases hz : a+b=0
    · exact Or.inl hz
    · exact Or.inr ((RatFunc.intDegree_add_le hz).trans (max_le h g))

theorem norm_add {f : RatFunc K} (p q : RatFunc K × RatFunc K) :
    norm f (p+q) = norm f p + (norm f q+p.1*q.2+p.2*q.1) := by
  dsimp [norm]
  have htwo : (2 : RatFunc K) = 0 := CharP.cast_eq_zero _ 2
  linear_combination htwo*(p.1*q.1+f*p.2*q.2)

/-- A uniquely larger norm degree in a pair sum cannot be canceled. -/
theorem norm_add_dominant {f : RatFunc K} (hf : f.intDegree=1)
    {p q : RatFunc K × RatFunc K} (hp : p≠0) (_hq : q≠0)
    (hh : (norm f q).intDegree < (norm f p).intDegree) :
    p+q≠0 ∧ (norm f (p+q)).intDegree=(norm f p).intDegree := by
  let M := (norm f p).intDegree
  have hb : degLE (norm f q) (M-1) := Or.inr (by dsimp [M]; omega)
  have hC : degLE (p.1*q.2) (M-1) := by
    by_cases hp1 : p.1=0
    · simp [degLE,hp1]
    by_cases hq2 : q.2=0
    · simp [degLE,hq2]
    have hp' := (coord_le hf p).1 hp1
    have hq' := (coord_le hf q).2 hq2
    right
    rw [RatFunc.intDegree_mul hp1 hq2]
    dsimp [M]
    omega
  have hD : degLE (p.2*q.1) (M-1) := by
    by_cases hp2 : p.2=0
    · simp [degLE,hp2]
    by_cases hq1 : q.1=0
    · simp [degLE,hq1]
    have hp' := (coord_le hf p).2 hp2
    have hq' := (coord_le hf q).1 hq1
    right
    rw [RatFunc.intDegree_mul hp2 hq1]
    dsimp [M]
    omega
  have H := (hb.add hC).add hD
  have hN : norm f (p+q) ≠ 0 ∧ (norm f (p+q)).intDegree=M := by
    rw [norm_add]
    rcases H with h|h
    · rw [h,add_zero]; exact ⟨norm_ne_zero hf hp,rfl⟩
    · exact add_degree_of_lt (show _ < M by omega) (norm_ne_zero hf hp)
  exact ⟨fun h => hN.1 (by simp [h,norm]),hN.2⟩

/-- Pair multiplication with the relation y²+y=f. -/
def mulPair (f : RatFunc K) (p q : RatFunc K × RatFunc K) : RatFunc K × RatFunc K :=
  (p.1*q.1+f*p.2*q.2,p.1*q.2+p.2*q.1+p.2*q.2)

theorem norm_mul (f : RatFunc K) (p q : RatFunc K × RatFunc K) :
    norm f (mulPair f p q) = norm f p * norm f q := by
  dsimp [norm,mulPair]
  have htwo : (2 : RatFunc K) = 0 := CharP.cast_eq_zero _ 2
  linear_combination htwo*(2*p.1*q.1*f*p.2*q.2 +
    p.1*f*p.2*q.2^2+q.1*f*p.2^2*q.2+f*p.2^2*q.2^2)

theorem norm_mul_degree {f : RatFunc K} (hf : f.intDegree=1)
    {p q : RatFunc K × RatFunc K} (hp : p≠0) (hq : q≠0) :
    mulPair f p q≠0 ∧ (norm f (mulPair f p q)).intDegree =
      (norm f p).intDegree + (norm f q).intDegree := by
  have h1 := norm_ne_zero hf hp
  have h2 := norm_ne_zero hf hq
  constructor
  · intro h
    exact (mul_ne_zero h1 h2) (by rw [←norm_mul,h]; simp [norm])
  · rw [norm_mul,RatFunc.intDegree_mul h1 h2]

def powPair (f : RatFunc K) (p : RatFunc K × RatFunc K) : ℕ → RatFunc K × RatFunc K
  | 0 => (1,0)
  | n+1 => mulPair f p (powPair f p n)

theorem norm_pow_degree {f : RatFunc K} (hf : f.intDegree=1)
    {p : RatFunc K × RatFunc K} (hp : p≠0) (n : ℕ) :
    powPair f p n≠0 ∧ (norm f (powPair f p n)).intDegree =
      (n:ℤ)*(norm f p).intDegree := by
  induction n with
  | zero => simp [powPair,norm]
  | succ n ih =>
    have H := norm_mul_degree hf hp ih.1
    rw [powPair]
    refine ⟨H.1,?_⟩
    rw [H.2,ih.2,Nat.cast_succ,add_mul,one_mul,add_comm]

def lowPair (i : ℕ) (k : Fin 2) : RatFunc K × RatFunc K :=
  if k=0 then (RatFunc.X^i,0) else (0,RatFunc.X^i)

omit [CharP K 2] in
theorem norm_low_degree {f : RatFunc K} (hf : f.intDegree=1) (i : ℕ) (k : Fin 2) :
    lowPair (K:=K) i k ≠ 0 ∧ (norm f (lowPair i k)).intDegree=2*(i:ℤ)+k.val := by
  have hx : (RatFunc.X^i:RatFunc K) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hd : (RatFunc.X^i:RatFunc K).intDegree=i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,RatFunc.intDegree_mul (pow_ne_zero _ RatFunc.X_ne_zero) RatFunc.X_ne_zero,
        ih (pow_ne_zero _ RatFunc.X_ne_zero),RatFunc.intDegree_X,Nat.cast_succ]
  unfold lowPair
  by_cases h : k=0
  · subst k
    rw [ite_eq_left rfl]
    refine ⟨by simpa using hx,?_⟩
    rw [norm_degree_left hx,hd]; simp
  · rw [ite_eq_right h]
    have hk : k.val=1 := by
      have H := k.isLt
      have J : k.val ≠ 0 := fun he=>h (Fin.ext he)
      omega
    refine ⟨by simpa using hx,?_⟩
    rw [norm_degree_right hf hx,hd,hk]; rfl

theorem norm_aux_monomial_degree {f : RatFunc K} (hf : f.intDegree=1) (i : ℕ)
    (k : Fin 2) (n : ℕ) {p : RatFunc K × RatFunc K} (hp : p≠0) :
    mulPair f (lowPair i k) (powPair f p n)≠0 ∧
      (norm f (mulPair f (lowPair i k) (powPair f p n))).intDegree =
        2*(i:ℤ)+k.val+(n:ℤ)*(norm f p).intDegree := by
  have L := norm_low_degree hf i k
  have P := norm_pow_degree hf hp n
  have H := norm_mul_degree hf L.1 P.1
  rwa [L.2,P.2] at H

theorem sum_distinct_norm_degree {f : RatFunc K} (hf : f.intDegree=1)
    {ι : Type*} (s : Finset ι) (P : ι → RatFunc K × RatFunc K)
    (hs : s.Nonempty) (hn : ∀ i∈s, P i≠0)
    (distinct : ∀ i∈s, ∀ j∈s, i≠j → (norm f (P i)).intDegree ≠ (norm f (P j)).intDegree) :
    ∃ i∈s, (∑ j∈s, P j)≠0 ∧
      (norm f (∑ j∈s,P j)).intDegree=(norm f (P i)).intDegree ∧
      ∀ j∈s, (norm f (P j)).intDegree≤(norm f (P i)).intDegree := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert t s ht ih =>
    have hT : P t≠0 := hn t (mem_insert_self _ _)
    rw [sum_insert ht]
    by_cases H : s.Nonempty
    · obtain ⟨i,hi,hzero,hd,hm⟩ := ih H
        (fun i hi => hn _ (mem_insert_of_mem hi))
        (fun i hi j hj => distinct _ (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
      have neq : (norm f (P t)).intDegree ≠ (norm f (∑ j∈s,P j)).intDegree := by
        rw [hd]
        exact distinct _ (mem_insert_self _ _) _ (mem_insert_of_mem hi) (fun e => ht (e ▸ hi))
      rcases lt_or_gt_of_ne neq with h|h
      · rw [add_comm]
        obtain ⟨h0,h1⟩ := norm_add_dominant hf hzero hT h
        refine ⟨i,mem_insert_of_mem hi,h0,h1.trans hd,?_⟩
        intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · omega
        · exact hm _ hj
      · obtain ⟨h0,h1⟩ := norm_add_dominant hf hT hzero h
        refine ⟨t,mem_insert_self _ _,h0,h1,?_⟩
        intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · exact le_rfl
        · exact (hm _ hj).trans (hd ▸ h.le)
    · rw [Finset.not_nonempty_iff_eq_empty.mp H] at *
      simp only [insert_empty, sum_empty,add_zero] at *
      exact ⟨t,mem_singleton_self _,hT,rfl,fun j hj=> by simp [mem_singleton.mp hj]⟩

/-- Stepanov linear independence of the low pairs over q-th powers,
with the exact degree of the unique highest surviving summand. -/
theorem auxiliary_norm_degree_exists {f : RatFunc K} (hf : f.intDegree=1)
    {A q : ℕ} (hq : 2*(A+1)=q)
    (P : Fin (A+1) × Fin 2 → RatFunc K × RatFunc K)
    (hp : ∃ j, P j≠0) :
    let amb := (∑ j : Fin (A+1) × Fin 2, if P j=0 then 0 else
      mulPair f (lowPair j.1.val j.2) (powPair f (P j) q))
    ∃ i, P i≠0 ∧ norm f amb ≠ 0 ∧
      (norm f amb).intDegree=2*(i.1.val:ℤ)+i.2.val+(q:ℤ)*(norm f (P i)).intDegree := by
  dsimp only
  classical
  let V := (univ : Finset (Fin (A+1) × Fin 2)).filter fun j => P j≠0
  let Q := fun j : Fin (A+1) × Fin 2 =>
    mulPair f (lowPair j.1.val j.2) (powPair f (P j) q)
  have hV : V.Nonempty := by
    obtain ⟨j,hj⟩ := hp
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have w (j) (hj : j∈V) := norm_aux_monomial_degree hf j.1.val j.2 q (mem_filter.mp hj).2
  obtain ⟨i,hi,h0,hdeg,_⟩ := sum_distinct_norm_degree hf V Q hV (fun j hj => (w j hj).1) (by
    intro i hi j hj hij
    rw [(w i hi).2,(w j hj).2]
    intro eq
    have H := Part56StepanovBudget.weighted_order_separation
      (q:=(q:ℤ)) (A:=(A:ℤ)) (i:=(i.1.val:ℤ)) (j:=(j.1.val:ℤ))
      (k:=(i.2.val:ℤ)) (l:=(j.2.val:ℤ)) (u:=-(norm f (P i)).intDegree)
      (v:=-(norm f (P j)).intDegree)
      (by exact_mod_cast (show 2*A+1<q by omega))
      ⟨by positivity,by exact_mod_cast (Nat.lt_succ_iff.mp i.1.isLt)⟩
      ⟨by positivity,by exact_mod_cast (Nat.lt_succ_iff.mp j.1.isLt)⟩
      ⟨by positivity,by exact_mod_cast (show i.2.val≤1 by omega)⟩
      ⟨by positivity,by exact_mod_cast (show j.2.val≤1 by omega)⟩
      (by linear_combination -eq)
    apply hij
    exact Prod.ext (Fin.ext (by exact_mod_cast H.1)) (Fin.ext (by exact_mod_cast H.2.1)))
  have E : (∑ j : Fin (A+1) × Fin 2, if P j=0 then 0 else Q j) = ∑ j∈V, Q j := by
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases h : P j=0 <;> simp [h]
  rw [E]
  exact ⟨i,(mem_filter.mp hi).2,norm_ne_zero hf h0,hdeg.trans (w i hi).2⟩

theorem auxiliary_norm_nonzero {f : RatFunc K} (hf : f.intDegree=1)
    {A q : ℕ} (hq : 2*(A+1)=q)
    (P : Fin (A+1) × Fin 2 → RatFunc K × RatFunc K)
    (hp : ∃ j, P j≠0) :
    norm f (∑ j : Fin (A+1) × Fin 2, if P j=0 then 0 else
      mulPair f (lowPair j.1.val j.2) (powPair f (P j) q)) ≠ 0 := by
  obtain ⟨i,hi,h0,hdeg⟩ := auxiliary_norm_degree_exists hf hq P hp
  exact h0

theorem auxiliary_norm_degree_upper {f : RatFunc K} (hf : f.intDegree=1)
    {A q B : ℕ} (hq : 2*(A+1)=q)
    (P : Fin (A+1) × Fin 2 → RatFunc K × RatFunc K)
    (hp : ∃ j, P j≠0)
    (hB : ∀ j, P j≠0 → (norm f (P j)).intDegree≤2*(B:ℤ)+1) :
    (norm f (∑ j : Fin (A+1) × Fin 2, if P j=0 then 0 else
      mulPair f (lowPair j.1.val j.2) (powPair f (P j) q))).intDegree ≤
        2*(A:ℤ)+1+(q:ℤ)*(2*(B:ℤ)+1) := by
  obtain ⟨i,hi,h0,hdeg⟩ := auxiliary_norm_degree_exists hf hq P hp
  rw [hdeg]
  have h1 : (i.1.val:ℤ)≤A := by exact_mod_cast (Nat.lt_succ_iff.mp i.1.isLt)
  have h2 : (i.2.val:ℤ)≤1 := by exact_mod_cast (show i.2.val≤1 by omega)
  have h3 := mul_le_mul_of_nonneg_left (hB i hi) (show (0:ℤ)≤q by positivity)
  omega


end Pair

section Cleared

private theorem poly_map_ne_zero {P : K[X]} (hp : P≠0) :
    algebraMap K[X] (RatFunc K) P≠0 := by
  exact fun h=> hp ((IsFractionRing.injective K[X] (RatFunc K)) (by simpa using h))

def clearedNorm (U D A B : K[X]) : K[X] := D*(A^2+A*B)+U*B^2

theorem cleared_norm_formula (U D A B C : K[X]) (hD : D≠0) (hC : C≠0) :
    norm (algebraMap K[X] (RatFunc K) U / algebraMap K[X] (RatFunc K) D)
      (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) C,
       algebraMap K[X] (RatFunc K) B / algebraMap K[X] (RatFunc K) C) =
    algebraMap K[X] (RatFunc K) (clearedNorm U D A B) /
      algebraMap K[X] (RatFunc K) (D*C^2) := by
  have hD' := poly_map_ne_zero hD
  have hC' := poly_map_ne_zero hC
  simp only [norm,clearedNorm,map_add,map_mul,map_pow]
  field_simp

theorem cleared_norm_nonzero_degree (U D A B C : K[X]) (hD : D≠0) (hC : C≠0)
    (hf : (algebraMap K[X] (RatFunc K) U / algebraMap K[X] (RatFunc K) D).intDegree=1)
    (hAB : A≠0 ∨ B≠0) :
    let f := algebraMap K[X] (RatFunc K) U / algebraMap K[X] (RatFunc K) D
    let p := (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) C,
              algebraMap K[X] (RatFunc K) B / algebraMap K[X] (RatFunc K) C)
    clearedNorm U D A B≠0 ∧
      ((clearedNorm U D A B).natDegree:ℤ) = (norm f p).intDegree+D.natDegree+2*(C.natDegree:ℤ) := by
  dsimp only
  let f := algebraMap K[X] (RatFunc K) U / algebraMap K[X] (RatFunc K) D
  let p := (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) C,
              algebraMap K[X] (RatFunc K) B / algebraMap K[X] (RatFunc K) C)
  have hp : p≠0 := by
    rintro h
    rcases hAB with hA|hB
    · exact (div_ne_zero (poly_map_ne_zero hA) (poly_map_ne_zero hC))
        (congrArg Prod.fst h)
    · exact (div_ne_zero (poly_map_ne_zero hB) (poly_map_ne_zero hC))
        (congrArg Prod.snd h)
  have hR := norm_ne_zero (p:=p) hf hp
  have F := cleared_norm_formula U D A B C hD hC
  have hN : clearedNorm U D A B≠0 := by
    intro hh
    apply hR
    rw [F,hh,map_zero,zero_div]
  refine ⟨hN,?_⟩
  have E := congrArg RatFunc.intDegree F
  rw [RatFunc.intDegree_div (poly_map_ne_zero hN) (poly_map_ne_zero (mul_ne_zero hD (pow_ne_zero _ hC))),
      RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial,
      natDegree_mul hD (pow_ne_zero _ hC), natDegree_pow, Nat.cast_add, Nat.cast_mul] at E
  omega

end Cleared


end
end SuperPolyChar2.Part56StepanovNorm
#print axioms SuperPolyChar2.Part56StepanovNorm.infinity_value
#print axioms SuperPolyChar2.Part56StepanovNorm.norm_ne_zero

#print axioms SuperPolyChar2.Part56StepanovNorm.auxiliary_norm_nonzero

#print axioms SuperPolyChar2.Part56StepanovNorm.cleared_norm_nonzero_degree

#print axioms SuperPolyChar2.Part56StepanovNorm.auxiliary_norm_degree_upper
