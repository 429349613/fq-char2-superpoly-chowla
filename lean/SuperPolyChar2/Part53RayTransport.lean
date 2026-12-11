import SuperPolyChar2.Part53RayEuler
import SuperPolyChar2.Part52FixedTwist
import SuperPolyChar2.Part53HayesCoset

/-! # Transport between the actual finite and infinity Hayes ray groups -/
namespace SuperPolyChar2.Part53RayTransport
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part53RaySeries Part53RayPolynomial Part53HayesUnits
open Part53HayesCoset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

/-- Ring reduction for arbitrary divisibility, not just the coprime CRT case. -/
def reduce {m M : K[X]} (d : m ∣ M) : AdjoinRoot M →+* AdjoinRoot m :=
  Ideal.Quotient.factor ((Ideal.span_singleton_le_span_singleton).mpr d)

@[simp] theorem reduce_mk {m M : K[X]} (d : m ∣ M) (P : K[X]) :
    reduce d (AdjoinRoot.mk M P)=AdjoinRoot.mk m P := rfl

def infinityReduce {k l : ℕ} (kl : k≤l) : Trunc K l →+* Trunc K k :=
  reduce (pow_dvd_pow (X:K[X]) (Nat.succ_le_succ kl))

@[simp] theorem infinityReduce_mk {k l : ℕ} (kl : k≤l) (P : K[X]) :
    infinityReduce kl (AdjoinRoot.mk (powerMod (K:=K) l) P) =
      AdjoinRoot.mk (powerMod (K:=K) k) P := rfl

theorem constant_reduce {k l : ℕ} (kl : k≤l) (x : Trunc K l) :
    constant k (infinityReduce kl x)=constant l x := by
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  simp only [infinityReduce_mk,constant_mk]

/-- The truncation maps the true multiplication group of principal units. -/
def infinityUnits {k l : ℕ} (kl : k≤l) :
    oneUnits (K:=K) l →* oneUnits (K:=K) k where
  toFun u := ⟨Units.map (infinityReduce kl).toMonoidHom u.val, by
    change Units.map (constant (K:=K) k).toMonoidHom
      (Units.map (infinityReduce kl).toMonoidHom u.val) = 1
    apply Units.ext
    change constant k (infinityReduce kl (u.val : Trunc K l)) = 1
    rw [constant_reduce]
    have H := u.property
    change Units.map (constant (K:=K) l).toMonoidHom u.val = 1 at H
    exact congrArg Units.val H⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.val y.val)

theorem infinityUnits_reverse {k l : ℕ} (kl : k≤l) {P : K[X]} (hp : P.Monic) :
    infinityUnits kl (reverseUnit l hp)=reverseUnit k hp := by
  apply Subtype.ext
  apply Units.ext
  change infinityReduce kl ((reverseUnit l hp).val : Trunc K l) =
    ((reverseUnit k hp).val : Trunc K k)
  simp only [reverseUnit_coe,infinityReduce_mk]

/-- The canonical common-ray comparison on actual finite and top coefficients. -/
def rayReduce {m M : K[X]} (d : m ∣ M) {k l : ℕ} (kl : k≤l) :
    Ray M l →* Ray m k :=
  (Units.map (reduce d).toMonoidHom).prodMap (infinityUnits kl)

def pull {m M : K[X]} (d : m ∣ M) {k l : ℕ} (kl : k≤l)
    (chi : Ray m k →* ℂ) : Ray M l →* ℂ := chi.comp (rayReduce d kl)

/-- On monics prime to the larger modulus the two ray values agree
exactly. Away from these units the pullback has the usual zero
extension, rather than artificially identifying Euler factors. -/
theorem pull_value {m M : K[X]} (d : m ∣ M) {k l : ℕ} (kl : k≤l)
    (chi : Ray m k →* ℂ) {P : K[X]} (hp : P.Monic) :
    rayValue M l (pull d kl chi) P hp =
      if IsCoprime P M then rayValue m k chi P hp else 0 := by
  by_cases h : IsCoprime P M
  · have hM := (Part46l4.unit_mk_iff M P).mpr h
    have hm : IsUnit (AdjoinRoot.mk m P) := by
      have H := hM.map (reduce d)
      simpa only [reduce_mk] using H
    unfold rayValue point
    simp only [ite_eq_left h,dite_eq_left hM,dite_eq_left hm,Option.elim_some]
    change chi (rayReduce d kl (hM.unit,reverseUnit l hp)) =
      chi (hm.unit,reverseUnit k hp)
    congr 1
    apply Prod.ext
    · apply Units.ext
      change reduce d (hM.unit:AdjoinRoot M)=(hm.unit:AdjoinRoot m)
      rw [hM.unit_spec,hm.unit_spec,reduce_mk]
    · exact infinityUnits_reverse kl hp
  · have hM : ¬IsUnit (AdjoinRoot.mk M P) :=
      fun H=>h ((Part46l4.unit_mk_iff M P).mp H)
    unfold rayValue point
    simp only [ite_eq_right h,dite_eq_right hM,Option.elim_none]

/-- Reduction on units is onto even if the bigger modulus is ramified
or the divisor and its complementary factor are not coprime. -/
theorem finiteUnits_surjective {m M : K[X]} (hm : M.Monic) (d : m∣M) :
    Function.Surjective (Units.map (reduce d).toMonoidHom) := by
  classical
  intro u
  obtain ⟨P,hP⟩ := AdjoinRoot.mk_surjective (u : AdjoinRoot m)
  have cP : IsCoprime P m := (Part46l4.unit_mk_iff m P).mp (hP ▸ u.isUnit)
  let S := (irredSuppK M).filter (fun p=> ¬p∣m)
  let N := ∏ p∈S,p
  have cop : IsCoprime N m := IsCoprime.prod_left (fun p hp=>
    (irreducible_of_mem_irredSuppK (mem_filter.mp hp).1).coprime_iff_not_dvd.mpr
      (mem_filter.mp hp).2)
  obtain ⟨H,hu,hN,hD⟩ := Part52FixedTwist.lift_unit cop cP
  have hM : IsCoprime H M := by
    apply isCoprime_of_irreducible_dvd (fun ⟨_,z⟩ => hm.ne_zero z)
    intro p hp pH pM
    by_cases pd : p∣m
    · have eq : H-(H-P)=P := by ring
      have pP : p∣P := eq ▸ dvd_sub pH (pd.trans hD)
      obtain ⟨s,t,bez⟩ := cP
      exact hp.not_isUnit (isUnit_iff_dvd_one.mpr
        (bez ▸ dvd_add (dvd_mul_of_dvd_right pP s) (dvd_mul_of_dvd_right pd t)))
    · let q := normalize p
      have qs : q∈S := mem_filter.mpr
        ⟨(mem_irredSuppK_iff hm.ne_zero).mpr
          ⟨monic_normalize hp.ne_zero,irreducible_normalize_iff.mpr hp,normalize_dvd_iff.mpr pM⟩,
          fun qd => pd (normalize_dvd_iff.mp qd)⟩
      have pN : p∣N := (dvd_normalize_iff.mpr (dvd_refl p)).trans (dvd_prod_of_mem id qs)
      have p1 : p∣1 := by
        have eq : H-(H-1)=1 := by ring
        exact eq ▸ dvd_sub pH (pN.trans hN)
      exact hp.not_isUnit (isUnit_iff_dvd_one.mpr p1)
  have hU := (Part46l4.unit_mk_iff M H).mpr hM
  refine ⟨hU.unit,Units.ext ?_⟩
  change reduce d (hU.unit:AdjoinRoot M)=_
  rw [hU.unit_spec,reduce_mk,←hP,AdjoinRoot.mk_eq_mk]
  exact hD

theorem infinityUnits_surjective {k l : ℕ} (kl : k≤l) :
    Function.Surjective (infinityUnits (K:=K) kl) := by
  intro u
  obtain ⟨P,hP⟩ := AdjoinRoot.mk_surjective (u.val : Trunc K k)
  have C : P.coeff 0=1 := by
    rw [←constant_mk k P,hP]
    have H := u.property
    change Units.map (constant (K:=K) k).toMonoidHom u.val=1 at H
    exact congrArg Units.val H
  refine ⟨ofPoly l P C,?_⟩
  apply Subtype.ext
  apply Units.ext
  change infinityReduce kl (((ofPoly l P C).val : (Trunc K l)ˣ):Trunc K l) = _
  rw [ofPoly_coe,infinityReduce_mk,hP]

theorem rayReduce_surjective {m M : K[X]} (hm : M.Monic) (d : m∣M) {k l : ℕ} (kl : k≤l) :
    Function.Surjective (rayReduce d kl) := by
  rintro ⟨a,b⟩
  obtain ⟨A,ha⟩ := finiteUnits_surjective hm d a
  obtain ⟨B,hb⟩ := infinityUnits_surjective kl b
  exact ⟨(A,B),Prod.ext ha hb⟩

theorem pull_injective {m M : K[X]} (hm : M.Monic) (d : m∣M) {k l : ℕ} (kl : k≤l) :
    Function.Injective (pull d kl) := by
  intro chi eta h
  ext g
  obtain ⟨G,rfl⟩ := rayReduce_surjective hm d kl g
  exact congrArg (fun c : Ray M l →* ℂ => c G) h

variable [Fintype K]
attribute [local instance] fintypeMonicDegK

/-- Equality on one complete monic degree detects the same character
on a common ray group. No same-modulus inference is needed. -/
theorem pull_eq_iff_monic_values {m₁ m₂ M : K[X]} (hm : M.Monic)
    (d₁ : m₁∣M) (d₂ : m₂∣M) {k₁ k₂ l n : ℕ} (kl₁ : k₁≤l) (kl₂ : k₂≤l)
    (size : M.natDegree+l≤n) (chi : Ray m₁ k₁→*ℂ) (eta : Ray m₂ k₂→*ℂ) :
    pull d₁ kl₁ chi=pull d₂ kl₂ eta ↔
      ∀ P : MonicDegK K n, IsCoprime P.val M →
        rayValue m₁ k₁ chi P.val P.property.1=rayValue m₂ k₂ eta P.val P.property.1 := by
  constructor
  · intro h P Pu
    have e := congrArg (fun c => rayValue M l c P.val P.property.1) h
    simpa only [pull_value,ite_eq_left Pu] using e
  · intro h
    ext g
    have card := fibre hm size g
    have non : (univ.filter (fun P : MonicDegK K n => point M l n P=some g)).Nonempty := by
      apply card_pos.mp
      rw [card]
      exact pow_pos (by unfold qK; exact Fintype.card_pos) _
    obtain ⟨P,hP⟩ := non
    have E := (mem_filter.mp hP).2
    have Pu : IsCoprime P.val M := by
      by_contra hn
      have X : ¬IsUnit (AdjoinRoot.mk M P.val) :=
        fun U => hn ((Part46l4.unit_mk_iff M P.val).mp U)
      simp [point,X] at E
    have ev (c : Ray M l →* ℂ) : rayValue M l c P.val P.property.1=c g := by
      obtain ⟨P,hp,rfl⟩ := P
      unfold rayValue
      rw [E]
      rfl
    rw [←ev,←ev,pull_value,pull_value,ite_eq_left Pu,ite_eq_left Pu]
    exact h P Pu

/-- The traces differ by exactly the local prime-power terms deleted
at the enlarged finite modulus. This includes imprimitive finite
moduli and arbitrary raising of the infinity depth. -/
theorem pull_trace_sub {m M : K[X]} (d : m∣M) {k l : ℕ} (kl : k≤l)
    (chi : Ray m k→*ℂ) {n : ℕ} (hn : 0<n) :
    (Part53RayEuler.rayWeight m k chi).trace n -
      (Part53RayEuler.rayWeight M l (pull d kl chi)).trace n =
      ∑ j∈n.divisors, ∑ P∈monicIrredFinsetK K j,
        if P∣M then (j:ℂ) *
          (if hp : P.Monic then rayValue m k chi P hp else 0)^(n/j) else 0 := by
  unfold Part53RayEuler.MonicWeight.trace
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro P hP
  obtain ⟨hp,pi,_⟩ := mem_monicIrredFinsetK_iff.mp hP
  change (j:ℂ) * (if h : P.Monic then rayValue m k chi P h else 0)^(n/j) -
    (j:ℂ) * (if h : P.Monic then rayValue M l (pull d kl chi) P h else 0)^(n/j) = _
  simp only [dite_eq_left hp,pull_value,pi.coprime_iff_not_dvd]
  by_cases h : P∣M
  · have jdiv := Nat.dvd_of_mem_divisors hj
    have nn : n/j≠0 := by
      intro h0
      have E := Nat.div_mul_cancel jdiv
      rw [h0,zero_mul] at E
      exact hn.ne' E.symm
    simp [h,zero_pow nn]
  · simp [h]

/-- Deletion of finitely many Euler factors changes the trace by a
uniformly bounded term, independently of the power index. -/
theorem pull_trace_bounded [CharP K 2] {m M : K[X]} (hm : m.Monic) (hM : M.Monic)
    (d : m∣M) {k l : ℕ} (kl : k≤l) (chi : Ray m k→*ℂ) :
    ∃ C : ℝ, ∀ n : ℕ, 0<n →
      ‖(Part53RayEuler.rayWeight m k chi).trace n -
        (Part53RayEuler.rayWeight M l (pull d kl chi)).trace n‖ ≤ C := by
  let B (j : ℕ) : ℝ := ((monicIrredFinsetK K j).card:ℝ)*(j:ℝ)
  refine ⟨∑ j∈range (M.natDegree+1), B j,fun n hn => ?_⟩
  rw [pull_trace_sub d kl chi hn]
  let term (j : ℕ) (P : K[X]) : ℂ :=
    if P∣M then (j:ℂ)*(if hp : P.Monic then rayValue m k chi P hp else 0)^(n/j) else 0
  change ‖∑ j∈n.divisors, ∑ P∈monicIrredFinsetK K j,term j P‖ ≤ _
  have J (j : ℕ) :
      ‖∑ P∈monicIrredFinsetK K j,term j P‖ ≤ if j≤M.natDegree then B j else 0 := by
    by_cases hj : j≤M.natDegree
    · rw [ite_eq_left hj]
      apply (norm_sum_le _ _).trans
      unfold B
      rw [←nsmul_eq_mul,←sum_const]
      apply sum_le_sum
      intro P hP
      obtain ⟨hp,_,_⟩ := mem_monicIrredFinsetK_iff.mp hP
      by_cases pp : P∣M
      · rw [show term j P=(j:ℂ)*(rayValue m k chi P hp)^(n/j) by simp [term,pp,hp],
          norm_mul,Complex.norm_natCast,norm_pow]
        have e := pow_le_one₀ (n:=n/j) (norm_nonneg _) (Part53RayEuler.norm_rayValue_le hm k chi P hp)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left e (Nat.cast_nonneg j)
      · simp [term,pp]
    · rw [ite_eq_right hj]
      have H : (∑ P∈monicIrredFinsetK K j,term j P)=0 := by
        apply sum_eq_zero
        intro P hP
        obtain ⟨_,_,pj⟩ := mem_monicIrredFinsetK_iff.mp hP
        have nd : ¬P∣M := fun dp=>hj (pj ▸ natDegree_le_of_dvd dp hM.ne_zero)
        simp [term,nd]
      rw [H,norm_zero]
  apply (norm_sum_le _ _).trans ((sum_le_sum (fun j _=>J j)).trans ?_)
  rw [←sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun j hj => mem_range.mpr (Nat.lt_succ_of_le ((mem_filter.mp hj).2))
  · intro j _ _
    unfold B
    positivity

end
end SuperPolyChar2.Part53RayTransport
#print axioms SuperPolyChar2.Part53RayTransport.pull_value

#print axioms SuperPolyChar2.Part53RayTransport.pull_eq_iff_monic_values
#print axioms SuperPolyChar2.Part53RayTransport.rayReduce_surjective
#print axioms SuperPolyChar2.Part53RayTransport.pull_trace_sub

