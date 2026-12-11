import SuperPolyChar2.Part56PrimeHasse
import SuperPolyChar2.Part46l4FourierAP

/-! # Product Weil/CRT bound on squarefree binary moduli, with unit inputs -/
namespace SuperPolyChar2.Part56SquarefreeHasseCRT

open Polynomial Finset Part53GaussShell Part56KloostermanCRT Char2Chowla.Part27a1
open Part53FiniteGaussBinary (phase)
open UniqueFactorizationMonoid
open scoped Classical

abbrev F := ZMod 2

/-- Uniform bound at a modulus for unit coefficients. Quantifying over
the finite enumeration keeps the product induction independent of the
choice of residue enumeration. -/
def UnitBound (M : F[X]) (C : ℝ) : Prop :=
  ∀ (ft : Fintype (AdjoinRoot M)ˣ) (a b : AdjoinRoot M),
    IsUnit a → IsUnit b → |@complete (AdjoinRoot M) ℝ _ _ ft (phase (m:=M)) a b| ≤ C

private theorem units_A {A B s t : F[X]} (bez : s*A+t*B=1) :
    IsUnit (AdjoinRoot.mk A t) := by
  have h := congrArg (AdjoinRoot.mk A) bez
  simp only [map_add,map_mul,map_one,AdjoinRoot.mk_self,mul_zero,zero_add] at h
  exact isUnit_iff_dvd_one.mpr ⟨AdjoinRoot.mk A B,h.symm⟩

private theorem units_B {A B s t : F[X]} (bez : s*A+t*B=1) :
    IsUnit (AdjoinRoot.mk B s) := by
  have h := congrArg (AdjoinRoot.mk B) bez
  simp only [map_add,map_mul,map_one,AdjoinRoot.mk_self,mul_zero,add_zero] at h
  exact isUnit_iff_dvd_one.mpr ⟨AdjoinRoot.mk B A,h.symm⟩

/-- Actual binary Laurent CRT propagation with verified preservation
of unit coefficients after both inverse-complement scalings. -/
theorem unitBound_mul {A B : F[X]} (ha : A.Monic) (hb : B.Monic) (cop : IsCoprime A B)
    {C D : ℝ} (Cn : 0 ≤ C) (hA : UnitBound A C) (hB : UnitBound B D) :
    UnitBound (A*B) (C*D) := by
  intro inst a b au bu
  let _ : Fintype _ := inst
  let _ : Fintype (AdjoinRoot A) := Part46l4.residueFintype ha
  let _ : Fintype (AdjoinRoot B) := Part46l4.residueFintype hb
  let _ : Fintype (AdjoinRoot A)ˣ := Fintype.ofFinite _
  let _ : Fintype (AdjoinRoot B)ˣ := Fintype.ofFinite _
  obtain ⟨s,t,bez⟩ := cop
  let cop' : IsCoprime A B := ⟨s,t,bez⟩
  let e := crt cop'
  have eA (x : AdjoinRoot (A*B)) (xu : IsUnit x) : IsUnit (e x).1 :=
    xu.map ((RingHom.fst (AdjoinRoot A) (AdjoinRoot B)).comp e.toRingHom)
  have eB (x : AdjoinRoot (A*B)) (xu : IsUnit x) : IsUnit (e x).2 :=
    xu.map ((RingHom.snd (AdjoinRoot A) (AdjoinRoot B)).comp e.toRingHom)
  rw [binary_complete_crt ha hb cop' bez,abs_mul]
  exact mul_le_mul
    (hA inferInstance _ _ ((units_A bez).mul (eA a au)) ((units_A bez).mul (eA b bu)))
    (hB inferInstance _ _ ((units_B bez).mul (eB a au)) ((units_B bez).mul (eB b bu)))
    (abs_nonneg _) Cn

noncomputable def primeFactorBound (P : F[X]) : ℝ :=
  2*Real.sqrt ((2:ℝ)^P.natDegree)

theorem unitBound_prime {P : F[X]} (pm : P.Monic) (pi : Irreducible P) :
    UnitBound P (primeFactorBound P) := by
  intro inst a b au bu
  let _ : Fintype _ := inst
  let _ : Fact (Irreducible P) := ⟨pi⟩
  let _ : Fintype (AdjoinRoot P) := Part46l4.residueFintype pm
  let _ : CharP (AdjoinRoot P) 2 := charP_of_injective_algebraMap (algebraMap F (AdjoinRoot P)).injective 2
  have pos : 0<P.natDegree := pi.natDegree_pos
  have H := Part56PrimeHasse.prime_complete_bound pm pos au.ne_zero bu.ne_zero
  rw [Char2Chowla.Part27a3A.card_adjoinRootK P,
    show Char2Chowla.Part27a1.qK F=2 by simp [Char2Chowla.Part27a1.qK],
    Nat.cast_pow] at H
  exact H

theorem unitBound_one : UnitBound (1:F[X]) 1 := by
  intro inst a b _ _
  let _ : Fintype _ := inst
  have H : (1:AdjoinRoot (1:F[X]))=0 := by
    simpa only [map_one] using (AdjoinRoot.mk_self : AdjoinRoot.mk (1:F[X]) 1 = 0)
  have ss : Subsingleton (AdjoinRoot (1:F[X])) := by
    constructor
    intro x y
    rw [←one_mul x,←one_mul y,H,zero_mul,zero_mul]
  let _ : Subsingleton (AdjoinRoot (1:F[X]))ˣ :=
    ⟨fun u v => Units.ext (ss.elim _ _)⟩
  let _ : Unique (AdjoinRoot (1:F[X]))ˣ := uniqueOfSubsingleton 1
  unfold complete
  rw [Fintype.sum_unique]
  rw [show a*(↑(default : (AdjoinRoot (1:F[X]))ˣ))+b*↑(default : (AdjoinRoot (1:F[X]))ˣ)⁻¹=0 from ss.elim _ _,
    Part53FiniteGaussBinary.phase_zero (monic_one : (1:F[X]).Monic)]
  norm_num

/-- Full distinct-prime product, with no assertion about prime powers
or progression distribution. The empty product is allowed. -/
theorem unitBound_prime_product (S : Finset F[X])
    (h : ∀ p∈S, p.Monic ∧ Irreducible p) :
    UnitBound (∏ p∈S,p) (∏ p∈S,primeFactorBound p) := by
  induction S using Finset.induction_on with
  | empty => simpa using unitBound_one
  | @insert p S hp ih =>
    obtain ⟨pm,pi⟩ := h p (mem_insert_self p S)
    have hS (u : F[X]) (hu : u∈S) := h u (mem_insert_of_mem hu)
    have sm : (∏ u∈S,u).Monic := monic_prod_of_monic S id (fun u hu => (hS u hu).1)
    have cop : IsCoprime p (∏ u∈S,u) := IsCoprime.prod_right (fun u hu =>
      pi.coprime_iff_not_dvd.mpr (fun dv =>
        hp ((monic_prime_dvd_prime_eq pm (hS u hu).1 pi.prime (hS u hu).2.prime dv) ▸ hu)))
    rw [prod_insert hp,prod_insert hp]
    exact unitBound_mul pm sm cop (by unfold primeFactorBound; positivity)
      (unitBound_prime pm pi) (ih hS)


theorem factorBound_product_eq (S : Finset F[X])
    (h : ∀ p∈S,p.Monic) :
    (∏ p∈S,primeFactorBound p) =
      (2:ℝ)^S.card * Real.sqrt ((2:ℝ)^(∏ p∈S,p).natDegree) := by
  have E : (∏ p∈S,p).natDegree = ∑ p∈S,p.natDegree :=
    natDegree_prod_of_monic S id h
  unfold primeFactorBound
  rw [Finset.prod_mul_distrib,Finset.prod_const,
    ← Real.sqrt_prod S (fun p _ => by positivity : ∀ p∈S, 0≤(2:ℝ)^p.natDegree),
    E, ←Finset.prod_pow_eq_pow_sum]

/-- Compact product bound for an arbitrary monic squarefree binary
modulus. Its hypotheses are unit inputs only, not merely nonzero
residue inputs in a ring that might have zero divisors. -/
theorem squarefree_complete_bound {M : F[X]} (hm : M.Monic) (hs : Squarefree M)
    [ft : Fintype (AdjoinRoot M)ˣ] {a b : AdjoinRoot M} (ha : IsUnit a) (hb : IsUnit b) :
    |complete (phase (m:=M)) a b| ≤
      (2:ℝ)^(normalizedFactors M).toFinset.card * Real.sqrt ((2:ℝ)^M.natDegree) := by
  let S := (normalizedFactors M).toFinset
  have n := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
  have E : (∏ p∈S,p)=M := by
    unfold S Finset.prod
    rw [Multiset.toFinset_val, Multiset.map_id', Multiset.dedup_eq_self.mpr n]
    exact (UniqueFactorizationMonoid.prod_normalizedFactors_eq hm.ne_zero).trans hm.normalize_eq_self
  have H (p : F[X]) (hp : p∈S) : p.Monic ∧ Irreducible p := by
    obtain ⟨hi,hp',_⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp (Multiset.mem_toFinset.mp hp)
    exact ⟨hp',hi⟩
  have T := unitBound_prime_product S H
  rw [factorBound_product_eq S (fun p hp => (H p hp).1),E] at T
  exact T ft a b ha hb

end SuperPolyChar2.Part56SquarefreeHasseCRT
#print axioms SuperPolyChar2.Part56SquarefreeHasseCRT.unitBound_mul
#print axioms SuperPolyChar2.Part56SquarefreeHasseCRT.unitBound_prime_product
#print axioms SuperPolyChar2.Part56SquarefreeHasseCRT.squarefree_complete_bound
