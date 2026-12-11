import SuperPolyChar2.Part53GeneralRayClass
import SuperPolyChar2.Part53U3BinMain

/-! # Actual general-u arithmetic boxes over finite characteristic-two fields -/
namespace SuperPolyChar2.Part53GeneralFixedBoxes
open Finset Filter Polynomial UniqueFactorizationMonoid Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part53RaySeries Part53RayPolynomial
open Part53HayesUnits Part53HayesCoordinates Part53HayesCoset
open Part53FixedRoughBinPrime Part53GeneralPooledLimit Part53DickmanBuchstab
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K]

abbrev Digits (K : Type*) (k : ℕ) := Fin k → K

private def lowDegreeK {b : ℕ} :
    Low K b ≃ {P : degreeLT K b // P.val.coeff 0=1} where
  toFun P := ⟨⟨P.val,mem_degreeLT.mpr
    (lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr P.property.1))⟩,P.property.2⟩
  invFun P := ⟨P.val.val,⟨by
    have v := mem_degreeLT.mp P.val.property
    have nz : P.val.val≠0 := by intro z; have h := P.property; simp [z] at h
    rw [degree_eq_natDegree nz] at v
    exact_mod_cast v,P.property⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

private def degreeLTCoeff0EquivK (a₀ : K) {n : ℕ} (hn : 1 ≤ n) :
    {u : Polynomial.degreeLT K n // u.1.coeff 0 = a₀} ≃
      Polynomial.degreeLT K (n - 1) where
  toFun u := ⟨Polynomial.divX u.1.1, by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro j hj
    rw [Polynomial.coeff_divX]
    exact (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp u.1.2) _ (by omega)⟩
  invFun a := ⟨⟨Polynomial.X * a.1 + Polynomial.C a₀, by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro j hj
    rw [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right (by omega : j ≠ 0), add_zero]
    cases j with
    | zero => omega
    | succ k =>
      rw [Polynomial.coeff_X_mul]
      exact (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp a.2) _ (by omega)⟩, by
    simp⟩
  left_inv u := by
    apply Subtype.ext; apply Subtype.ext
    ext j
    cases j with
    | zero => simp [u.2]
    | succ k => simp [Polynomial.coeff_divX]
  right_inv a := by
    apply Subtype.ext
    ext j
    simp [Polynomial.coeff_divX]

def lowDigitsK {b : ℕ} (b0 : 0<b) : Low K b ≃ Digits K (b-1) :=
  ((lowDegreeK.trans (degreeLTCoeff0EquivK 1 b0))).trans
    (degreeLTEquivFun K _)

@[simp] theorem lowDigitsK_coeff {b : ℕ} (b0 : 0<b) (P : Low K b)
    (i : Fin (b-1)) : lowDigitsK b0 P i=P.val.coeff (i.val+1) := by
  change P.val.divX.coeff i.val = _
  exact coeff_divX

def fullDigits (k : ℕ) : oneUnits (K:=K) k ≃ Digits K k :=
  (fullLow (K:=K) (k:=k)).symm.trans
    ((lowDigitsK (Nat.succ_pos k)).trans (Equiv.cast (by simp)))

/-- The Hayes infinity label is exactly the top arithmetic digits of the
same monic polynomial, not merely a bijective recoding of the classes. -/
theorem reverse_top {n k : ℕ} (kn : k≤n) (P : MonicDegK K n) :
    fullDigits k (reverseUnit k P.property.1) =
      (fun j : Fin k=>P.val.coeff (n-1-j.val)) := by
  let u := reverseUnit k P.property.1
  let Q := (fullLow (K:=K) (k:=k)).symm u
  have e : ofPoly k Q.val Q.property.2=u := (fullLow (K:=K) (k:=k)).apply_symm_apply u
  have E : AdjoinRoot.mk (powerMod (K:=K) k) Q.val =
      AdjoinRoot.mk (powerMod (K:=K) k) P.val.reverse := by
    rw [←reverseUnit_coe k P.property.1, ←show u=reverseUnit k P.property.1 by rfl,←e]
    exact (ofPoly_coe k Q.val Q.property.2).symm
  funext j
  have hd : fullDigits k u j=Q.val.coeff (j.val+1) := by
    change ((Equiv.cast (by simp) (lowDigitsK (Nat.succ_pos k) Q) : Digits K k) j) = _
    exact lowDigitsK_coeff (Nat.succ_pos k) Q ⟨j.val,by have := j.isLt;omega⟩
  rw [hd,Part53HayesPhase.coeff_eq_of_trunc E (by have := j.isLt;omega)]
  rw [coeff_reverse,P.property.2,revAt_le (by have := j.isLt; omega : j.val+1≤n)]
  congr 1
  omega


/-- Genuine arithmetic-box cut on the absolute residue and top digits
of the polynomial. The definition is total in n (for n>=k this is
exactly ArithmeticBoxes.absoluteBox). -/
def arithmeticPoint (M : K[X]) (k n : ℕ) (P : K[X]) : AdjoinRoot M × Digits K k :=
  (AdjoinRoot.mk M P, fun j => P.coeff (n-1-j.val))



variable [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

def arithmeticMass {M : K[X]} {k : ℕ} (a : AdjoinRoot M × Digits K k)
    (u : ℝ) (s : Population) (n : ℕ) : ℝ :=
  (∑ F∈roughMonics (K:=K) n (strictCut u n), signWeight s F *
    (if arithmeticPoint M k n F=a then 1 else 0)).re

omit [CharP K 2] in
private theorem rough_monic_deg {n z : ℕ} {F : K[X]}
    (h : F∈roughMonics (K:=K) n z) : F.Monic ∧ F.natDegree=n := by
  have H : F∈(Part53FixedRoughBinPrime.monics (K:=K) n) := (mem_filter.mp h).1
  simp only [Part53FixedRoughBinPrime.monics,mem_image,mem_univ,true_and,Subtype.exists] at H
  obtain ⟨P,pm,rfl⟩ := H
  exact pm

omit [Fintype K] [CharP K 2] in
private theorem rough_coprime {M F : K[X]} (hm : M.Monic) (fm : F.Monic) {z : ℕ}
    (hz : Rough z F) (small : M.natDegree < z) : IsCoprime F M := by
  have H (S : Multiset K[X]) (hp : ∀ P ∈ S, Irreducible P ∧ z ≤ P.natDegree) :
      IsCoprime S.prod M := by
    induction S using Multiset.induction_on with
    | empty => exact isCoprime_one_left
    | @cons P S ih =>
      have p := hp P (Multiset.mem_cons_self _ _)
      have cop : IsCoprime P M := p.1.coprime_iff_not_dvd.mpr (fun d => by
        have H := natDegree_le_of_dvd d hm.ne_zero
        omega)
      rw [Multiset.prod_cons]
      exact cop.mul_left (ih (fun Q hQ => hp Q (Multiset.mem_cons_of_mem hQ)))
  rw [←prod_normalizedFactors_monic fm]
  exact H _ (fun P hP => ⟨irreducible_of_normalized_factor P hP,hz P hP⟩)

/-- Arithmetic top/residue bin masses, with zeros on nonunit classes. -/
theorem arithmetic_class_limit {M : K[X]} (hm : M.Monic) {k : ℕ}
    [Fintype (Ray M k)] [Fintype (MulChar (Ray M k) ℂ)]
    (a : AdjoinRoot M × Digits K k) (s : Population) {u : ℝ} (hu : 1<u) :
    Tendsto (fun n : ℕ=> (n:ℝ)/(qK K:ℝ)^n * arithmeticMass a u s n) atTop
      (𝓝 (if IsUnit a.1 then (classicalConstant s u)/(Fintype.card (Ray M k):ℝ) else 0)) := by
  by_cases aunit : IsUnit a.1
  · let g : Ray M k := (aunit.unit,(fullDigits k).symm a.2)
    rw [ite_eq_left aunit]
    apply (Part53GeneralRayClass.strict_ray_class_limit hm g s hu).congr'
    filter_upwards [eventually_ge_atTop k] with n kn
    unfold arithmeticMass
    rw [Complex.re_sum]
    congr 1
    apply sum_congr rfl
    intro F hF
    obtain ⟨fm,fd⟩ := rough_monic_deg hF
    let P : MonicDegK K n := ⟨F,fm,fd⟩
    have top := reverse_top kn P
    unfold rayClass
    rw [dite_eq_left fm]
    by_cases h : IsUnit (AdjoinRoot.mk M F)
    · have eq : point M k F.natDegree ⟨F,fm,rfl⟩=some g ↔ arithmeticPoint M k n F=a := by
        simp only [point,dite_eq_left h,Option.some.injEq]
        constructor
        · intro e
          have r := congrArg (fun b : Ray M k => (b.1:AdjoinRoot M)) e
          have d := congrArg (fun b : Ray M k=>fullDigits k b.2) e
          change (h.unit:AdjoinRoot M)=(aunit.unit:AdjoinRoot M) at r
          rw [h.unit_spec,aunit.unit_spec] at r
          change fullDigits k (reverseUnit k fm)=fullDigits k
            ((fullDigits k).symm a.2) at d
          rw [(fullDigits k).apply_symm_apply] at d
          have s := top.symm.trans d
          exact Prod.ext r s
        · intro e
          apply Prod.ext
          · apply Units.ext
            exact h.unit_spec.trans ((congrArg Prod.fst e).trans aunit.unit_spec.symm)
          · apply (fullDigits k).injective
            rw [(fullDigits k).apply_symm_apply]
            exact top.trans (congrArg Prod.snd e)
      simp [eq]
    · have h' : arithmeticPoint M k n F≠a := by
        intro e
        have r : AdjoinRoot.mk M F=a.1 := congrArg Prod.fst e
        exact h (r.symm ▸ aunit)
      simp [point,h,h']
  · rw [ite_eq_right aunit]
    apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
    have large : ∀ᶠ n in atTop,M.natDegree<strictCut u n :=
      (tendsto_atTop.mp (strictCut_tendsto (lt_trans zero_lt_one hu)) (M.natDegree+1))
    filter_upwards [large] with n small
    have zero : arithmeticMass a u s n=0 := by
      unfold arithmeticMass
      have eq : (∑ F∈roughMonics (K:=K) n (strictCut u n), signWeight s F *
          (if arithmeticPoint M k n F=a then 1 else 0))=0 := by
        apply sum_eq_zero
        intro F hF
        have hc := rough_coprime hm (rough_monic_deg hF).1 (mem_filter.mp hF).2 small
        have r := (Part46l4.unit_mk_iff M F).2 hc
        have d : arithmeticPoint M k n F≠a := fun e=>aunit ((congrArg Prod.fst e) ▸ r)
        simp [d]
      rw [eq,Complex.zero_re]
    simp [zero]

def arithmeticPrime {M : K[X]} {k : ℕ} (a : AdjoinRoot M × Digits K k) (n : ℕ) : ℝ :=
  ∑ F∈monicIrredFinsetK K n, if arithmeticPoint M k n F=a then 1 else 0

private theorem strictCut_two (n : ℕ) (hn : 2 ≤ n) :
    strictCut 2 n ≤ n ∧ n < 2*strictCut 2 n := by
  have H := Nat.floor_le (show 0≤(n:ℝ)/2 by positivity)
  have J := Nat.lt_floor_add_one ((n:ℝ)/2)
  have n2 : (2:ℝ)≤n := by exact_mod_cast hn
  constructor
  · unfold strictCut
    exact_mod_cast (show (⌊(n:ℝ)/2⌋₊:ℝ)+1 ≤ n by linarith)
  · unfold strictCut
    exact_mod_cast (show (n:ℝ) < 2*((⌊(n:ℝ)/2⌋₊:ℕ):ℝ)+2 by linarith)

omit [CharP K 2] in
private theorem rough_two_eq_primes (n : ℕ) (hn : 2≤n) :
    roughMonics (K:=K) n (strictCut 2 n) = monicIrredFinsetK K n := by
  ext F
  obtain ⟨zn,zc⟩ := strictCut_two n hn
  constructor
  · intro hF
    obtain ⟨fm,fd⟩ := rough_monic_deg hF
    have cap : F.natDegree < 3*strictCut 2 n := by rw [fd]; omega
    rcases prime_or_two fm (by omega) cap (mem_filter.mp hF).2 with ⟨hi,_⟩|hh
    · exact mem_monicIrredFinsetK_iff.mpr ⟨fm,hi,fd⟩
    · obtain ⟨P,Q,pm,qm,_,_,pz,qz,e⟩ := hh
      rw [e,natDegree_mul pm.ne_zero qm.ne_zero] at fd
      omega
  · intro hF
    obtain ⟨fm,fi,fd⟩ := mem_monicIrredFinsetK_iff.mp hF
    have h : F∈(monics (K:=K) n) := by
      rw [monics]
      exact mem_image.mpr ⟨⟨F,fm,fd⟩,mem_univ _,rfl⟩
    exact mem_filter.mpr ⟨h,rough_prime fm fi (by rw [fd]; exact zn)⟩

/-- Strict cutoff u=2 contains only primes, so the general ray class
result supplies their exact first factor without subtraction of rough layers. -/
theorem arithmetic_prime_limit {M : K[X]} (hm : M.Monic) {k : ℕ}
    [Fintype (Ray M k)] [Fintype (MulChar (Ray M k) ℂ)]
    (a : AdjoinRoot M × Digits K k) :
    Tendsto (fun n : ℕ => (n:ℝ)/(qK K:ℝ)^n * arithmeticPrime a n) atTop
      (𝓝 (if IsUnit a.1 then 1/(Fintype.card (Ray M k):ℝ) else 0)) := by
  have L := arithmetic_class_limit hm a .rough (u:=2) (by norm_num)
  have C : classicalConstant .rough 2 = 1 := by
    simp only [classicalConstant]
    rw [buchstab_base (by norm_num) le_rfl]
    norm_num
  rw [C] at L
  apply L.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  unfold arithmeticMass arithmeticPrime
  rw [rough_two_eq_primes n hn,Complex.re_sum]
  congr 1
  apply sum_congr rfl
  intro F _
  simp only [signWeight,one_mul]
  split <;> simp


set_option maxHeartbeats 1600000 in
/-- Limit of the actual arithmetic-bin convolution with fixed difference c.
The finite pair of unit residue constraints is the local singular factor. -/
theorem arithmetic_convolution_limit {M : K[X]} (hm : M.Monic) {k : ℕ}
    [Fintype (AdjoinRoot M)] [Fintype (Ray M k)] [Fintype (MulChar (Ray M k) ℂ)]
    (c : AdjoinRoot M × Digits K k) (s : Population) {u : ℝ} (hu : 1<u) :
    Tendsto (fun n : ℕ=> ∑ a : AdjoinRoot M × Digits K k,
      ((n:ℝ)/(qK K:ℝ)^n * arithmeticPrime a n) *
      ((n:ℝ)/(qK K:ℝ)^n * arithmeticMass (a+c) u s n)) atTop
      (𝓝 ((((univ : Finset (AdjoinRoot M × Digits K k)).filter
        (fun a=>IsUnit a.1 ∧ IsUnit (a.1+c.1))).card:ℝ) *
        ((1/(Fintype.card (Ray M k):ℝ))*
          ((classicalConstant s u)/(Fintype.card (Ray M k):ℝ))))) := by
  have L := tendsto_finsetSum univ (fun a _=>
    (arithmetic_prime_limit hm a).mul (arithmetic_class_limit hm (a+c) s hu))
  let v₁ : ℝ := 1/(Fintype.card (Ray M k):ℝ)
  let v : ℝ := (classicalConstant s u)/(Fintype.card (Ray M k):ℝ)
  have E :
      (∑ a : AdjoinRoot M × Digits K k,
        (if IsUnit a.1 then v₁ else 0)*(if IsUnit (a+c).1 then v else 0)) =
      (((univ : Finset (AdjoinRoot M × Digits K k)).filter
        (fun a=>IsUnit a.1 ∧ IsUnit (a.1+c.1))).card:ℝ)*(v₁*v) := by
    have eq (a : AdjoinRoot M × Digits K k) :
        (if IsUnit a.1 then v₁ else 0)*(if IsUnit (a+c).1 then v else 0) =
        if IsUnit a.1 ∧ IsUnit (a.1+c.1) then v₁*v else 0 := by
      by_cases h : IsUnit a.1 <;> by_cases h' : IsUnit (a.1+c.1) <;> simp [h,h']
    simp_rw [eq]
    rw [←sum_filter,sum_const,nsmul_eq_mul]
  convert L using 1
  congr 1
  rw [←E]
  apply sum_congr rfl
  intro a _
  by_cases h : IsUnit a.1 <;> by_cases h' : IsUnit (a.1+c.1) <;> simp [v₁,v,h,h']

/-- The bin count is an actual sum over prime/rough polynomial pairs
with the bin coordinates of their difference fixed. -/
def actualPairBin {M : K[X]} {k : ℕ} (c : AdjoinRoot M × Digits K k)
    (u : ℝ) (s : Population) (n : ℕ) : ℝ :=
  ∑ P∈monicIrredFinsetK K n, ∑ F∈roughMonics (K:=K) n (strictCut u n),
    if arithmeticPoint M k n F - arithmeticPoint M k n P=c
    then (signWeight s F).re else 0

omit [CharP K 2] in
theorem arithmetic_pair_bin_exact {M : K[X]} {k : ℕ} [Fintype (AdjoinRoot M)]
    (c : AdjoinRoot M × Digits K k) (u : ℝ) (s : Population) (n : ℕ) :
    actualPairBin c u s n =
      ∑ a : AdjoinRoot M × Digits K k,arithmeticPrime a n*arithmeticMass (a+c) u s n := by
  have H (a : AdjoinRoot M × Digits K k) :
      arithmeticMass a u s n =
        ∑ F∈roughMonics (K:=K) n (strictCut u n),
          if arithmeticPoint M k n F=a then (signWeight s F).re else 0 := by
    unfold arithmeticMass
    rw [Complex.re_sum]
    apply sum_congr rfl
    intro F _
    split <;> simp_all
  simp_rw [H,arithmeticPrime,sum_mul,mul_sum]
  rw [sum_comm]
  unfold actualPairBin
  apply sum_congr rfl
  intro P _
  rw [sum_comm]
  apply sum_congr rfl
  intro F _
  rw [sum_eq_single (arithmeticPoint M k n P)]
  · have eq : arithmeticPoint M k n F - arithmeticPoint M k n P=c ↔
      arithmeticPoint M k n F=arithmeticPoint M k n P+c := by
      rw [sub_eq_iff_eq_add,add_comm c]
    simp [eq]
  · intro a _ ne
    simp [Ne.symm ne]
  · simp

/-- The real fixed-W shift-bin mass, not just its abstract class model.
This is an average over all shifts in the bin, not a pointwise shift estimate. -/
theorem actual_pair_bin_limit {M : K[X]} (hm : M.Monic) {k : ℕ}
    [Fintype (AdjoinRoot M)] [Fintype (Ray M k)] [Fintype (MulChar (Ray M k) ℂ)]
    (c : AdjoinRoot M × Digits K k) (s : Population) {u : ℝ} (hu : 1<u) :
    Tendsto (fun n : ℕ=> ((n:ℝ)/(qK K:ℝ)^n)^2 * actualPairBin c u s n) atTop
      (𝓝 ((((univ : Finset (AdjoinRoot M × Digits K k)).filter
        (fun a=>IsUnit a.1 ∧ IsUnit (a.1+c.1))).card:ℝ) *
        ((1/(Fintype.card (Ray M k):ℝ))*
          ((classicalConstant s u)/(Fintype.card (Ray M k):ℝ))))) := by
  apply (arithmetic_convolution_limit hm c s hu).congr
  intro n
  rw [arithmetic_pair_bin_exact,mul_sum]
  apply sum_congr rfl
  intro a _
  ring

omit [Fintype K] [CharP K 2] in
theorem arithmeticPoint_sub (M : K[X]) (k n : ℕ) (F P : K[X]) :
    arithmeticPoint M k n (F-P) = arithmeticPoint M k n F-arithmeticPoint M k n P := by
  apply Prod.ext
  · exact map_sub (AdjoinRoot.mk M) F P
  · funext j
    exact coeff_sub _ _ _

/-- In characteristic two, the bin condition on a pair is precisely
the arithmetic box of the actual shift F+P. -/
theorem actualPairBin_shift {M : K[X]} {k : ℕ} (c : AdjoinRoot M × Digits K k)
    (u : ℝ) (s : Population) (n : ℕ) :
    actualPairBin c u s n =
      ∑ P∈monicIrredFinsetK K n, ∑ F∈roughMonics (K:=K) n (strictCut u n),
        if arithmeticPoint M k n (F+P)=c then (signWeight s F).re else 0 := by
  unfold actualPairBin
  have eq (F P : K[X]) : F-P=F+P := by rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero P)]
  simp_rw [←arithmeticPoint_sub,eq]

end
end SuperPolyChar2.Part53GeneralFixedBoxes

#print axioms SuperPolyChar2.Part53GeneralFixedBoxes.actual_pair_bin_limit

