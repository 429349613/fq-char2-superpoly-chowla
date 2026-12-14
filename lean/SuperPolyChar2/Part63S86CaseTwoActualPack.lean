import SuperPolyChar2.Part63S86CaseTwoPack
import SuperPolyChar2.Part63S86CaseTwoLocalFinal
import Char2Chowla.Part27b1ACauchySchwarzAndCongrFq

/-! Actual pointwise comparison: the small Fourier factors go into the
single merged sieve, and the other factors produce a genuine short
packed tag on each side. No unproved density or statistic is assumed. -/

namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b1A
open Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

def divFactor (u : K[X]→ℝ) (F P : K[X]) : ℝ := if P∣F then u P else 1

theorem pack_coprime {F h D M : K[X]} (fg : IsCoprime h F) (Df : D∣F) (My : M∣F+h) :
    IsCoprime D M := by
  apply (gcd_isUnit_iff D M).mp
  have f := (gcd_dvd_left D M).trans Df
  have y := (gcd_dvd_right D M).trans My
  exact fg.isUnit_of_dvd' ((dvd_add_right f).mp y) f

/-- Which primes are actually present is read from the polynomial, not
an independence approximation. -/
theorem low_product_actual {F : K[X]} (f0 : F ≠ 0) (u : K[X]→ℝ) {S : Finset K[X]}
    (hp : ∀ P∈S, P.Monic ∧ Irreducible P) :
    (∏ P∈S∩irredSuppK F,u P) = ∏ P∈S,divFactor u F P := by
  have e : S∩irredSuppK F = S.filter (·∣F) := by
    ext P
    rw [mem_inter,mem_filter]
    constructor
    · rintro ⟨hs,ht⟩
      exact ⟨hs,((mem_irredSuppK_iff f0).mp ht).2.2⟩
    · rintro ⟨hs,ht⟩
      exact ⟨hs,(mem_irredSuppK_iff f0).mpr ⟨(hp P hs).1,(hp P hs).2,ht⟩⟩
  rw [e,prod_filter]
  rfl

/-- Dropping primes in D M pointwise costs nothing here; their exact
cost of at most two per prime is paid *only in the CRT model*. -/
theorem actual_low_factor_le {F h D M : K[X]} (fg : IsCoprime h F)
    {L R : Finset K[X]} (sp : ∀ P∈L∪R, Prime P)
    (f y : K[X]→ℝ) (f0 : ∀ P, 0≤f P) (f1 : ∀ P, f P≤1)
    (y0 : ∀ P, 0≤y P) (y1 : ∀ P, y P≤1) :
    (∏ P∈L,divFactor f F P)*(∏ P∈R,divFactor y (F+h) P) ≤
      ∏ P∈(L∪R).filter (fun P => ¬P∣D*M),
        (1-mergedHit h (leftBad h L f) (rightBad h R y) F P) := by
  let S := L∪R
  let G := S.filter (fun P => ¬P∣D*M)
  let Bf (P : K[X]) := if P∈L then divFactor f F P else 1
  let By (P : K[X]) := if P∈R then divFactor y (F+h) P else 1
  let g (P : K[X]) := Bf P * By P
  have hf : ∏ P∈S,Bf P = ∏ P∈L,divFactor f F P := by
    unfold Bf
    rw [prod_ite,filter_mem_eq_inter,inter_eq_right.mpr (subset_union_left : L⊆S)]
    simp
  have hy : ∏ P∈S,By P = ∏ P∈R,divFactor y (F+h) P := by
    unfold By
    rw [prod_ite,filter_mem_eq_inter,inter_eq_right.mpr (subset_union_right : R⊆S)]
    simp
  have gg (P : K[X]) (hp : P∈S) :
      g P = 1-mergedHit h (leftBad h L f) (rightBad h R y) F P := by
    by_cases hh : P∣h
    · have hn : ¬P∣F := fun H => (sp P hp).not_isUnit (fg.isUnit_of_dvd' hh H)
      have hN : ¬P∣F+h := fun H => hn ((dvd_add_left hh).mp H)
      simp [g,Bf,By,divFactor,mergedHit,hn,hN]
    · by_cases hf : P∣F
      · have hN : ¬P∣F+h := fun H => hh ((dvd_add_right hf).mp H)
        by_cases hL : P∈L <;> simp [g,Bf,By,divFactor,mergedHit,leftBad,hL,hh,hf,hN]
      · by_cases hY : P∣F+h
        · by_cases hR : P∈R <;> simp [g,Bf,By,divFactor,mergedHit,rightBad,hY,hh,hf,hR]
        · simp [g,Bf,By,divFactor,mergedHit,hf,hY]
  have f01 (P : K[X]) : 0≤Bf P ∧ Bf P≤1 := by
    unfold Bf divFactor
    split_ifs <;> simp [f0 P,f1 P]
  have y01 (P : K[X]) : 0≤By P ∧ By P≤1 := by
    unfold By divFactor
    split_ifs <;> simp [y0 P,y1 P]
  rw [←hf,←hy,←prod_mul_distrib]
  change (∏ P∈S,g P) ≤ _
  have sub : G⊆S := filter_subset _ _
  rw [←prod_sdiff sub]
  refine (mul_le_of_le_one_left (prod_nonneg (fun P _ => mul_nonneg (f01 P).1 (y01 P).1))
    (prod_le_one₀ (fun P _ => mul_nonneg (f01 P).1 (y01 P).1)
      (fun P _ => (mul_le_mul (f01 P).2 (y01 P).2 (y01 P).1 (by norm_num)).trans_eq (by norm_num)))).trans_eq ?_
  exact prod_congr rfl fun P hp => gg P (sub hp)

variable [Fintype K] [CharP K 2]

/-- Selected pack tags are actual subsets of the prime band. The weight
lost by dropping the linear factors is at most B^q, once per side. -/
theorem actual_pack_factor {F : K[X]} (fm : F.Monic) (z : ℕ)
    (u : K[X]→ℝ) {B : ℝ} (hB : 1≤B) (u0 : ∀ P, 0≤u P) (uB : ∀ P, u P≤B) :
    ∃ T ⊆ primeBand K (z+1) F.natDegree,
      (∏ P∈T,P) ∣ F ∧ (∏ P∈T,P).natDegree ≤ F.natDegree/100 ∧
      (∏ P∈irredSuppK F,u P) ≤
        B^(qK K+99)*(B^202)^T.card * ∏ P∈primeBand K 2 z,divFactor u F P := by
  let S := irredSuppK F
  let LL := S.filter (fun P => P.natDegree<2)
  let U := S.filter (fun P => ¬ P.natDegree<2)
  let L := U.filter (fun P => P.natDegree≤z)
  let R := U.filter (fun P => ¬P.natDegree≤z)
  have UP : U ⊆ S := filter_subset _ _
  have RP : R ⊆ S := (filter_subset _ _).trans UP
  obtain ⟨D,dm,ds,df,dd,rr,hu⟩ :=
    large_factor_pack fm RP hB u (fun P _ => u0 P) (fun P _ => uB P)
  let T := irredSuppK D
  have hT : T⊆primeBand K (z+1) F.natDegree := by
    intro P hp
    have hP := rr hp
    have hp' := RP hP
    have dP : z+1≤P.natDegree := by
      have hle := (mem_filter.mp hP).2
      omega
    have dp : P.natDegree≤F.natDegree :=
      natDegree_le_of_dvd ((mem_irredSuppK_iff fm.ne_zero).mp hp').2.2 fm.ne_zero
    exact mem_biUnion.mpr ⟨P.natDegree,mem_Icc.mpr ⟨dP,dp⟩,
      mem_monicIrredFinsetK_iff.mpr ⟨monic_of_mem_irredSuppK hp',
        irreducible_of_mem_irredSuppK hp',rfl⟩⟩
  have Td : (∏ P∈T,P)=D := (eq_prod_irredSuppK_of_monic_sqf dm ds).symm
  have lcard : LL.card≤qK K := by
    have sub : LL⊆monicIrredFinsetK K 1 := by
      intro P hp
      have hP := (mem_filter.mp hp).1
      have irr := irreducible_of_mem_irredSuppK hP
      have hd := (mem_filter.mp hp).2
      have hpos := irr.natDegree_pos
      exact mem_monicIrredFinsetK_iff.mpr ⟨monic_of_mem_irredSuppK hP,irr,by omega⟩
    exact (card_le_card sub).trans (by simpa [Iq] using Iq_upper_bound (K:=K) (by decide : 0<1))
  have hL : L = primeBand K 2 z ∩ S := by
    ext P
    simp only [L,U,mem_filter,mem_inter,primeBand,mem_biUnion]
    constructor
    · rintro ⟨⟨hp,h2⟩,hz⟩
      exact ⟨⟨P.natDegree,mem_Icc.mpr ⟨by omega,hz⟩,mem_monicIrredFinsetK_iff.mpr
        ⟨monic_of_mem_irredSuppK hp,irreducible_of_mem_irredSuppK hp,rfl⟩⟩,hp⟩
    · rintro ⟨⟨d,hd,hP⟩,hp⟩
      have de := (mem_monicIrredFinsetK_iff.mp hP).2.2
      have h := mem_Icc.mp hd
      exact ⟨⟨hp,by omega⟩,by omega⟩
  have low : (∏ P∈L,u P)=∏ P∈primeBand K 2 z,divFactor u F P := by
    rw [hL]
    apply low_product_actual fm.ne_zero u
    intro P hp
    obtain ⟨d,_,hP⟩ := mem_biUnion.mp hp
    exact ⟨(mem_monicIrredFinsetK_iff.mp hP).1,(mem_monicIrredFinsetK_iff.mp hP).2.1⟩
  refine ⟨T,hT,by rwa [Td],by rwa [Td],?_⟩
  have hp : (∏ P∈S,u P)=(∏ P∈LL,u P)*(∏ P∈L,u P)*(∏ P∈R,u P) := by
    rw [mul_assoc,show (∏ P∈L,u P)*(∏ P∈R,u P)=∏ P∈U,u P from
      prod_filter_mul_prod_filter_not _ _ _,prod_filter_mul_prod_filter_not _ _ _]
  rw [hp]
  have hh : (∏ P∈LL,u P)≤B^qK K := by
    calc
      _ ≤ ∏ _P∈LL,B := prod_le_prod₀ (fun P _ => u0 P) (fun P _ => uB P)
      _ = B^LL.card := by simp
      _ ≤ _ := pow_le_pow_right₀ hB lcard
  have nL : 0≤∏ P∈L,u P := prod_nonneg (fun P _ => u0 P)
  have nR : 0≤∏ P∈R,u P := prod_nonneg (fun P _ => u0 P)
  apply (mul_le_mul (mul_le_mul hh le_rfl nL (by positivity)) hu nR (by positivity)).trans_eq
  rw [low,pow_add]
  ring

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.actual_low_factor_le
#print axioms SuperPolyChar2.Part63.S86CaseTwo.actual_pack_factor
