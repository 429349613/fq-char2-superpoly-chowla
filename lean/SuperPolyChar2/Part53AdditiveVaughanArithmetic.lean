import SuperPolyChar2.Part52PrimeVaughan

/-! Pointwise Vaughan arithmetic before applying any phase. -/
namespace SuperPolyChar2.Part53AdditiveVaughanArithmetic

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C Part36b1b Part46f Part46h1 Part47j Part52PrimeVaughan
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- Dirichlet convolution over the actual monic polynomial divisors.
No multiplicative character is part of the definition. -/
def convolution (a b : K[X] → ℤ) (F : K[X]) : ℤ :=
  ∑ D ∈ monicDivisorsK F, a D * b (F /ₘ D)

private theorem quotient_data {F D : K[X]} (hF : F.Monic) (hD : D∈monicDivisorsK F) :
    D.Monic ∧ (F /ₘ D).Monic ∧ F=D*(F /ₘ D) := by
  obtain ⟨dm,E,eq⟩ := (mem_monicDivisorsK hF.ne_zero).mp hD
  obtain em := Monic.of_mul_monic_left dm (eq ▸ hF)
  refine ⟨dm, ?_, ?_⟩
  · rw [eq, mul_divByMonic_cancel_left _ dm]
    exact em
  · rw [eq, mul_divByMonic_cancel_left _ dm]

private theorem mem_divisors {F D : K[X]} (hF : F.Monic) (hD : D.Monic) (dvd : D∣F) :
    D ∈ monicDivisorsK F :=
  (mem_monicDivisorsK hF.ne_zero).mpr ⟨hD,dvd⟩

theorem convolution_comm (a b : K[X] → ℤ) {F : K[X]} (hF : F.Monic) :
    convolution a b F = convolution b a F := by
  unfold convolution
  refine sum_bij' (fun D _ => F /ₘ D) (fun E _ => F /ₘ E) ?_ ?_ ?_ ?_ ?_
  · intro D hD
    obtain ⟨_,dq,eq⟩ := quotient_data hF hD
    exact mem_divisors hF dq ⟨D,by rw [mul_comm]; exact eq⟩
  · intro E hE
    obtain ⟨_,eqm,eq⟩ := quotient_data hF hE
    exact mem_divisors hF eqm ⟨E,by rw [mul_comm]; exact eq⟩
  · intro D hD
    obtain ⟨_,dq,eq⟩ := quotient_data hF hD
    conv_lhs => enter [1]; rw [eq, mul_comm]
    rw [mul_divByMonic_cancel_left _ dq]
  · intro E hE
    obtain ⟨_,eqm,eq⟩ := quotient_data hF hE
    conv_lhs => enter [1]; rw [eq, mul_comm]
    rw [mul_divByMonic_cancel_left _ eqm]
  · intro D hD
    obtain ⟨_,dq,eq⟩ := quotient_data hF hD
    have qq : F /ₘ (F /ₘ D)=D := by
      conv_lhs => enter [1]; rw [eq, mul_comm]
      rw [mul_divByMonic_cancel_left _ dq]
    rw [qq,mul_comm]

/-- Actual associativity, using the explicit bijection
`(D,E) ↔ (E,D/E)` in the two divisor lattices of a monic `F`. -/
theorem convolution_assoc (a b c : K[X] → ℤ) {F : K[X]} (hF : F.Monic) :
    convolution (convolution a b) c F = convolution a (convolution b c) F := by
  unfold convolution
  simp only [sum_mul,mul_sum,sum_sigma']
  let S := (monicDivisorsK F).sigma (fun D => monicDivisorsK D)
  let T := (monicDivisorsK F).sigma (fun E => monicDivisorsK (F /ₘ E))
  have forward (x : K[X] × K[X]) (hx : Sigma.mk x.1 x.2 ∈ S) :
      Sigma.mk x.2 (x.1 /ₘ x.2) ∈ T := by
    obtain ⟨hD,hE⟩ := mem_sigma.mp hx
    obtain ⟨dm,fq,F_eq⟩ := quotient_data hF hD
    obtain ⟨em,eqm,D_eq⟩ := quotient_data dm hE
    refine mem_sigma.mpr ⟨mem_divisors hF em ⟨(x.1 /ₘ x.2)*(F /ₘ x.1),?_⟩, ?_⟩
    · conv_lhs => rw [F_eq]
      conv_lhs => enter [1]; rw [D_eq]
      exact mul_assoc _ _ _
    · have eq : F /ₘ x.2 = (x.1 /ₘ x.2)*(F /ₘ x.1) := by
        conv_lhs => enter [1]; rw [F_eq]
        conv_lhs => enter [1,1]; rw [D_eq]
        rw [mul_assoc,mul_divByMonic_cancel_left _ em]
      rw [eq]
      exact mem_divisors (eqm.mul fq) eqm (dvd_mul_right _ _)
  have backward (x : K[X] × K[X]) (hx : Sigma.mk x.1 x.2 ∈ T) :
      Sigma.mk (x.1*x.2) x.1 ∈ S := by
    obtain ⟨hE,hV⟩ := mem_sigma.mp hx
    obtain ⟨em,fq,F_eq⟩ := quotient_data hF hE
    obtain ⟨vm,_,fq_eq⟩ := quotient_data fq hV
    refine mem_sigma.mpr ⟨mem_divisors hF (em.mul vm) ⟨(F /ₘ x.1) /ₘ x.2,?_⟩,
      mem_divisors (em.mul vm) em (dvd_mul_right _ _)⟩
    conv_lhs => rw [F_eq]
    conv_lhs => enter [2]; rw [fq_eq]
    exact (mul_assoc _ _ _).symm
  refine sum_bij'
    (fun x _ => (⟨x.2, x.1 /ₘ x.2⟩ : Σ _ : K[X], K[X]))
    (fun y _ => (⟨y.1*y.2, y.1⟩ : Σ _ : K[X], K[X]))
    (fun x hx => forward (x.1,x.2) (by cases x; exact hx))
    (fun y hy => backward (y.1,y.2) (by cases y; exact hy)) ?_ ?_ ?_
  · rintro ⟨D,E⟩ h
    obtain ⟨hD,hE⟩ := mem_sigma.mp h
    obtain ⟨dm,_,_⟩ := quotient_data hF hD
    obtain ⟨_,_,de⟩ := quotient_data dm hE
    rw [← de]
  · rintro ⟨E,V⟩ h
    obtain ⟨hE,_⟩ := mem_sigma.mp h
    obtain ⟨em,_,_⟩ := quotient_data hF hE
    simp only [mul_divByMonic_cancel_left _ em]
  · rintro ⟨D,E⟩ h
    obtain ⟨hD,hE⟩ := mem_sigma.mp h
    obtain ⟨dm,fq,F_eq⟩ := quotient_data hF hD
    obtain ⟨em,eqm,D_eq⟩ := quotient_data dm hE
    have Fq : F /ₘ E = (D /ₘ E)*(F /ₘ D) := by
      conv_lhs => enter [1]; rw [F_eq]
      conv_lhs => enter [1,1]; rw [D_eq]
      rw [mul_assoc,mul_divByMonic_cancel_left _ em]
    change (a E * b (D /ₘ E))*c (F /ₘ D) =
      a E * (b (D /ₘ E)*c ((F /ₘ E) /ₘ (D /ₘ E)))
    rw [Fq,mul_divByMonic_cancel_left _ eqm,mul_assoc]

/-- Usual von Mangoldt weight, with ambient degree intrinsic. -/
def mangoldt (F : K[X]) : ℤ := primePowerWeight F.natDegree F

def cutWeight (b : ℕ) (a : K[X] → ℤ) (F : K[X]) : ℤ :=
  if F.natDegree ≤ b then a F else 0

def unitWeight (F : K[X]) : ℤ := if F=1 then 1 else 0

private theorem conv_support_congr {a a' b b' : K[X] → ℤ} {F : K[X]} (hF : F.Monic)
    (ha : ∀ D, D.Monic → a D = a' D) (hb : ∀ D, D.Monic → b D = b' D) :
    convolution a b F = convolution a' b' F := by
  unfold convolution
  apply sum_congr rfl
  intro D hD
  obtain ⟨dm,qm,_⟩ := quotient_data hF hD
  rw [ha _ dm, hb _ qm]

@[simp] theorem convolution_unit_left (a : K[X] → ℤ) {F : K[X]} (hF : F.Monic) :
    convolution unitWeight a F = a F := by
  unfold convolution unitWeight
  rw [sum_eq_single (1:K[X])]
  · simp
  · intro D _ h
    simp [h]
  · intro hn
    exact (hn (mem_divisors hF monic_one (one_dvd _))).elim

theorem convolution_sub_left (a b c : K[X] → ℤ) (F : K[X]) :
    convolution (fun D => a D-b D) c F = convolution a c F-convolution b c F := by
  simp only [convolution, sub_mul, sum_sub_distrib]

theorem convolution_sub_right (a b c : K[X] → ℤ) (F : K[X]) :
    convolution a (fun D => b D-c D) F = convolution a b F-convolution a c F := by
  simp only [convolution, mul_sub, sum_sub_distrib]

theorem convolution_mobius_one {F : K[X]} (hF : F.Monic) :
    convolution muK (fun _=>1) F=unitWeight F := by
  simpa only [convolution,mul_one,unitWeight] using monic_divisor_mobius hF

/-- Actual Lambda times constant one, before twisting by any character. -/
theorem convolution_mangoldt_one {F : K[X]} (hF : F.Monic) :
    convolution mangoldt (fun _=>1) F = F.natDegree := by
  unfold convolution
  simp only [mul_one]
  let S := (monicDivisorsK F).filter (fun D=>0<D.natDegree)
  have restrict : ∑ D ∈ S, mangoldt D = ∑ D ∈ monicDivisorsK F, mangoldt D := by
    apply sum_subset (filter_subset _ _)
    intro D hm hn
    have z : D.natDegree=0 := by
      by_contra! h
      exact hn (mem_filter.mpr ⟨hm,by omega⟩)
    simp [mangoldt,z,primePowerWeight]
  rw [← restrict]
  have maps (D : K[X]) (hD : D∈S) : D.natDegree ∈ Icc 1 F.natDegree := by
    obtain ⟨hDv,dp⟩ := mem_filter.mp hD
    have hd := natDegree_le_of_dvd ((mem_monicDivisorsK hF.ne_zero).mp hDv).2 hF.ne_zero
    exact mem_Icc.mpr ⟨dp,hd⟩
  rw [← sum_fiberwise_of_maps_to maps mangoldt]
  have target := congrArg (fun n : ℕ => (n:ℤ)) (Part47i.prime_power_degree hF)
  push_cast at target
  rw [← target]
  apply sum_congr rfl
  intro j hj
  have jpos := (mem_Icc.mp hj).1
  let Sj := S.filter (fun D=>D.natDegree=j)
  have ew (D : K[X]) (hD : D∈Sj) : mangoldt D=primePowerWeight j D := by
    unfold mangoldt
    rw [(mem_filter.mp hD).2]
  change (∑ D∈Sj, mangoldt D)=_
  rw [sum_congr rfl ew]
  unfold primePowerWeight
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_comm]
  apply sum_congr rfl
  intro P hP
  obtain ⟨pm,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hP
  let R := P^(j/d)
  have rm : R.Monic := pm.pow _
  have rd : R.natDegree=j := by
    dsimp [R]
    rw [pm.natDegree_pow,pd,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
  have iffD (D : K[X]) (hD : D∈Sj) : R∣D ↔ D=R := by
    obtain ⟨⟨dv, _⟩, de⟩ := mem_filter.mp hD |>.imp_left mem_filter.mp
    have dm := ((mem_monicDivisorsK hF.ne_zero).mp dv).1
    exact ⟨fun hdv => (eq_of_monic_of_dvd_of_natDegree_le rm dm hdv
      (by rw [rd,de])), fun eq => eq ▸ dvd_rfl⟩
  have memR : R∈Sj ↔ R∣F := by
    constructor
    · intro h
      exact (mem_monicDivisorsK hF.ne_zero).mp (mem_filter.mp (mem_filter.mp h).1).1 |>.2
    · intro h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_divisors hF rm h,by rw [rd]; omega⟩,rd⟩
  change (∑ D∈Sj, if R∣D then (d:ℤ) else 0)= if R∣F then (d:ℤ) else 0
  rw [sum_congr rfl (fun D hD => if_congr (iffD D hD) rfl rfl)]
  by_cases h : R∣F
  · rw [ite_eq_left h,sum_eq_single R]
    · simp
    · intro D _ ne
      simp [ne]
    · intro hn
      exact (hn (memR.mpr h)).elim
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro D hD
    have ne : D≠R := fun eq => h (memR.mp (eq ▸ hD))
    simp [ne]

/-- Polynomial Vaughan's identity over the original polynomial ring,
not after summing against a multiplicative character. -/
theorem pointwise_vaughan (u v : ℕ) {F : K[X]} (hF : F.Monic) :
    mangoldt F =
    cutWeight u mangoldt F +
      convolution (cutWeight v muK) (fun D => (D.natDegree:ℤ)) F -
      convolution (convolution (cutWeight v muK) (fun _=>1)) (cutWeight u mangoldt) F +
      convolution (convolution (fun D => muK D-cutWeight v muK D) (fun _=>1))
        (fun D => mangoldt D-cutWeight u mangoldt D) F := by
  let C := cutWeight v (muK (K:=K))
  let V := cutWeight u (mangoldt (K:=K))
  let O : K[X] → ℤ := fun _ => 1
  let E := mangoldt (K:=K)
  let G : K[X] → ℤ := fun D => E D - V D
  have first : convolution (convolution (fun D => muK D-C D) O) G F =
      G F - convolution (convolution C O) G F := by
    rw [conv_support_congr hF (fun D _=>convolution_sub_left muK C O D) (fun _ _=>rfl),
      convolution_sub_left,
      conv_support_congr hF (fun D dm=>convolution_mobius_one dm) (fun _ _=>rfl),
      convolution_unit_left G hF]
  have second : convolution (convolution C O) E F =
      convolution C (fun D => (D.natDegree:ℤ)) F := by
    rw [convolution_assoc C O E hF]
    apply conv_support_congr hF (fun _ _=>rfl)
    intro D dm
    exact (convolution_comm O E dm).trans (convolution_mangoldt_one dm)
  change E F = V F + convolution C (fun D => (D.natDegree:ℤ)) F -
    convolution (convolution C O) V F + convolution (convolution (fun D => muK D-C D) O) G F
  rw [first,← second,show convolution (convolution C O) G F =
    convolution (convolution C O) E F-convolution (convolution C O) V F from
      convolution_sub_right _ E V F]
  dsimp [G]
  ring

private theorem phase_factor_layer {S : Type*} [AddCommMonoid S] {D : K[X]} (hD : D.Monic) {n : ℕ} (dn : D.natDegree≤n)
    (v : K[X]→S) :
    (∑ G ∈ monics K (n-D.natDegree), v G) =
      ∑ F ∈ monics K n, if D∣F then v (F /ₘ D) else 0 := by
  classical
  rw [←sum_filter]
  refine sum_bij (fun G _ => D*G) ?_ ?_ ?_ ?_
  · intro G hg
    obtain ⟨hm,hd⟩ := mem_monic_layer.mp hg
    exact mem_filter.mpr ⟨mem_monic_layer.mpr ⟨hD.mul hm,by rw [hD.natDegree_mul hm,hd];omega⟩,
      dvd_mul_right ..⟩
  · intro G _ H _ he; exact mul_left_cancel₀ hD.ne_zero he
  · intro F hf
    obtain ⟨hF,G,rfl⟩ := mem_filter.mp hf
    obtain ⟨hm,hd⟩ := mem_monic_layer.mp hF
    have hG := Monic.of_mul_monic_left hD hm
    exact ⟨G,mem_monic_layer.mpr ⟨hG,by rw [hD.natDegree_mul hG] at hd;omega⟩,rfl⟩
  · intro G _; rw [mul_divByMonic_cancel_left _ hD]

/-- Reindex an arbitrary function of two factors; the phase need not split. -/
theorem pair_layer {S : Type*} [AddCommMonoid S] (v : K[X] → K[X] → S) (n : ℕ) :
    (∑ j ∈ range (n+1), ∑ D ∈ monics K j, ∑ G ∈ monics K (n-j), v D G) =
      ∑ F ∈ monics K n, ∑ D ∈ monicDivisorsK F, v D (F /ₘ D) := by
  let W (D : K[X]) := ∑ F ∈ monics K n, if D ∣ F then v D (F /ₘ D) else 0
  have hdeg (D) (hd : D ∈ monicDegLeFinsetK K n) :
      D.natDegree ∈ range (n+1) := mem_range.mpr (by have := (mem_monicDegLeFinsetK.mp hd).2; omega)
  calc
    _ = ∑ j ∈ range (n+1), ∑ D ∈ (monicDegLeFinsetK K n).filter (fun D => D.natDegree=j), W D := by
      apply sum_congr rfl
      intro j hj
      have he : (monicDegLeFinsetK K n).filter (fun D => D.natDegree=j) = monics K j := by
        ext D; simp only [mem_filter,mem_monicDegLeFinsetK,mem_monic_layer]
        have := mem_range.mp hj
        constructor <;> rintro ⟨h,e⟩
        · exact ⟨h.1,e⟩
        · exact ⟨⟨h,by omega⟩,e⟩
      rw [he]
      apply sum_congr rfl
      intro D hD
      obtain ⟨hm,hd⟩ := mem_monic_layer.mp hD
      have H := phase_factor_layer hm (show D.natDegree≤n by have := mem_range.mp hj; omega)
        (fun G => v D G)
      rw [hd] at H
      exact H
    _ = ∑ D ∈ monicDegLeFinsetK K n, W D := sum_fiberwise_of_maps_to hdeg W
    _ = _ := by
      dsimp only [W]
      rw [sum_comm]
      apply sum_congr rfl
      intro F hF
      rw [←sum_filter]
      congr 1
      unfold monicDivisorsK
      rw [(mem_monic_layer.mp hF).2]

/-- The actual convolution weighted by an arbitrary, potentially additive, phase. -/
theorem phase_layer_convolution (a b : K[X] → ℤ) (phase : K[X] → ℝ) (n : ℕ) :
    (∑ F ∈ monics K n, (convolution a b F : ℝ) * phase F) =
      ∑ j ∈ range (n+1), ∑ D ∈ monics K j, ∑ G ∈ monics K (n-j),
        (a D : ℝ) * (b G : ℝ) * phase (D*G) := by
  rw [pair_layer (fun D G => (a D : ℝ) * (b G : ℝ) * phase (D*G))]
  apply sum_congr rfl
  intro F hF
  simp only [convolution, Int.cast_sum, Int.cast_mul, sum_mul]
  apply sum_congr rfl
  intro D hD
  rw [← (quotient_data (mem_monic_layer.mp hF).1 hD).2.2]

end
end SuperPolyChar2.Part53AdditiveVaughanArithmetic

#print axioms SuperPolyChar2.Part53AdditiveVaughanArithmetic.convolution_assoc



#print axioms SuperPolyChar2.Part53AdditiveVaughanArithmetic.pointwise_vaughan


#print axioms SuperPolyChar2.Part53AdditiveVaughanArithmetic.phase_layer_convolution
