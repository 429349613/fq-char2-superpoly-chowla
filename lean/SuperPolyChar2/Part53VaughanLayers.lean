import SuperPolyChar2.Part53HankelFrequency
import SuperPolyChar2.Part48e2DivisorMoment
import SuperPolyChar2.Part53AdditiveVaughanArithmetic
import SuperPolyChar2.Part53ActualTypeIIRank
import SuperPolyChar2.Part53TypeIRayBridge

namespace SuperPolyChar2.Part53VaughanLayers

open Polynomial Finset Part46f Part46h1
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2C Part36b1b
open Part53AdditiveVaughanArithmetic
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- Monic divisor and monic quotient, with exact degree accounting. -/
private theorem divisor_degrees {F D : K[X]} (hF : F.Monic)
    (hD : D ∈ monicDivisorsK F) :
    D.natDegree + (F /ₘ D).natDegree = F.natDegree := by
  obtain ⟨dm,E,eq⟩ := (mem_monicDivisorsK hF.ne_zero).mp hD
  have em := Monic.of_mul_monic_left dm (eq ▸ hF)
  rw [eq, mul_divByMonic_cancel_left _ dm, dm.natDegree_mul em]

/-- The grouped short weight in Type I really has support ≤ u+v. -/
theorem short_pair_support (a b : K[X] → ℤ) {u v : ℕ} {F : K[X]} (hF : F.Monic)
    (h : u+v < F.natDegree) : Part53AdditiveVaughanArithmetic.convolution (cutWeight v a) (cutWeight u b) F=0 := by
  unfold Part53AdditiveVaughanArithmetic.convolution
  apply sum_eq_zero
  intro D hD
  have he := divisor_degrees hF hD
  by_cases hd : D.natDegree ≤ v
  · have hg : ¬ (F /ₘ D).natDegree ≤ u := by omega
    simp [cutWeight,hg]
  · simp [cutWeight,hd]

/-- The long Möbius Part53AdditiveVaughanArithmetic.convolution vanishes on every layer at or below v. -/
theorem long_left_support (a : K[X] → ℤ) {v : ℕ} {F : K[X]} (hF : F.Monic)
    (h : F.natDegree ≤ v) :
    Part53AdditiveVaughanArithmetic.convolution (fun D => a D - cutWeight v a D) (fun _ => 1) F=0 := by
  unfold Part53AdditiveVaughanArithmetic.convolution
  apply sum_eq_zero
  intro D hD
  have he := divisor_degrees hF hD
  have hd : D.natDegree ≤ v := by omega
  simp [cutWeight,hd]

omit [Fintype K] in
theorem long_right_support (a : K[X] → ℤ) {u : ℕ} {G : K[X]} (h : G.natDegree ≤ u) :
    a G - cutWeight u a G = 0 := by simp [cutWeight,h]

/-- Reassociate the short-short factors before summing the complete long factor. -/
theorem group_short_pair (a b : K[X] → ℤ) (u v : ℕ) {F : K[X]} (hF : F.Monic) :
    Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution (cutWeight v a) (fun _ => 1)) (cutWeight u b) F =
    Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution (cutWeight v a) (cutWeight u b)) (fun _ => 1) F := by
  rw [convolution_assoc _ _ _ hF, convolution_assoc _ _ _ hF]
  change (∑ D ∈ monicDivisorsK F,
    cutWeight v a D * Part53AdditiveVaughanArithmetic.convolution (fun _ => 1) (cutWeight u b) (F /ₘ D)) =
      ∑ D ∈ monicDivisorsK F,
        cutWeight v a D * Part53AdditiveVaughanArithmetic.convolution (cutWeight u b) (fun _ => 1) (F /ₘ D)
  apply sum_congr rfl
  intro D hD
  obtain ⟨dm,E,eq⟩ := (mem_monicDivisorsK hF.ne_zero).mp hD
  have em := Monic.of_mul_monic_left dm (eq ▸ hF)
  have qm : (F /ₘ D).Monic := by rw [eq, mul_divByMonic_cancel_left _ dm]; exact em
  rw [convolution_comm (fun _ => 1) (cutWeight u b) qm]

/-- Exact interval truncation when at least one of the two factor weights is zero. -/
theorem filter_layers (a b : K[X] → ℤ) (phase : K[X] → ℝ) (n : ℕ)
    (good : ℕ → Prop) [DecidablePred good]
    (vanish : ∀ j, j ≤ n → ¬good j →
      (∀ D ∈ monics K j, a D = 0) ∨ (∀ G ∈ monics K (n-j), b G = 0)) :
    (∑ F ∈ monics K n, (Part53AdditiveVaughanArithmetic.convolution a b F : ℝ) * phase F) =
    ∑ j ∈ (range (n+1)).filter good, ∑ D ∈ monics K j, ∑ G ∈ monics K (n-j),
        (a D : ℝ) * (b G : ℝ) * phase (D*G) := by
  rw [phase_layer_convolution, sum_filter]
  apply sum_congr rfl
  intro j hj
  by_cases h : good j
  · simp [h]
  · simp only [h,ite_false]
    rcases vanish j (by have := mem_range.mp hj; omega) h with hL | hR
    · apply sum_eq_zero
      intro D hD
      simp [hL D hD]
    · apply sum_eq_zero
      intro D _
      apply sum_eq_zero
      intro G hG
      simp [hR G hG]


/-- The degree weight on the complete factor is constant within each Type I layer. -/
theorem typeI_degree_layers (a : K[X] → ℤ) (phase : K[X] → ℝ) (v n : ℕ) :
    (∑ F ∈ monics K n, (Part53AdditiveVaughanArithmetic.convolution (cutWeight v a) (fun G => (G.natDegree : ℤ)) F : ℝ)
      * phase F) =
    ∑ j ∈ (range (n+1)).filter (fun j => j ≤ v),
      ∑ D ∈ monics K j, ∑ G ∈ monics K (n-j), (a D : ℝ) * (n-j : ℕ) * phase (D*G) := by
  rw [filter_layers _ _ phase n (fun j => j≤v)]
  · apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro D hD
    apply sum_congr rfl
    intro G hG
    simp [cutWeight,(mem_monic_layer.mp hD).2,(mem_monic_layer.mp hG).2,(mem_filter.mp hj).2]
  · intro j _ hj
    exact Or.inl fun D hD => by simp [cutWeight,(mem_monic_layer.mp hD).2,hj]

theorem typeI_short_pair_layers (a b : K[X] → ℤ) (phase : K[X] → ℝ) (u v n : ℕ) :
    (∑ F ∈ monics K n, (Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution (cutWeight v a) (fun _ => 1))
      (cutWeight u b) F : ℝ) * phase F) =
    ∑ j ∈ (range (n+1)).filter (fun j => j ≤ u+v), ∑ D ∈ monics K j, ∑ G ∈ monics K (n-j),
      (Part53AdditiveVaughanArithmetic.convolution (cutWeight v a) (cutWeight u b) D : ℝ) * phase (D*G) := by
  calc
    _ = ∑ F ∈ monics K n, (Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution (cutWeight v a) (cutWeight u b))
      (fun _ => 1) F : ℝ) * phase F := by
        apply sum_congr rfl
        intro F hF
        rw [group_short_pair a b u v (mem_monic_layer.mp hF).1]
    _ = _ := by
      rw [filter_layers _ _ phase n (fun j => j≤u+v)]
      · simp
      · intro j _ hj
        exact Or.inl fun D hD => short_pair_support a b (mem_monic_layer.mp hD).1
          (by rw [(mem_monic_layer.mp hD).2]; omega)

theorem typeII_long_layers (a b : K[X] → ℤ) (phase : K[X] → ℝ) (u v n : ℕ) :
    (∑ F ∈ monics K n, (Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution (fun D => a D-cutWeight v a D) (fun _=>1))
      (fun G => b G-cutWeight u b G) F : ℝ) * phase F) =
    ∑ j ∈ (range (n+1)).filter (fun j => v<j ∧ u<n-j),
      ∑ D ∈ monics K j, ∑ G ∈ monics K (n-j),
        (Part53AdditiveVaughanArithmetic.convolution (fun D => a D-cutWeight v a D) (fun _=>1) D : ℝ) *
        (b G : ℝ) * phase (D*G) := by
  rw [filter_layers _ _ phase n (fun j => v<j ∧ u<n-j)]
  · apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro D _
    apply sum_congr rfl
    intro G hG
    have hd := (mem_filter.mp hj).2.2
    have he : ¬ G.natDegree≤u := by rw [(mem_monic_layer.mp hG).2]; omega
    simp [cutWeight,he]
  · intro j _ hj
    by_cases hv : j≤v
    · exact Or.inl fun D hD => long_left_support a (mem_monic_layer.mp hD).1
        (by rw [(mem_monic_layer.mp hD).2]; exact hv)
    · have hu : n-j≤u := by omega
      exact Or.inr fun G hG => long_right_support b
        (by rw [(mem_monic_layer.mp hG).2]; exact hu)


attribute [local instance] fintypeMonicDegK

/-- Long Type-II left weights cost only the usual divisor second moment. -/
theorem long_left_moment (a : K[X] → ℤ) (av : ∀ D, |a D| ≤ 1) (v A : ℕ) :
    (∑ D : MonicDegK K A,
      (Part53AdditiveVaughanArithmetic.convolution (fun G => a G - cutWeight v a G)
        (fun _ => 1) D.val : ℝ)^2) ≤ ((A+1:ℕ):ℝ)^3*(qK K:ℝ)^A := by
  apply le_trans _ (Part48e.divisor_second_moment (K:=K) A)
  apply sum_le_sum
  intro D _
  let t := Part53AdditiveVaughanArithmetic.convolution (fun G => a G - cutWeight v a G)
    (fun _ => 1) D.val
  change (t:ℝ)^2 ≤ ((monicDivisorsK D.val).card:ℝ)^2
  have bound : |t| ≤ ((monicDivisorsK D.val).card:ℤ) := by
    unfold t Part53AdditiveVaughanArithmetic.convolution
    simp only [mul_one]
    calc
      _ ≤ ∑ G ∈ monicDivisorsK D.val, |a G-cutWeight v a G| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _G ∈ monicDivisorsK D.val, (1:ℤ) := by
        apply sum_le_sum
        intro G _
        by_cases H : G.natDegree≤v <;> simp [cutWeight,H,av G]
      _ = _ := by simp
  have hr : |(t:ℝ)| ≤ ((monicDivisorsK D.val).card:ℝ) := by exact_mod_cast bound
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (t:ℝ)) hr 2

/-- Right Type-II prime-power weights cost degree squared. -/
theorem mangoldt_right_moment {B : ℕ} (hB : 0<B) :
    (∑ G : MonicDegK K B, (mangoldt G.val : ℝ)^2) ≤ (B:ℝ)^2*(qK K:ℝ)^B := by
  calc
    _ ≤ ∑ _G : MonicDegK K B, (B:ℝ)^2 := by
      apply sum_le_sum
      intro G _
      have b := Part52PrimeVaughan.primePowerWeight_bounds hB G.property.1 G.property.2
      have b' : 0 ≤ mangoldt G.val ∧ mangoldt G.val ≤ (B:ℤ) := by
        simpa only [mangoldt,G.property.2] using b
      exact pow_le_pow_left₀ (by exact_mod_cast b'.1) (by exact_mod_cast b'.2) 2
    _ = _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul,card_monicDegK,Nat.cast_pow]
      ring
section Binary

open Part53HayesBinary Part53TypeIRayBridge Part53ActualTypeIIRank
open Part53ActualFrequencyBridge Part53ArithmeticBoxes
attribute [local instance] fintypeMonicDegK

private theorem monic_sum_eq {S : Type*} [AddCommMonoid S] (w : K[X] → S) (j : ℕ) :
    ∑ D ∈ monics K j, w D = ∑ D : MonicDegK K j, w D.val := by
  classical
  rw [monics,sum_image (fun a _ b _ h => Subtype.ext h)]


private theorem binary_monic_sum {S : Type*} [AddCommMonoid S] (w : (ZMod 2)[X] → S) (j : ℕ) :
    ∑ D ∈ monics (ZMod 2) j, w D = ∑ D : MonicDegK (ZMod 2) j, w D.val := by
  have hu :
      @Finset.univ (MonicDegK (ZMod 2) j) (fintypeMonicDegK (ZMod 2) j) =
      @Finset.univ (MonicDegK (ZMod 2) j) (Char2Chowla.Part7.instFintypeMonicDeg j) := by
    ext
    simp
  have h := monic_sum_eq w j
  rw [hu] at h
  exact h
/-- The actual real-valued Walsh phase vanishes on each complete long block,
unless the input frequency has a reduced pure rational mode of degree ≤ j. -/
theorem actual_typeI_vanish {n j m : ℕ} (gamma : Digits n) (split : j+m=n)
    (w : (ZMod 2)[X] → ℝ)
    (off : ¬ ∃ M a : (ZMod 2)[X], M.Monic ∧ IsUnit (AdjoinRoot.mk M a) ∧
      M.natDegree≤j ∧ ∀ i : Fin n, gamma i=ratBit M a i.val) :
    (∑ D ∈ monics (ZMod 2) j, ∑ G ∈ monics (ZMod 2) m,
      w D * asSign (additiveEval gamma (D*G))) = 0 := by
  apply sum_eq_zero
  intro D hD
  rw [←mul_sum,mul_eq_zero]
  right
  have hdm := mem_monic_layer.mp hD
  have no : longRow gamma D m ≠ 0 := by
    intro h
    obtain ⟨M,a,hm,ha,hd,he⟩ := rational_of_typeI_zero_row gamma hdm.1
      (by rw [hdm.2,split]) h
    exact off ⟨M,a,hm,ha,(by simpa only [hdm.2] using hd),he⟩
  have hc := typeI_complete_monic_sum gamma D m
  rw [ite_eq_right no] at hc
  have hz : (∑ G ∈ monics (ZMod 2) m,
      Part53HayesActualMass.sign (additiveEval gamma (D*G))) = 0 :=
    (binary_monic_sum (fun G => Part53HayesActualMass.sign (additiveEval gamma (D*G))) m).trans hc
  have HR := congrArg Complex.re hz
  simp only [Complex.re_sum,Complex.zero_re,Part53HayesActualMass.sign,Complex.intCast_re] at HR
  exact HR

set_option maxHeartbeats 1000000 in
/-- Actual Type II layer with polynomial factors only, isolating the exact
arithmetic second moments required for logarithmic rank cutoffs. -/
theorem actual_typeII_layer {A B : ℕ} (z : (ZMod 2)[X]→+(ZMod 2))
    (a b : (ZMod 2)[X] → ℤ) :
    ((∑ D ∈ monics (ZMod 2) A, ∑ G ∈ monics (ZMod 2) B,
      (a D : ℝ) * (b G : ℝ) * asSign (z (D*G))) / (Fintype.card (Digits B):ℝ))^2 ≤
      (∑ x : Digits A, (a (monicOf x).val : ℝ)^2) *
      ((2:ℝ)^(A-(distributionMatrix z A B).rank) *
      ((∑ y : Digits B, (b (monicOf y).val : ℝ)^2)/(Fintype.card (Digits B):ℝ))) := by
  let w (D G : (ZMod 2)[X]) := (a D : ℝ) * (b G : ℝ) * asSign (z (D*G))
  have inner (D : (ZMod 2)[X]) :
      (∑ G ∈ monics (ZMod 2) B, w D G) = ∑ y : Digits B, w D (monicOf y).val := by
    rw [binary_monic_sum (w D) B]
    exact (Fintype.sum_equiv (monicEquiv B) (fun y => w D (monicOf y).val)
      (fun G => w D G.val) (fun _ => rfl)).symm
  have sum_eq :
      (∑ D ∈ monics (ZMod 2) A, ∑ G ∈ monics (ZMod 2) B, w D G) =
      ∑ x : Digits A, ∑ y : Digits B, w (monicOf x).val (monicOf y).val := by
    calc
      _ = ∑ D ∈ monics (ZMod 2) A, ∑ y : Digits B, w D (monicOf y).val :=
        sum_congr rfl (fun D _ => inner D)
      _ = ∑ D : MonicDegK (ZMod 2) A, ∑ y : Digits B, w D.val (monicOf y).val :=
        binary_monic_sum (fun D => ∑ y : Digits B, w D (monicOf y).val) A
      _ = _ := (Fintype.sum_equiv (monicEquiv A)
        (fun x => ∑ y : Digits B, w (monicOf x).val (monicOf y).val)
        (fun D => ∑ y : Digits B, w D.val (monicOf y).val) (fun _ => rfl)).symm
  change ((∑ D ∈ monics (ZMod 2) A, ∑ G ∈ monics (ZMod 2) B, w D G) /
    (Fintype.card (Digits B):ℝ))^2 ≤ _
  rw [sum_eq]
  have h := actual_typeII_rank_bound (A:=A) (B:=B) z
    (fun x => (a (monicOf x).val : ℝ)) (fun y => (b (monicOf y).val : ℝ))
  refine le_trans ?_ h
  apply le_of_eq
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  have e :
      (∑ y : Digits B, w (monicOf x).val (monicOf y).val) =
      (a (monicOf x).val : ℝ) *
        ∑ y : Digits B, (b (monicOf y).val : ℝ) *
          asSign (z ((monicOf x).val*(monicOf y).val)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    exact mul_assoc _ _ _
  rw [e,mul_div_assoc]


theorem digitFunctional_agrees {n : ℕ} (gamma : Digits n) (P : (ZMod 2)[X]) :
    digitFunctional gamma P = additiveEval gamma P := by
  rw [additiveEval_pairing]
  rfl

/-- With exact Type I annihilation, only the central Vaughan layers remain. -/
theorem mangoldt_phase_off_typeI {n u v : ℕ} (hn : u<n) (gamma : Digits n)
    (off : ¬ ∃ M a : (ZMod 2)[X], M.Monic ∧ IsUnit (AdjoinRoot.mk M a) ∧
      M.natDegree≤u+v ∧ ∀ i : Fin n, gamma i=ratBit M a i.val) :
    let a := muK (K:=ZMod 2)
    let b := mangoldt (K:=ZMod 2)
    let phase (F : (ZMod 2)[X]) := asSign (digitFunctional gamma F)
    (∑ F ∈ monics (ZMod 2) n, (b F : ℝ)*phase F) =
      ∑ j ∈ (range (n+1)).filter (fun j => v<j ∧ u<n-j),
        ∑ D ∈ monics (ZMod 2) j, ∑ G ∈ monics (ZMod 2) (n-j),
          (Part53AdditiveVaughanArithmetic.convolution (fun D => a D-cutWeight v a D)
            (fun _=>1) D : ℝ) * (b G : ℝ) * phase (D*G) := by
  dsimp only
  let a := muK (K:=ZMod 2)
  let b := mangoldt (K:=ZMod 2)
  let phase (F : (ZMod 2)[X]) := asSign (digitFunctional gamma F)
  let c := Part53AdditiveVaughanArithmetic.convolution (cutWeight v a)
    (fun G => (G.natDegree : ℤ))
  let d := Part53AdditiveVaughanArithmetic.convolution
    (Part53AdditiveVaughanArithmetic.convolution (cutWeight v a) (fun _=>1)) (cutWeight u b)
  let e := Part53AdditiveVaughanArithmetic.convolution
    (Part53AdditiveVaughanArithmetic.convolution (fun D => a D-cutWeight v a D) (fun _=>1))
    (fun G => b G-cutWeight u b G)
  have H (F) (hf : F ∈ monics (ZMod 2) n) : b F = c F - d F + e F := by
    have vaughan := pointwise_vaughan u v (mem_monic_layer.mp hf).1
    have no : ¬ F.natDegree ≤ u := by rw [(mem_monic_layer.mp hf).2]; omega
    rw [show cutWeight u mangoldt F=0 by simp [cutWeight,no],zero_add] at vaughan
    exact vaughan
  have off_j (j : ℕ) (hj : j≤u+v) :
      ¬ ∃ M a : (ZMod 2)[X], M.Monic ∧ IsUnit (AdjoinRoot.mk M a) ∧
      M.natDegree≤j ∧ ∀ i : Fin n, gamma i=ratBit M a i.val := by
    rintro ⟨M,a,hm,ha,hda,he⟩
    exact off ⟨M,a,hm,ha,hda.trans hj,he⟩
  have hC : (∑ F ∈ monics (ZMod 2) n, (c F : ℝ)*phase F)=0 := by
    dsimp only [c]
    rw [typeI_degree_layers]
    apply sum_eq_zero
    intro j hj
    obtain ⟨hj1,hj2⟩ := mem_filter.mp hj
    have hjn : j≤n := by have := mem_range.mp hj1; omega
    unfold phase
    simp only [digitFunctional_agrees]
    exact actual_typeI_vanish gamma (Nat.add_sub_of_le hjn)
      (fun D => (a D : ℝ)*(n-j:ℕ)) (off_j j (by omega))
  have hD : (∑ F ∈ monics (ZMod 2) n, (d F : ℝ)*phase F)=0 := by
    dsimp only [d]
    rw [typeI_short_pair_layers]
    apply sum_eq_zero
    intro j hj
    obtain ⟨hj1,hj2⟩ := mem_filter.mp hj
    have hjn : j≤n := by have := mem_range.mp hj1; omega
    unfold phase
    simp only [digitFunctional_agrees]
    exact actual_typeI_vanish gamma (Nat.add_sub_of_le hjn) _ (off_j j hj2)
  change ∑ F ∈ monics (ZMod 2) n, (b F : ℝ)*phase F = _
  rw [← typeII_long_layers a b phase u v n]
  change ∑ F ∈ monics (ZMod 2) n, (b F : ℝ)*phase F = ∑ F ∈ monics (ZMod 2) n, (e F : ℝ)*phase F
  rw [sum_congr rfl (fun F hf => congrArg (fun t : ℤ => (t:ℝ)*phase F) (H F hf))]
  simp only [Int.cast_add,Int.cast_sub,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,hC,hD,
    sub_self,zero_add]

/-- A binary Walsh frequency outside the bounded mixed-ray set has the
requisite rank in each central Vaughan block. -/
theorem rank_at_least_off_ray {n A B R : ℕ} (gamma : Digits n) (split : n=A+B)
    (ha : R≤A) (hb : R≤B)
    (off : ¬ ∃ N c : (ZMod 2)[X], ∃ k : ℕ, k ≤ n ∧ N.Monic ∧
      IsUnit (AdjoinRoot.mk N c) ∧ N.natDegree+k≤R ∧
      ∃ b : Digits k, ∀ i : Fin n, gamma i=ratBit N c i.val+upperBit b i) :
    R ≤ (distributionMatrix (digitFunctional gamma) A B).rank := by
  have HM : distributionMatrix (digitFunctional gamma) A B =
      Part53HankelCore.hankel (extendDigits gamma) A B := by
    ext i j
    change digitFunctional gamma (monomial (i.val+j.val) 1) =
      extendDigits gamma (i.val+j.val)
    rw [digitFunctional_agrees]
    unfold additiveEval
    by_cases hh : i.val+j.val<n
    · rw [sum_eq_single (i.val+j.val)]
      · simp [coeff_monomial]
      · intro t _ hne
        simp [coeff_monomial,Ne.symm hne]
      · simp [hh]
    · rw [show extendDigits gamma (i.val+j.val)=0 by simp [extendDigits,hh]]
      apply sum_eq_zero
      intro t ht
      have hne : i.val+j.val ≠ t := by have := mem_range.mp ht; omega
      simp [coeff_monomial,hne]
  rw [HM]
  by_contra h
  have hr : (Part53HankelCore.hankel (extendDigits gamma) A B).rank < min A B := by
    omega
  obtain ⟨N,c,k,hk,hm,hu,hdeg,b,he⟩ :=
    Part53HankelFrequency.rational_tail_of_deficient_hankel gamma split hr
  exact off ⟨N,c,k,hk,hm,hu,by omega,b,he⟩

/-- Arithmetic Type II rank bound with a polynomial budget and no unknown
weight moments. The long factor is divided by its exact cardinality. -/
theorem mangoldt_typeII_layer_bound {A B : ℕ} (hB : 0<B) (v : ℕ)
    (z : (ZMod 2)[X]→+(ZMod 2)) :
    let a := Part53AdditiveVaughanArithmetic.convolution
      (fun D : (ZMod 2)[X] => muK D-cutWeight v muK D) (fun _=>1)
    ((∑ D ∈ monics (ZMod 2) A, ∑ G ∈ monics (ZMod 2) B,
      (a D : ℝ) * (mangoldt G : ℝ) * asSign (z (D*G))) / (2:ℝ)^B)^2 ≤
       ((A+1:ℕ):ℝ)^3 * (B:ℝ)^2 * (2:ℝ)^(2*A-(distributionMatrix z A B).rank) := by
  dsimp only
  let a := Part53AdditiveVaughanArithmetic.convolution
      (fun D : (ZMod 2)[X] => muK D-cutWeight v muK D) (fun _=>1)
  have hLeft := long_left_moment (K:=ZMod 2) muK abs_muK_le_one v A
  have hRight := mangoldt_right_moment (K:=ZMod 2) hB
  have hq : qK (ZMod 2)=2 := by simp [qK]
  have hcard : Fintype.card (Digits B) = 2^B := by
    simp [Digits,ZMod.card]
  have Hleft : (∑ x : Digits A, (a (monicOf x).val:ℝ)^2) ≤ ((A+1:ℕ):ℝ)^3*(2:ℝ)^A := by
    rw [Fintype.sum_equiv (monicEquiv A) (fun x => (a (monicOf x).val:ℝ)^2)
      (fun D => (a D.val:ℝ)^2) (fun _=>rfl)]
    have HU :
        @Finset.univ (MonicDegK (ZMod 2) A) (Char2Chowla.Part7.instFintypeMonicDeg A) =
        @Finset.univ (MonicDegK (ZMod 2) A) (fintypeMonicDegK (ZMod 2) A) := by
      ext
      simp
    rw [HU]
    simpa only [hq,Nat.cast_ofNat] using hLeft
  have Hright : (∑ y : Digits B, (mangoldt (monicOf y).val:ℝ)^2)/(2:ℝ)^B ≤ (B:ℝ)^2 := by
    rw [div_le_iff₀ (by positivity : 0<(2:ℝ)^B)]
    rw [Fintype.sum_equiv (monicEquiv B) (fun y => (mangoldt (monicOf y).val:ℝ)^2)
      (fun G => (mangoldt G.val:ℝ)^2) (fun _=>rfl)]
    have HU :
        @Finset.univ (MonicDegK (ZMod 2) B) (Char2Chowla.Part7.instFintypeMonicDeg B) =
        @Finset.univ (MonicDegK (ZMod 2) B) (fintypeMonicDegK (ZMod 2) B) := by
      ext
      simp
    rw [HU]
    simpa only [hq,Nat.cast_ofNat] using hRight
  let r := (distributionMatrix z A B).rank
  have hr : r≤A := by
    simpa [r] using (distributionMatrix z A B).rank_le_card_height
  have H := actual_typeII_layer (A:=A) (B:=B) z a mangoldt
  rw [hcard,Nat.cast_pow,Nat.cast_ofNat] at H
  refine H.trans ?_
  have prod := mul_le_mul Hleft
    (mul_le_mul_of_nonneg_left Hright (show (0:ℝ)≤2^(A-r) by positivity))
    (by positivity) (by positivity)
  refine prod.trans_eq ?_
  rw [show 2*A-r=A+(A-r) by omega,pow_add]
  ring
end Binary
end
end SuperPolyChar2.Part53VaughanLayers

#print axioms SuperPolyChar2.Part53VaughanLayers.mangoldt_phase_off_typeI
#print axioms SuperPolyChar2.Part53VaughanLayers.rank_at_least_off_ray
#print axioms SuperPolyChar2.Part53VaughanLayers.mangoldt_typeII_layer_bound
