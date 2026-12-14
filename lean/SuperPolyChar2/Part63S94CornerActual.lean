import SuperPolyChar2.Part63S94Ch1CornerRows
import SuperPolyChar2.Part63S94CornerTriple
import SuperPolyChar2.Part63S94Ch3TagToCell
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The S94 reciprocal corner for actual fixed short gate divisors.
The physical Fourier transform is exact; its two HB branches use
one-dimensional Kloosterman/CRT and the reciprocal fourth moment. -/

namespace SuperPolyChar2.Part63
open Polynomial Finset UniqueFactorizationMonoid Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part36b1b Part46f Part46h1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 850000

omit [CharP K 2] in
theorem corner_tau_le_divMaximum {E : K[X]} (he : E≠0) {d : ℕ} (hd : E.natDegree ≤ d) :
    (monicDivisorsK E).card ≤ reciprocalDivisorMaximum K d := by
  let _ := reciprocal_divisors_finite he
  let code : ↥(monicDivisorsK E) → {D : K[X] // D∣E} :=
    fun D => ⟨D.val,((mem_monicDivisorsK he).mp D.property).2⟩
  have hcode : Function.Injective code := by
    intro x y hc
    exact Subtype.ext (congrArg (fun D : {D : K[X] // D∣E} => D.val) hc)
  have B : (monicDivisorsK E).card ≤ reciprocalDivisorCount E := by
    simpa only [reciprocalDivisorCount,Nat.card_eq_fintype_card,Fintype.card_coe]
      using Nat.card_le_card_of_injective code hcode
  exact B.trans (reciprocal_count_le_maximum he hd)

omit [CharP K 2] in
private theorem corner_in_moduli {E h : K[X]} {j : ℕ} (he : E∈cornerModuli h j) :
    (E.Monic ∧ E.natDegree=j) ∧ Squarefree E ∧ IsCoprime E h := by
  unfold cornerModuli at he
  exact ⟨mem_monic_layer.mp (mem_filter.mp he).1,(mem_filter.mp he).2⟩

/-- Signed mass of every genuine nonzero Fourier row, on the entire
squarefree E layer, with the two original HB cutoffs still in place. -/
theorem corner_signed_rows_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∀ᶠ n : ℕ in atTop, ∀ {i j : ℕ} {η h C : K[X]},
      h≠0 → h.natDegree ≤ n → C.Monic → C∣h → η≠0 →
      400*η.natDegree ≤ n+800 → η.natDegree ≤ n →
      499*n ≤ 1000*i → 1000*i ≤ 501*n → 499*n ≤ 1000*j → 1000*j ≤ 501*n →
      (∑ E∈cornerModuli h j,
        |if em : E.Monic then cornerMobiusRow h em (AdjoinRoot.mk E (η*(h/ₘ C))) i else 0|) ≤
          ((i:ℝ)+1)^2*(qK K:ℝ)^(i+j-305*(n/10000)) := by
  filter_upwards [S94Corner.balanced_triple K,S94Corner.divisor_budget K,
    eventually_ge_atTop 20000] with n BT DB hn
  intro i j η h C hh dh cm ch hη dη dη' hi hi' hj hj'
  let q : ℝ := qK K
  let S := cornerModuli h j
  let m := n/10000
  let G := η*(h/ₘ C)
  let T (a b s : ℕ) (E : K[X]) := cornerHBTriple E G h i a b s
  let W := q^(i+j-305*m)
  have q1 : 1≤q := by linarith [qK_cast_ge_two (K:=K)]
  have B : ∀ E : K[X], E≠0 → E.natDegree ≤ n → ((monicDivisorsK E).card:ℝ)≤q^(3*m) := by
    intro E ee de
    have D := DB n (by omega)
    have H : ((monicDivisorsK E).card:ℝ) ≤ (reciprocalDivisorMaximum K n:ℝ) := by
      exact_mod_cast corner_tau_le_divMaximum ee de
    have R : 0≤(reciprocalDivisorMaximum K n:ℝ) := by positivity
    exact H.trans (by change 1+2*(reciprocalDivisorMaximum K n:ℝ)≤q^(3*m) at D; linarith)
  have cS : (S.card:ℝ)≤q^j := by
    have v := (card_le_card (filter_subset (s:=monics K j) (p:=fun E => Squarefree E ∧ IsCoprime E h)))
    rw [S94Corner.monics_card] at v
    dsimp only [S,cornerModuli,q]
    exact_mod_cast v
  have hS : ∀ E∈S,E.Monic ∧ E.natDegree=j := fun E he => (corner_in_moduli he).1
  have hc0 : h/ₘ C≠0 := by
    intro he
    have D := modByMonic_add_div h C
    rw [(modByMonic_eq_zero_iff_dvd cm).mpr ch,he,mul_zero,add_zero] at D
    exact hh D.symm
  have hG : G≠0 := mul_ne_zero hη hc0
  have dG : G.natDegree ≤ 2*n := by
    have D := natDegree_divByMonic h cm
    dsimp only [G]
    rw [natDegree_mul hη hc0]
    omega
  have hT (a b s : ℕ) (e : a+b+s=i) :
      (∑ E∈S,|T a b s E|)≤W := by
    by_cases Bnd : 4*s ≤ 3*i
    · have h := BT (i:=i) (j:=j) (a:=a) (b:=b) (s:=s) (η:=G) S h hS hG dG hi hi' hj hj' e Bnd
      exact h
    · have point (E : K[X]) (hE : E∈S) : |T a b s E| ≤ q^(3*m)*q^(3*m)*q^(i-n/10) := by
        obtain ⟨⟨em,ed⟩,es,eh⟩ := corner_in_moduli hE
        have dg : (gcd E G).natDegree ≤ η.natDegree := corner_twist_gcd_deg cm ch eh hη
        apply (corner_case1_triple_pointwise (a:=a) (b:=b) (s:=s) em es eh hh ed e
          hi hj hj' (by omega) (by omega) dg dη).trans
        have Me := B E em.ne_zero (by rw [ed];omega)
        unfold q
        have Mh := B h hh dh
        gcongr
      refine (sum_le_sum point).trans ?_
      rw [sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right cS (by positivity)).trans
      dsimp only [W]
      rw [←pow_add,←pow_add,←pow_add]
      apply pow_le_pow_right₀ q1
      dsimp only [m]
      omega
  have hi0 : 0 < i := by omega
  have Erow (E : K[X]) (he : E∈S) :
      |if em : E.Monic then cornerMobiusRow h em (AdjoinRoot.mk E G) i else 0| =
        |∑ u∈range (i+1),∑ a∈range (u+1),T a (u-a) (i-u) E| := by
    have em := (hS E he).1
    rw [dite_eq_left em,cornerMobiusRow_HB h em _ hi0,abs_neg]
    dsimp only
    congr 1
    apply sum_congr rfl
    intro u _
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    unfold T cornerHBTriple
    simp only [dite_eq_left em]
  change (∑ E∈S,_ ) ≤ _
  calc
    _ = ∑ E∈S,|∑ u∈range (i+1),∑ a∈range (u+1),T a (u-a) (i-u) E| :=
      sum_congr rfl Erow
    _ ≤ ∑ E∈S,∑ u∈range (i+1),∑ a∈range (u+1),|T a (u-a) (i-u) E| := by
      apply sum_le_sum
      intro E _
      exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..)
    _ = ∑ u∈range (i+1),∑ a∈range (u+1),∑ E∈S,|T a (u-a) (i-u) E| := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ u∈range (i+1),∑ _a∈range (i+1), W := by
      apply sum_le_sum
      intro u hu
      have hu' := mem_range.mp hu
      refine (sum_le_sum (g:=fun _a => W) (fun a ha => hT a (u-a) (i-u) (by
        have ha' := mem_range.mp ha
        omega))).trans ?_
      apply sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
      intro _ _ _
      dsimp only [W]
      positivity
    _ = ((i:ℝ)+1)^2*q^(i+j-305*m) := by
      simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,W]
      ring

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.corner_tau_le_divMaximum
#print axioms SuperPolyChar2.Part63.corner_signed_rows_uniform

namespace SuperPolyChar2.Part63
open Polynomial Finset Filter Asymptotics
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part36b1b Part46f Part46h1 S94Ch3
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 950000

theorem corner_tag_of_count {h C : K[X]} {n i j : ℕ}
    (room : i+C.natDegree ≤ n) (cross : n < i+C.natDegree+j) :
    tagDeviation n h i j C = cornerCountDiff h C n i j/(qK K:ℝ)^n := by
  let b := j-(n-i-C.natDegree)
  let q : ℝ := qK K
  have nz : q≠0 := (qK_cast_pos (K:=K)).ne'
  have ex : n+b=i+j+C.natDegree := by dsimp only [b];omega
  have Q : q^(i+j)*q^C.natDegree=q^n*q^b := by rw [←pow_add,←pow_add,ex]
  have R (F : K[X] → K[X] → ℝ) :
      (∑ D∈monics K i,∑ E∈monics K j,F D E) =
        ∑ E∈monics K j,∑ D∈monics K i,F D E := sum_comm
  unfold tagDeviation physicalTagMass pairMean
  rw [R,R,div_div]
  change ((∑ E∈monics K j,∑ D∈monics K i,
      legalWeight h D E * (compactCRTLayer n (D*C) E h).card)/q^n) -
    ((∑ E∈monics K j,∑ D∈monics K i,legalWeight h D E)/(q^(i+j)*q^C.natDegree)) = _
  rw [Q]
  unfold cornerCountDiff
  simp only [sum_div,←sum_sub_distrib]
  apply sum_congr rfl
  intro E _
  apply sum_congr rfl
  intro D _
  unfold legalWeight Legal
  by_cases H : IsCoprime D h ∧ IsCoprime E h ∧ IsCoprime D E
  · simp only [ite_eq_left H]
    change _ = _ * (((compactCRTLayer n (D*C) E h).card:ℝ)-(q^b)⁻¹)/q^n
    field_simp
  · simp only [ite_eq_right H,zero_mul,zero_div,sub_zero]

/-- One fixed positive decay easily absorbs the two HB degree sums. -/
private theorem corner_hb_degrees_absorb {q : ℝ} (hq : 1<q) :
    ∀ᶠ n : ℕ in atTop, 4*(n:ℝ)^2*q^(-(1/100:ℝ)*n) ≤ q^(-(1/200:ℝ)*n) := by
  have q0 : 0<q := by linarith
  have hb : 0<(1/200:ℝ)*Real.log q := mul_pos (by norm_num) (Real.log_pos hq)
  have H := (isLittleO_pow_exp_pos_mul_atTop 2 hb).bound (show (0:ℝ)<1/4 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually H] with n hn
  change ‖(n:ℝ)^2‖ ≤ (1/4:ℝ)*‖Real.exp ((1/200:ℝ)*Real.log q*n)‖ at hn
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (Real.exp_pos _).le] at hn
  rw [Real.rpow_def_of_pos q0,Real.rpow_def_of_pos q0]
  refine (mul_le_mul_of_nonneg_right
    (show 4*(n:ℝ)^2 ≤ Real.exp ((1/200:ℝ)*Real.log q*n) by linarith) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- Unconditional per-tag C_h estimate, with actual monic degree boxes,
legal physical gate, and the true signed Möbius weights. Both HB branches
have now been used. The bound is stronger than the shared cell consumer
requires; its much smaller saving is the cost of truncating the gate. -/
theorem s94_corner_fixed_tag_exp (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
    ∀ i j, 499*n ≤ 1000*i → 1000*i ≤ 501*n → 499*n ≤ 1000*j → 1000*j ≤ 501*n →
      ∀ C∈compactLowShortTags h (n/2500), n < i+j+C.natDegree →
        |tagDeviation n h i j C| ≤ (qK K:ℝ)^(-(1/200:ℝ)*n) := by
  let q : ℝ := qK K
  have q1 : 1<q := by linarith [qK_cast_ge_two (K:=K)]
  have q0 : 0<q := by linarith
  filter_upwards [corner_signed_rows_uniform K,corner_hb_degrees_absorb q1,
    eventually_ge_atTop 20000] with n H A hn
  intro h ah i j hi hi' hj hj' C hc hh
  have hdeg := (natDegree_lt_iff_degree_lt ah.1).mpr ah.2.1
  obtain ⟨hcc,cdeg⟩ := mem_filter.mp hc
  obtain ⟨cm,cd⟩ := (mem_monicDivisorsK ah.1).mp (mem_filter.mp hcc).1
  have room : i+C.natDegree ≤ n := by omega
  have cr : n < i+C.natDegree+j := by omega
  let Q := ((i:ℝ)+1)^2 * q^(i+j-305*(n/10000))
  have B (η : K[X]) (ne : η≠0) (ed : η.natDegree < j-(n-i-C.natDegree)) :
      (∑ E∈cornerModuli h j,
        |if em : E.Monic then cornerMobiusRow h em (AdjoinRoot.mk E (η*(h/ₘ C))) i else 0|) ≤ Q := by
    exact H ah.1 hdeg.le cm cd ne (by omega) (by omega) hi hi' hj hj'
  rw [corner_tag_of_count room cr,abs_div,abs_of_pos (pow_pos q0 _)]
  apply (div_le_div_of_nonneg_right (corner_countDiff_abs_le cm cd room cr (by positivity) B)
    (pow_nonneg q0.le n)).trans
  have Hpow : q^(i+j-305*(n/10000))/q^n ≤ q^(-(1/100:ℝ)*n) := by
    rw [←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_sub q0]
    apply Real.rpow_le_rpow_of_exponent_le q1.le
    have ha : 100*(i+j-305*(n/10000))+n ≤ 100*n := by omega
    have HA : (100:ℝ)*((i+j-305*(n/10000):ℕ):ℝ)+n ≤ 100*n := by exact_mod_cast ha
    linarith
  have hpi : ((i:ℝ)+1)^2 ≤ 4*(n:ℝ)^2 := by
    have In : (i:ℝ) ≤ n := by exact_mod_cast (show i ≤ n by omega)
    have N : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    calc
      _ ≤ (2*(n:ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = _ := by ring
  dsimp only [Q]
  rw [mul_div_assoc]
  exact (mul_le_mul hpi Hpow (by positivity) (by positivity)).trans A

theorem s94_corner_tag_input (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∃ C κ : ℝ, 0 ≤ C ∧ 71/200000 ≤ κ ∧
      ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
        ∀ i j, 499*n ≤ 1000*i → 1000*i ≤ 501*n → 499*n ≤ 1000*j → 1000*j ≤ 501*n →
        ∀ R∈compactLowShortTags h (n/2500), n < i+j+R.natDegree →
          |tagDeviation n h i j R| ≤ C*(qK K:ℝ)^(-κ*n) := by
  refine ⟨1,1/200,by norm_num,by norm_num,?_⟩
  simpa only [one_mul] using s94_corner_fixed_tag_exp K

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.corner_tag_of_count
#print axioms SuperPolyChar2.Part63.s94_corner_fixed_tag_exp
#print axioms SuperPolyChar2.Part63.s94_corner_tag_input