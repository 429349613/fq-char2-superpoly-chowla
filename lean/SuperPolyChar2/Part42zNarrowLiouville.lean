import SuperPolyChar2.Part41n6DilatedSchedule
import SuperPolyChar2.Part40aAffineLiouvilleKernel
import SuperPolyChar2.Part42r2SharpBilinear

/-! # Exponential estimates for lower Liouville shifts and composite short slopes -/

namespace SuperPolyChar2.Part42z

open Filter Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2D Char2Chowla.Part29b Char2Chowla.Part29c1
open SuperPolyChar2.Part32a SuperPolyChar2.Part32c SuperPolyChar2.Part32d SuperPolyChar2.Part34
open SuperPolyChar2.Part36a SuperPolyChar2.Part36b1b SuperPolyChar2.Part37 SuperPolyChar2.Part37b
open SuperPolyChar2.Part37f SuperPolyChar2.Part39a SuperPolyChar2.Part39j SuperPolyChar2.Part40a
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

set_option maxHeartbeats 700000 in
/-- A compatible square-divisor head of two primitive rows is a true
unequal-square Möbius correlation, up to a constant factor of norm at most one. -/
theorem lower_head_square_rows {A B J : ℕ} (p h d : Fin 2 → K[X])
    (hm : ∀ i, (p i).Monic) (hpB : ∀ i, (p i).natDegree≤B)
    (hcop : ∀ i, IsCoprime (p i) (h i)) (hlo : ∀ i, (h i).natDegree<A+(p i).natDegree)
    (hcross : p 1*h 0+p 0*h 1≠0) (hd : ∀ i, (d i).Monic) (hj : ∀ i, (d i).natDegree≤J)
    (hfit : 4*J<A) (sol : ∃ r : K[X], ∀ i, (d i)^2 ∣ p i*r+h i) :
    let s := A-2*(tupleLcmK d).natDegree
    ∃ C z : Fin 2 → K[X], (∀ i, (C i).Monic) ∧ (∀ i, (C i).natDegree ≤ B+2*J) ∧
      (∀ i, (z i).natDegree<s+2*(C i).natDegree) ∧ (∀ i j, i≠j → rowCore C z i j≠0) ∧
      |affineHeadClass p h d A| ≤ |wAvg (dilCorrIntegrandK C z s)| := by
  classical
  intro s
  choose S R hSm hSf hRm hp using fun i => Part36b2a.exists_monic_sqfree_core_mul_sq (hm i)
  let D := tupleLcmK d
  have hDm : D.Monic := lcmModK_monic d
  have hD : D.natDegree≤2*J := (natDegree_lcmModK_le_sum hd).trans
    ((Finset.sum_le_sum (fun i _ => hj i)).trans_eq (by simp))
  have hs : s+2*D.natDegree=A := by change A-2*D.natDegree+2*D.natDegree=A;omega
  have hsp : 0<s := by omega
  let r := sol.choose %ₘ D^2
  let u (i : Fin 2) := D /ₘ d i
  let t (i : Fin 2) := (p i*r+h i) /ₘ (d i)^2
  have hdiv : D^2 ∣ sol.choose-r :=
    ⟨sol.choose /ₘ D^2,by dsimp [r];linear_combination (Polynomial.modByMonic_add_div sol.choose (D^2)).symm⟩
  have hdivi (i) : (d i)^2 ∣ p i*r+h i := by
    rw [show p i*r+h i=(p i*sol.choose+h i)-p i*(sol.choose-r) by ring]
    exact dvd_sub (sol.choose_spec i) (dvd_mul_of_dvd_right
      (dvd_trans (pow_dvd_pow_of_dvd (dvd_lcmModK (hd i)) 2) hdiv) _)
  have hu (i) : d i*u i=D := by
    have e := Polynomial.modByMonic_add_div D (d i)
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd (hd i)).mpr (dvd_lcmModK (hd i)),zero_add] at e
  have ht (i) : (d i)^2*t i=p i*r+h i := by
    have e := Polynomial.modByMonic_add_div (p i*r+h i) ((d i)^2)
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd ((hd i).pow 2)).mpr (hdivi i),zero_add] at e
  have huM (i) : (u i).Monic := Polynomial.Monic.of_mul_monic_left (hd i) ((hu i).symm ▸ hDm)
  have huD (i) : (d i).natDegree+(u i).natDegree=D.natDegree := by
    have he := congrArg Polynomial.natDegree (hu i)
    rwa [Polynomial.natDegree_mul (hd i).ne_zero (huM i).ne_zero] at he
  have hrD : r.natDegree ≤ 2*D.natDegree := by
    by_cases he : D^2=1
    · simp [r,he]
    · exact (Polynomial.natDegree_modByMonic_lt sol.choose (hDm.pow 2) he).le.trans_eq (hDm.natDegree_pow 2)
  let C i := S i*(R i*u i)
  let z i := S i*t i
  have hpd (i) : (p i).natDegree=(S i).natDegree+2*(R i).natDegree := by
    rw [hp,Polynomial.natDegree_mul (hSm i).ne_zero ((hRm i).pow 2).ne_zero,Polynomial.natDegree_pow]
  have hCd (i) : (C i).natDegree=(S i).natDegree+(R i).natDegree+(u i).natDegree := by
    dsimp [C];rw [Polynomial.natDegree_mul (hSm i).ne_zero ((hRm i).mul (huM i)).ne_zero,
      Polynomial.natDegree_mul (hRm i).ne_zero (huM i).ne_zero];omega
  have hSt (i) : IsCoprime (S i) (t i) := by
    obtain ⟨v,w,hw⟩ := hcop i
    have hh : IsCoprime (p i) (t i) := ⟨v-w*r,w*(d i)^2,by linear_combination hw+w*ht i⟩
    rw [hp] at hh;exact hh.of_mul_left_left
  have hdet : (C 1)^2*z 0+(C 0)^2*z 1≠0 :=
    cross_nz (fun i => (hSm i).ne_zero) hDm.ne_zero hp hcross hu ht
  refine ⟨C,z,(fun i => (hSm i).mul ((hRm i).mul (huM i))),?_,?_,?_,?_⟩
  · intro i; have := hpd i;have := huD i;have := hpB i;rw [hCd];omega
  · intro i
    by_cases h0 : t i=0
    · simp only [z,h0,mul_zero,Polynomial.natDegree_zero];omega
    have htdeg := congrArg Polynomial.natDegree (ht i)
    rw [Polynomial.natDegree_mul ((hd i).pow 2).ne_zero h0,(hd i).natDegree_pow] at htdeg
    have hz' := (Polynomial.natDegree_add_le (p i*r) (h i)).trans_lt
      (max_lt (Polynomial.natDegree_mul_le.trans_lt (by omega)) (hlo i))
    dsimp only [z]; rw [Polynomial.natDegree_mul (hSm i).ne_zero h0,hCd]
    have := hpd i;have := huD i;omega
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hdet
    · change C 0^2*z 1+C 1^2*z 0≠0
      rw [add_comm];exact hdet
    · exact (hij rfl).elim
  · unfold affineHeadClass; rw [dite_eq_left sol]
    exact class_mu_bound p S R u t hp hSf hSt

/-- The rows are primitive only for the CRT step; square factors in their
slopes are allowed. -/
theorem primitive_pair_lower_exponential :
    ∃ u C : ℝ, 0<u ∧ 0<C ∧ ∀ᶠ A : ℕ in atTop, ∀ B ≤ A/30000, ∀ p h : Fin 2 → K[X],
      (∀ i, (p i).Monic) → (∀ i, (p i).natDegree≤B) → (∀ i, IsCoprime (p i) (h i)) →
      (∀ i, (h i).natDegree<A+(p i).natDegree) → p 1*h 0+p 0*h 1≠0 →
      |wAvg (fun F : MonicDegK K A => ((∏ i, lambdaK (p i*F.1+h i):ℤ):ℝ))| ≤ C*Real.exp (-u*A) := by
  let q : ℝ := qK K
  have hq : 1<q := (by norm_num : (1:ℝ)<2).trans_le (qK_cast_ge_two (K:=K))
  let u := min (Part41n6.rate 2*Real.log q/4) (Real.log q/300000)
  have hu : 0<u := lt_min (by positivity [Part41n6.rate_pos 2,Real.log_pos hq])
    (by positivity [Real.log_pos hq])
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Part41n6.dilated_rows_exponential (K:=K) 2 (by decide))
  obtain ⟨C,hC,ht⟩ := Part37i.lambda_mean_of_head_bound_at_cut (K:=K) 2 (by decide)
  refine ⟨u,C+16,hu,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max (2*N+1) 300000)] with A hA B hB p h hm hpB hcop hlo hcross
  let J := A/150000
  have hfit : 4*J<A := by dsimp [J];omega
  have hhead (d : Fin 2 → K[X]) (hd : ∀ i, (d i).Monic) (hJ : ∀ i, (d i).natDegree≤J) :
      |affineHeadClass p h d A| ≤ Real.exp (-u*A) := by
    by_cases hs : ∃ r : K[X],∀ i,(d i)^2 ∣ p i*r+h i
    · let s := A-2*(tupleLcmK d).natDegree
      have hD : (tupleLcmK d).natDegree ≤ 2*J := (natDegree_lcmModK_le_sum hd).trans
        ((Finset.sum_le_sum (fun i _ => hJ i)).trans_eq (by simp))
      obtain ⟨C',z,hCm,hCd,hz,hdet,hval⟩ := lower_head_square_rows p h d hm hpB hcop hlo hcross hd hJ hfit hs
      have hsize : B+2*J ≤ Part41i.unitWidth 2 s := by
        change B+2*(A/150000) ≤ (A-2*(tupleLcmK d).natDegree)/9000
        dsimp [J] at hD;omega
      have hsN : N ≤ s := by dsimp [s];dsimp [J] at hD;omega
      have hsq := hN s hsN C' z hCm (fun i => (hCd i).trans hsize) hz hdet
      apply (hval.trans hsq).trans
      rw [Real.rpow_def_of_pos (zero_lt_one.trans hq)]
      apply Real.exp_le_exp.mpr
      have hsA : (A:ℝ) ≤ 2*(s:ℝ) := by exact_mod_cast (by dsimp [s];dsimp [J] at hD;omega : A≤2*s)
      have he := mul_le_mul_of_nonneg_left hsA (mul_nonneg (Part41n6.rate_pos 2).le (Real.log_pos hq).le)
      have hu' := mul_le_mul_of_nonneg_right
        (min_le_left (Part41n6.rate 2*Real.log q/4) (Real.log q/300000)) (Nat.cast_nonneg (α:=ℝ) A)
      dsimp only [u,q] at *; linarith
    · rw [affineHeadClass,dite_eq_right hs,abs_zero];exact (Real.exp_pos _).le
  have hh := ht (A:=A) (B:=B) (J:=J) p h (Real.exp_pos (-u*A)).le
    (by omega) (by omega) hm hpB hcop (fun i => by have := hpB i; have := hlo i;omega)
    (by omega) (by dsimp [J];omega) (by
      intro d hd
      have hmem (i) := mem_monicDegLeFinsetK.mp (Fintype.mem_piFinset.mp hd i)
      exact hhead d (fun i => (hmem i).1) (fun i => (hmem i).2))
  have htail : ((qK K:ℝ)^J)⁻¹ ≤ Real.exp (-u*A) := by
    have e : (q^J)⁻¹ = Real.exp (-(J:ℝ)*Real.log q) := by
      rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans hq)]
    change (q^J)⁻¹ ≤ _
    rw [e]
    apply Real.exp_le_exp.mpr
    have hJlo : (A:ℝ) ≤ 300000*(J:ℝ) := by exact_mod_cast (by dsimp [J];omega : A≤300000*J)
    have he := mul_le_mul_of_nonneg_left hJlo (Real.log_pos hq).le
    have hu' := mul_le_mul_of_nonneg_right
      (min_le_right (Part41n6.rate 2*Real.log q/4) (Real.log q/300000)) (Nat.cast_nonneg (α:=ℝ) A)
    dsimp only [u] at *; linarith
  rw [wAvg,card_monicDegK,Nat.cast_pow]
  apply hh.trans
  push_cast
  nlinarith only [htail]

/-- All lower-order intercepts, allowing arbitrary gcds with the short slope. -/
theorem affine_pair_lower_exponential :
    ∃ u C : ℝ, 0<u ∧ 0<C ∧ ∀ᶠ A : ℕ in atTop, ∀ B ≤ A/30000, ∀ b z : Fin 2 → K[X],
      (∀ i, (b i).Monic) → (∀ i, (b i).natDegree≤B) →
      (∀ i, (z i).natDegree<A+(b i).natDegree) → b 1*z 0+b 0*z 1≠0 →
      |wAvg (fun F : MonicDegK K A => ((∏ i, lambdaK (b i*F.1+z i):ℤ):ℝ))| ≤ C*Real.exp (-u*A) := by
  obtain ⟨u,C,hu,hC,H⟩ := primitive_pair_lower_exponential (K:=K)
  refine ⟨u,C,hu,hC,?_⟩
  filter_upwards [H,eventually_ge_atTop 1] with A HH hA B hB b z hm hb hlo hcross
  let g i := monicGcdK (b i) (z i)
  let e i := b i /ₘ g i
  let t i := z i /ₘ g i
  have hfactors (i) : (g i).Monic ∧ (e i).Monic ∧ b i=g i*e i ∧ z i=g i*t i ∧ IsCoprime (e i) (t i) :=
    Part36b2a.coprime_quotient_by_monicGcdK (hm i)
  have hg i := (hfactors i).1
  have hem i := (hfactors i).2.1
  have hbe i := (hfactors i).2.2.1
  have hzt i := (hfactors i).2.2.2.1
  have hcop i := (hfactors i).2.2.2.2
  have hed (i) : (b i).natDegree=(g i).natDegree+(e i).natDegree := by
    rw [hbe,Polynomial.natDegree_mul (hg i).ne_zero (hem i).ne_zero]
  have htd (i) : (t i).natDegree<A+(e i).natDegree := by
    by_cases he : t i=0
    · rw [he,Polynomial.natDegree_zero];omega
    · have hh := hlo i
      rw [hzt,Polynomial.natDegree_mul (hg i).ne_zero he,hed] at hh;omega
  have hdet : e 1*t 0+e 0*t 1≠0 := by
    intro hz;apply hcross;rw [hbe,hbe,hzt,hzt]
    calc _=g 1*g 0*(e 1*t 0+e 0*t 1) := by ring
         _=0 := by rw [hz,mul_zero]
  have hp := HH B hB e t hem (fun i => by have := hed i;have := hb i;omega) hcop htd hdet
  have hf (i) (F : MonicDegK K A) : lambdaK (b i*F.1+z i)=lambdaK (g i)*lambdaK (e i*F.1+t i) := by
    rw [show b i*F.1+z i=g i*(e i*F.1+t i) by rw [hbe,hzt];ring,lambdaK_mul]
  simpa only [wAvg,one_mul] using weighted_product_le_of_class_factors (X:=MonicDegK K A) (fun _ => 1)
    (fun i F => lambdaK (b i*F.1+z i)) (fun i F => lambdaK (e i*F.1+t i))
    (fun i => lambdaK (g i)) _ (fun i => by unfold lambdaK;split_ifs <;> simp [abs_pow]) hf
    (by simpa only [wAvg,one_mul] using hp)

/-- Composite short slopes and arbitrary complex weights, with the exact
diagonal contribution. The moving shift can vary over its entire lower range. -/
theorem liouville_typeII_lower_exponential :
    ∃ u C : ℝ, 0<u ∧ 0<C ∧ ∀ᶠ A : ℕ in atTop, ∀ B ≤ A/30000, ∀ h : K[X],
      h≠0 → h.natDegree<A+B → ∀ α β : K[X] → ℂ, (∀ a, ‖α a‖≤1) → (∀ b, ‖β b‖≤1) →
      ‖Part40d.weightedShift lambdaK h A B α β‖ ≤ 1/Real.sqrt ((qK K:ℝ)^B)+C*Real.exp (-u*A) := by
  obtain ⟨v,C,hv,hC,H⟩ := affine_pair_lower_exponential (K:=K)
  let domain (A B : ℕ) (h : K[X]) := B≤A/30000 ∧ h≠0 ∧ h.natDegree<A+B
  have hdom {A B : ℕ} {h : K[X]} (hS : domain A B h) : h≠0 ∧ h.natDegree≤2*A+2 :=
    ⟨hS.2.1,by have := hS.1;have := hS.2.2;omega⟩
  have habs (x : K[X]) : |lambdaK x|≤1 := by unfold lambdaK;split_ifs <;> simp [abs_pow]
  obtain ⟨u,hu,H'⟩ := Part42r.true_typeII_of_retained (K:=K) lambdaK habs 1 (by decide)
    domain hdom hv hC.le (by
      filter_upwards [H] with A hA B h hh b v hb _ _
      let p : Fin 2 → K[X] := ![b.1,v.1]
      have hm (i) : (p i).Monic := by fin_cases i;exact b.2.1;exact v.2.1
      have hd (i) : (p i).natDegree=B := by fin_cases i;exact b.2.2;exact v.2.2
      have hc : p 1*h+p 0*h≠0 := by
        rw [←add_mul]
        exact mul_ne_zero (fun hz => hb (Subtype.ext (add_eq_zero_iff_eq_polyK.mp hz).symm)) hh.2.1
      have hp := hA B hh.1 p (fun _ => h) hm (fun i => (hd i).le) (fun i => (hd i).symm ▸ hh.2.2) hc
      simpa [Fin.prod_univ_two,p] using hp)
  refine ⟨u,Real.sqrt (C+4),hu,by positivity,?_⟩
  filter_upwards [H'] with A hA B hB h h0 hd α β hα hβ
  exact hA B h ⟨hB,h0,hd⟩ α β hα hβ

end SuperPolyChar2.Part42z
