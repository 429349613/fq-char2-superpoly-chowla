import SuperPolyChar2.Part42wSameDegree
import SuperPolyChar2.Part40aAffineLiouvilleKernel

/-! # Liouville on pairs of affine rows with common upper or lower degree -/
namespace SuperPolyChar2.Part42w
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Char2Chowla.Part27b2D Char2Chowla.Part29b Char2Chowla.Part29c1
open Part32a Part32c Part32d Part34 Part36a Part36b1b Part37 Part37b Part37f Part39a Part39j Part40a
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

/-- A compatible pair of square-divisor congruences preserves the original
degree regime and the nonzero cross determinant after dividing both rows. -/
private theorem head_pair {A B J : ℕ} (p h d : Fin 2 → K[X])
    (hm : ∀ i, (p i).Monic) (hB : ∀ i, (p i).natDegree≤B) (hs : RowShape A p h)
    (hx : p 1*h 0+p 0*h 1≠0) (hd : ∀ i, (d i).Monic) (hJ : ∀ i, (d i).natDegree≤J)
    (hfit : 4*J<A) (sol : ∃ r : K[X],∀ i, (d i)^2∣p i*r+h i) :
    let s := A-2*(tupleLcmK d).natDegree
    ∃ c z : Fin 2 → K[X], (∀ i,(c i).Monic) ∧ (∀ i,(c i).natDegree≤B+4*J) ∧
      RowShape s c z ∧ c 1*z 0+c 0*z 1≠0 ∧ affineHeadClass p h d A=affineMuCorrK c z s := by
  classical
  intro s
  let D := tupleLcmK d
  let r := sol.choose %ₘ D^2
  let u i := D /ₘ d i
  let z i := (p i*r+h i) /ₘ (d i)^2
  let c i := p i*(u i)^2
  have hDm : D.Monic := lcmModK_monic d
  have hD : D.natDegree≤2*J := (natDegree_lcmModK_le_sum hd).trans
    ((Finset.sum_le_sum (fun i _ => hJ i)).trans_eq (by simp))
  have hA : s+2*D.natDegree=A := by dsimp [s,D] at *; omega
  have hsp : 0<s := by omega
  have hrd : r.natDegree ≤ 2*D.natDegree := by
    by_cases he : D^2=1
    · simp [r,he]
    · exact (Polynomial.natDegree_modByMonic_lt sol.choose (hDm.pow 2) he).le.trans_eq (hDm.natDegree_pow 2)
  have hur (i) : d i*u i=D := by
    have e := modByMonic_add_div D (d i)
    rwa [(modByMonic_eq_zero_iff_dvd (hd i)).mpr (dvd_lcmModK (hd i)),zero_add] at e
  have hum (i) : (u i).Monic := Monic.of_mul_monic_left (hd i) ((hur i).symm ▸ hDm)
  have hud (i) : (d i).natDegree+(u i).natDegree=D.natDegree :=
    (natDegree_mul (hd i).ne_zero (hum i).ne_zero).symm.trans (congrArg natDegree (hur i))
  have hdiv : D^2∣sol.choose-r :=
    ⟨sol.choose /ₘ D^2,by dsimp [r];linear_combination (modByMonic_add_div sol.choose (D^2)).symm⟩
  have hnum (i) : (d i)^2*z i=p i*r+h i := by
    have dv : (d i)^2∣p i*r+h i := by
      rw [show p i*r+h i=(p i*sol.choose+h i)-p i*(sol.choose-r) by ring]
      exact dvd_sub (sol.choose_spec i) (dvd_mul_of_dvd_right
        (dvd_trans (pow_dvd_pow_of_dvd (dvd_lcmModK (hd i)) 2) hdiv) _)
    have e := modByMonic_add_div (p i*r+h i) ((d i)^2)
    rwa [(modByMonic_eq_zero_iff_dvd ((hd i).pow 2)).mpr dv,zero_add] at e
  have hcd (i) : (c i).natDegree=(p i).natDegree+2*(u i).natDegree := by
    change (p i*(u i)^2).natDegree=_
    rw [natDegree_mul (hm i).ne_zero ((hum i).pow 2).ne_zero,natDegree_pow]
  refine ⟨c,z,fun i => (hm i).mul ((hum i).pow 2),fun i => by rw [hcd];have := hB i;have := hud i;omega,?_,?_,?_⟩
  · rcases hs with lo|hi
    · left; intro i
      by_cases hz : z i=0
      · rw [hz,natDegree_zero];omega
      have hzdeg := congrArg natDegree (hnum i)
      rw [natDegree_mul ((hd i).pow 2).ne_zero hz,natDegree_pow] at hzdeg
      have hlt := (natDegree_add_le (p i*r) (h i)).trans_lt
        (max_lt (Polynomial.natDegree_mul_le.trans_lt (by omega)) (lo i))
      rw [hcd];have := hud i;omega
    · right; intro i
      have hb : (p i*r+h i).Monic ∧ (p i*r+h i).natDegree=(h i).natDegree := by
        rw [add_comm]
        exact monic_add_shift_of_lt (hi i).1 rfl (Polynomial.natDegree_mul_le.trans_lt (by have := (hi i).2;omega))
      have hzM := Monic.of_mul_monic_left ((hd i).pow 2) ((hnum i).symm ▸ hb.1)
      have hzdeg := congrArg natDegree (hnum i)
      rw [natDegree_mul ((hd i).pow 2).ne_zero hzM.ne_zero,natDegree_pow,hb.2,(hi i).2] at hzdeg
      refine ⟨hzM,?_⟩
      rw [hcd];have := hud i;omega
  · intro hz
    apply (mul_ne_zero (pow_ne_zero 2 hDm.ne_zero) hx)
    calc
      D^2*(p 1*h 0+p 0*h 1) = D^2*(p 1*(p 0*r+h 0)+p 0*(p 1*r+h 1)) := by
        linear_combination -(D^2*p 0*p 1*r) * (two_eq_zero_polyK (K:=K))
      _ = (d 0)^2*(d 1)^2*(c 1*z 0+c 0*z 1) := by
        rw [mul_add,←hnum,←hnum]
        change _=(d 0)^2*(d 1)^2*(p 1*(u 1)^2*z 0+p 0*(u 0)^2*z 1)
        linear_combination (p 1*z 0*(d 0)^2)*(D+d 1*u 1)*(hur 1).symm +
          (p 0*z 1*(d 1)^2)*(D+d 0*u 0)*(hur 0).symm
      _ = 0 := by rw [hz,mul_zero]
  · unfold affineHeadClass
    rw [dite_eq_left sol]

/-- Removing a pair of square divisors of linearly bounded degree costs a
constant factor in total mass, in either height regime. -/
private theorem primitive_shape_liouville :
    ∃ C c : ℝ,0<C ∧ 0<c ∧ ∀ᶠ A : ℕ in atTop, ∀ B≤A/30000, ∀ p h : Fin 2 → K[X],
    (∀ i, (p i).Monic) → (∀ i,(p i).natDegree≤B) → (∀ i, IsCoprime (p i) (h i)) →
    RowShape A p h → p 1*h 0+p 0*h 1≠0 →
    |wAvg (fun x : MonicDegK K A => ((∏ i,lambdaK (p i*x.1+h i):ℤ):ℝ))|≤C*Real.exp (-c*A) := by
  classical
  obtain ⟨C₀,w,hC,hw,H⟩ := shape_mobius (K:=K)
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  obtain ⟨C₁,hC₁,transf⟩ := Part37i.lambda_mean_of_head_bound_at_cut (K:=K) 2 (by decide)
  let q := (qK K:ℝ)
  have hq : 1<q := by dsimp [q];exact_mod_cast two_le_qK (K:=K)
  let c := min (w/2) (Real.log q/2000000)
  have hc : 0<c := lt_min (half_pos hw) (div_pos (Real.log_pos hq) (by norm_num))
  refine ⟨C₀*C₁+16,c,by positivity,hc,?_⟩
  filter_upwards [eventually_ge_atTop (2*N+2000000)] with A hA B hB p h hm hb cop hs hcross
  let J := A/1000000
  let E := C₀*Real.exp (-c*A)
  have hhead (d : Fin 2 → K[X]) (hd : ∀ i,(d i).Monic) (hj : ∀ i,(d i).natDegree≤J) :
      |affineHeadClass p h d A|≤E := by
    by_cases hsol : ∃ r : K[X],∀ i,(d i)^2∣p i*r+h i
    · obtain ⟨b,z,hbM,hbd,hshape,hdet,he⟩ := head_pair p h d hm hb hs hcross hd hj (by dsimp [J];omega) hsol
      let s := A-2*(tupleLcmK d).natDegree
      have hD : (tupleLcmK d).natDegree≤2*J := (natDegree_lcmModK_le_sum hd).trans
        ((Finset.sum_le_sum (fun i _ => hj i)).trans_eq (by simp))
      have fit : B+4*J ≤ s/18004 := by dsimp [J,s] at *;omega
      have hsA : (A:ℝ)≤2*(s:ℝ) := by exact_mod_cast (by dsimp [J,s] at *;omega : A≤2*s)
      have hp := hN s (by dsimp [J,s] at *;omega) (B+4*J) fit b z hbM hbd hshape hdet
      rw [he]
      apply le_trans _ (hp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le))
      · exact le_of_eq (by simp only [affineMuCorrK,wAvg,card_monicDegK,Nat.cast_pow,Int.cast_sum,one_div_mul_eq_div,s])
      · nlinarith only [mul_le_mul_of_nonneg_left hsA hw.le,
          mul_le_mul_of_nonneg_right (min_le_left (w/2) (Real.log q/2000000)) (Nat.cast_nonneg (α:=ℝ) A)]
    · rw [affineHeadClass,dite_eq_right hsol,abs_zero]; dsimp [E];positivity
  have he := transf (A:=A) (B:=B) (J:=J) p h (show 0≤E by dsimp [E];positivity)
    (by omega) (by omega) hm hb cop (fun i => by rcases hs with l|u
                                                 · have := l i;have := hb i;omega
                                                 · have := (u i).2;have := hb i;omega)
    (by dsimp [J];omega) (by dsimp [J];omega) (by
      intro d hd
      have hx (i) := mem_monicDegLeFinsetK.mp (Fintype.mem_piFinset.mp hd i)
      exact hhead d (fun i => (hx i).1) (fun i => (hx i).2))
  have inv : ((qK K:ℝ)^J)⁻¹ ≤ Real.exp (-c*A) := by
    have H' : (q^J)⁻¹=Real.exp (-(J:ℝ)*Real.log q) := by
      rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans hq)]
    change (q^J)⁻¹ ≤ _
    rw [H'];apply Real.exp_le_exp.mpr
    have hJ : (A:ℝ)≤2000000*(J:ℝ) := by exact_mod_cast (by dsimp [J];omega : A≤2000000*J)
    dsimp only [c]
    nlinarith only [mul_le_mul_of_nonneg_left hJ (Real.log_pos hq).le,
      mul_le_mul_of_nonneg_right (min_le_right (w/2) (Real.log q/2000000)) (Nat.cast_nonneg (α:=ℝ) A)]
  rw [wAvg,card_monicDegK,Nat.cast_pow]
  apply he.trans
  dsimp only [E]
  push_cast
  nlinarith only [inv]

/-- Arbitrary gcds are removed using complete multiplicativity, with no exceptional slope. -/
theorem shape_liouville : ShapePair (lambdaK (K:=K)) 30000 := by
  obtain ⟨C,c,hC,hc,H⟩ := primitive_shape_liouville (K:=K)
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [H,eventually_ge_atTop 1] with A hA hpos B hB b z hb hbd hs hcross
  let g i := monicGcdK (b i) (z i)
  let e i := b i /ₘ g i
  let t i := z i /ₘ g i
  have fac (i) : (g i).Monic ∧ (e i).Monic ∧ b i=g i*e i ∧ z i=g i*t i ∧ IsCoprime (e i) (t i) :=
    Part36b2a.coprime_quotient_by_monicGcdK (hb i)
  have hm i := (fac i).1
  have hem i := (fac i).2.1
  have hbe i := (fac i).2.2.1
  have hzt i := (fac i).2.2.2.1
  have hbdeg (i) : (b i).natDegree=(g i).natDegree+(e i).natDegree := by
    rw [hbe,natDegree_mul (hm i).ne_zero (hem i).ne_zero]
  have shape : RowShape A e t := by
    rcases hs with lo|hi
    · left;intro i
      by_cases hz : t i=0
      · rw [hz,natDegree_zero];omega
      · have h := lo i
        rw [hzt i,natDegree_mul (hm i).ne_zero hz,hbdeg i] at h;omega
    · right; intro i
      have htM := Monic.of_mul_monic_left (hm i) ((hzt i) ▸ (hi i).1)
      have H := (hi i).2
      rw [hzt i,natDegree_mul (hm i).ne_zero htM.ne_zero,hbdeg i] at H
      exact ⟨htM,by omega⟩
  have det : e 1*t 0+e 0*t 1≠0 := by
    intro hz; apply hcross
    rw [hbe,hbe,hzt,hzt]
    calc _=g 1*g 0*(e 1*t 0+e 0*t 1) := by ring
         _=0 := by rw [hz,mul_zero]
  have hp := hA B hB e t hem (fun i => by have := hbdeg i;have := hbd i;omega)
    (fun i => (fac i).2.2.2.2) shape det
  have hf (i) (x : MonicDegK K A) : lambdaK (b i*x.1+z i)=lambdaK (g i)*lambdaK (e i*x.1+t i) := by
    rw [show b i*x.1+z i=g i*(e i*x.1+t i) by rw [hbe,hzt];ring,lambdaK_mul]
  simpa only [wAvg,one_mul] using weighted_product_le_of_class_factors (X:=MonicDegK K A) (fun _ => 1)
    (fun i x => lambdaK (b i*x.1+z i)) (fun i x => lambdaK (e i*x.1+t i))
    (fun i => lambdaK (g i)) _ (fun i => by unfold lambdaK;split_ifs <;> simp [abs_pow]) hf
    (by simpa only [wAvg,one_mul] using hp)

end SuperPolyChar2.Part42w
