import SuperPolyChar2.Part42w3LeadingSlice
import SuperPolyChar2.Part40eOutputLayerBound

/-! # Exponential Type II estimates through the leading-coefficient cancellation layer -/

namespace SuperPolyChar2.Part42w

open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2D Char2Chowla.Part27b2A
open SuperPolyChar2.Part32d SuperPolyChar2.Part34 SuperPolyChar2.Part37f SuperPolyChar2.Part39a
open SuperPolyChar2.Part39p SuperPolyChar2.Part39w SuperPolyChar2.Part39y
open SuperPolyChar2.Part40a SuperPolyChar2.Part41i SuperPolyChar2.Part41n6
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

private theorem abs_mean_le {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) {z : ℝ}
    (hf : ∀ x, |f x| ≤ z) : |wAvg f| ≤ z := by
  have hc : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [wAvg,abs_div,abs_of_pos hc,div_le_iff₀ hc]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => hf x))).trans_eq
    (by simp [nsmul_eq_mul,mul_comm])

set_option maxHeartbeats 1200000 in
private theorem class_bound {n : ℕ} (hn : 0<n) (G : K[X]) (b h g e H S R : Fin 2 → K[X])
    (hG : G.Monic) (hgdiv : ∀ i,g i∣G)
    (hb : ∀ i,b i=g i*e i) (hh : ∀ i,h i=g i*H i) (he : ∀ i,e i=S i*R i^2)
    (hg : ∀ i,(g i).Monic) (hSm : ∀ i,(S i).Monic) (hSf : ∀ i,Squarefree (S i))
    (hRm : ∀ i,(R i).Monic) (hcop : ∀ i,IsCoprime (e i) (H i))
    (hgc : ∀ i,(G*S i*R i).natDegree ≤ unitWidth 2 n)
    (hshape : RowShape (n+2*G.natDegree) b h)
    (hcross : b 1*h 0+b 0*h 1≠0) {E : ℝ}
    (Hn : ∀ c z : Fin 2 → K[X], (∀ i,(c i).Monic) → (∀ i,(c i).natDegree ≤ unitWidth 2 n) →
      RowShape n (fun i => (c i)^2) z → (∀ i j,i≠j → rowCore c z i j≠0) →
      |wAvg (dilCorrIntegrandK c z n)| ≤ E) :
    |wAvg (fun x : MonicDegK K (n+(G^2).natDegree) =>
       ((∏ i,muK (b i*x.1+h i):ℤ):ℝ))| ≤ E := by
  classical
  rw [monic_mean_by_classes (hG.pow 2) n (fun x => ((∏ i,muK (b i*x+h i):ℤ):ℝ))]
  apply abs_mean_le
  intro t
  let c : Fin 2 → K[X] := fun i => G*S i*R i
  let z : Fin 2 → K[X] := fun i => S i*(e i*t.1+H i)
  have htd : t.1.natDegree ≤ 2*G.natDegree := by
    by_cases ht : t.1=0
    · simp [ht]
    · exact (natDegree_lt_of_mem_degreeLTK t.2 ht).le.trans_eq (natDegree_pow G 2)
  have hz : RowShape n (fun i => (c i)^2) z := by
    rcases hshape with hlo|hhi
    · exact Or.inl (fun i => by
        rw [natDegree_pow]
        exact class_offset_degree (hb i) (hh i) (he i) (hg i) (hSm i) (hRm i) hG htd hn (hlo i))
    · right
      intro i
      have hem : (e i).Monic := he i ▸ (hSm i).mul ((hRm i).pow 2)
      have hHm := Monic.of_mul_monic_left (hg i) ((hh i).symm ▸ (hhi i).1)
      have hbdeg := congrArg natDegree (hb i)
      rw [natDegree_mul (hg i).ne_zero hem.ne_zero] at hbdeg
      have hhdeg := congrArg natDegree (hh i)
      rw [(hhi i).2,natDegree_mul (hg i).ne_zero hHm.ne_zero] at hhdeg
      have hedeg := congrArg natDegree (he i)
      rw [natDegree_mul (hSm i).ne_zero ((hRm i).pow 2).ne_zero,natDegree_pow] at hedeg
      have hdom : (e i*t.1+H i).Monic ∧ (e i*t.1+H i).natDegree=(H i).natDegree := by
        rw [add_comm]
        apply monic_add_shift_of_lt hHm rfl (Polynomial.natDegree_mul_le.trans_lt (by omega))
      refine ⟨(hSm i).mul hdom.1,?_⟩
      dsimp only [z,c]
      rw [natDegree_mul (hSm i).ne_zero hdom.1.ne_zero,hdom.2,natDegree_pow,
        natDegree_mul (hG.mul (hSm i)).ne_zero (hRm i).ne_zero,natDegree_mul hG.ne_zero (hSm i).ne_zero]
      omega
  have hw := Hn c z (fun i => (hG.mul (hSm i)).mul (hRm i)) hgc hz
    (class_core_nonzero t.1 hb hh he hSm hG hcross)
  let kernel (x : K[X]) (i : Fin 2) := muK ((c i)^2*x+z i)
  have hsum : (∑ x : MonicDegK K n, ((∏ i,kernel x.1 i:ℤ):ℝ)) =
      ∑ x : degreeLT K n,dilCorrIntegrandK c z n x :=
    (Fintype.sum_equiv (monicOfDegLT (K:=K) n) _ _ (fun _ => rfl)).symm
  have hk : |wAvg (fun x : MonicDegK K n => ((∏ i,kernel x.1 i:ℤ):ℝ))| ≤ E := by
    rw [wAvg,hsum,card_monicDegK]
    simpa only [wAvg,card_degreeLTK] using hw
  have hmul := Part39j.weighted_product_le_of_class_factors (X:=MonicDegK K n) (fun _ => 1)
    (fun i x : _ => muK (b i*(G^2*x.1+t.1)+h i)) (fun i x => kernel x.1 i)
    (fun i => (if IsCoprime (g i) (e i*t.1+H i) then muK (g i) else 0)*muK (S i)) E
    (fun i => by
      rw [abs_mul];split_ifs
      · exact (mul_le_mul (abs_muK_le_one _) (abs_muK_le_one _) (abs_nonneg _) (by decide)).trans_eq (one_mul _)
      · simp)
    (fun i x => mobius_on_gcd_multiple_class t.1 x.1 (hb i) (hh i) (he i) (hSf i) (hcop i) (hgdiv i))
    (by simpa only [one_mul,wAvg] using hk)
  simpa only [one_mul,wAvg] using hmul

def StrictPair (f : K[X] → ℤ) (p : ℕ) : Prop :=
  ∃ C c : ℝ,0<C ∧ 0<c ∧ ∀ᶠ A : ℕ in atTop, ∀ B ≤ A/p, ∀ b h : Fin 2 → K[X],
    (∀ i,(b i).Monic) → (∀ i,(b i).natDegree ≤ B) →
    (∀ i,(h i).natDegree < A+(b i).natDegree) → b 1*h 0+b 0*h 1≠0 →
    |wAvg (fun x : MonicDegK K A => ((∏ i,f (b i*x.1+h i):ℤ):ℝ))| ≤ C*Real.exp (-c*A)

def ShapePair (f : K[X] → ℤ) (p : ℕ) : Prop :=
  ∃ C c : ℝ,0<C ∧ 0<c ∧ ∀ᶠ A : ℕ in atTop, ∀ B ≤ A/p, ∀ b h : Fin 2 → K[X],
    (∀ i,(b i).Monic) → (∀ i,(b i).natDegree ≤ B) →
    RowShape A b h → b 1*h 0+b 0*h 1≠0 →
    |wAvg (fun x : MonicDegK K A => ((∏ i,f (b i*x.1+h i):ℤ):ℝ))| ≤ C*Real.exp (-c*A)

/-- The two gcds can both be frozen deterministically in this short range. -/
theorem shape_mobius : ShapePair (muK (K:=K)) 18004 := by
  classical
  let v := rate 2/2*Real.log (qK K)
  have hq : 1<(qK K:ℝ) := by exact_mod_cast two_le_qK (K:=K)
  have hv : 0<v := mul_pos (half_pos (rate_pos 2)) (Real.log_pos hq)
  have uniform :
      ∀ᶠ n : ℕ in atTop, ∀ c z : Fin 2 → K[X], (∀ i,(c i).Monic) →
        (∀ i,(c i).natDegree≤unitWidth 2 n) → RowShape n (fun i => (c i)^2) z →
        (∀ i j,i≠j → rowCore c z i j≠0) →
        |wAvg (dilCorrIntegrandK c z n)| ≤ (qK K:ℝ)*(qK K:ℝ)^(-(rate 2/2)*(n:ℝ)) := by
    filter_upwards [dilated_rows_exponential (K:=K) 2 (by decide),dilated_upper_exponential (K:=K) 2 (by decide)]
      with n h0 h1 c z hc hw hs hd
    rcases hs with hlo | hhi
    · apply (h0 c z hc hw (fun i => by simpa only [natDegree_pow] using hlo i) hd).trans
      exact le_mul_of_one_le_left (by positivity) hq.le
    · apply (h1 c z hc (fun i => (hw i).trans (by change n/9000 ≤ (n+1)/9000;omega))
        (fun i => ⟨(hhi i).1,by simpa only [natDegree_pow] using (hhi i).2⟩) hd).trans
      apply mul_le_mul_of_nonneg_left _ (zero_lt_one.trans hq).le
      apply Real.rpow_le_rpow_of_exponent_le hq.le
      push_cast
      linarith [rate_pos 2]
  obtain ⟨N,hN⟩ := eventually_atTop.mp uniform
  refine ⟨qK K,v/2,zero_lt_one.trans hq,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*N+2)] with A hA
  intro B hB b h hb hbd hhd hcross
  have hsquare (i : Fin 2) : ¬ ∃ z : K[X],z.Monic ∧ B<z.natDegree ∧ z^2∣b i := by
    rintro ⟨z,_,hd,hz⟩
    have h₁ := natDegree_le_of_dvd hz (hb i).ne_zero
    rw [natDegree_pow] at h₁;have := hbd i;omega
  choose g e H S R hg hem hbf hh hcop hSm hSf hRm he hRd using
    fun i => fixed_shift_class_factors (b:=b i) (h:=h i) (hb i) B (hsquare i)
  let G := g 0*g 1
  have hG : G.Monic := (hg 0).mul (hg 1)
  have hgf (i : Fin 2) : (g i).natDegree+(S i).natDegree+2*(R i).natDegree ≤ B := by
    have hh := hbd i
    rw [hbf i,natDegree_mul (hg i).ne_zero (hem i).ne_zero,he i,
      natDegree_mul (hSm i).ne_zero (pow_ne_zero _ (hRm i).ne_zero),natDegree_pow] at hh
    omega
  have hGd : G.natDegree=(g 0).natDegree+(g 1).natDegree := natDegree_mul (hg 0).ne_zero (hg 1).ne_zero
  have hg₂ : G.natDegree ≤ 2*B := by have := hgf 0;have := hgf 1;omega
  let n := A-2*G.natDegree
  have hn : A ≤ 2*n ∧ N ≤ n ∧ 0<n ∧ n+2*G.natDegree=A := by dsimp [n];omega
  have hw : 2*B ≤ unitWidth 2 n := by change 2*B ≤ n/9000;omega
  have hc (i : Fin 2) : (G*S i*R i).natDegree ≤ unitWidth 2 n := by
    rw [natDegree_mul (hG.mul (hSm i)).ne_zero (hRm i).ne_zero,natDegree_mul hG.ne_zero (hSm i).ne_zero,hGd]
    have h₀ := hgf 0;have h₁ := hgf 1
    fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one] at * <;> omega
  have hgd (i : Fin 2) : g i ∣ G := by fin_cases i <;> first | exact dvd_mul_right _ _ | exact dvd_mul_left _ _
  have hS := class_bound hn.2.2.1 G b h g e H S R hG hgd hbf hh he hg hSm hSf hRm hcop hc
    (by rw [hn.2.2.2];exact hhd) hcross (hN n hn.2.1)
  rw [natDegree_pow,hn.2.2.2] at hS
  apply hS.trans
  apply mul_le_mul_of_nonneg_left _ (zero_lt_one.trans hq).le
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hq)]
  apply Real.exp_le_exp.mpr
  have hn' : (A:ℝ) ≤ 2*n := by exact_mod_cast hn.1
  nlinarith only [mul_le_mul_of_nonneg_left hn' hv.le,show v=rate 2/2*Real.log (qK K) from rfl]

theorem strict_mobius : StrictPair (muK (K:=K)) 18004 := by
  obtain ⟨C,c,hC,hc,H⟩ := shape_mobius (K:=K)
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [H] with A hA B hB b z hb hbd hz hc
  exact hA B hB b z hb hbd (Or.inl hz) hc

private theorem centered_pair {A B s : ℕ} {h : K[X]} (h0 : h≠0) (hs : s<A) {u : K} (hu : u≠0)
    (i j : MonicDegK K B) (hij : i≠j) (a₀ : MonicDegK K A)
    (h₀ : inOutputLayer i.1 h A B s u a₀.1) (h₁ : inOutputLayer j.1 h A B s u a₀.1)
    (f : K[X]→ℤ) (hscale : ∀ (u:K),u≠0 → ∀ x, f (C u*x)=f x) {E : ℝ}
    (H : ∀ b z : Fin 2 → K[X],(∀ l,(b l).Monic) → (∀ l,(b l).natDegree ≤ B) →
      (∀ l,(z l).natDegree < A-s+(b l).natDegree) → b 1*z 0+b 0*z 1≠0 →
      |wAvg (fun x : MonicDegK K (A-s) => ((∏ l,f (b l*x.1+z l):ℤ):ℝ))| ≤ E) :
    |wAvg (fun G : MonicDegK K (A-s) => let x := a₀.1+C u*(G.1-X^(A-s))
      (f (i.1*x+h):ℝ)*(f (j.1*x+h):ℝ))| ≤ E := by
  let b : Fin 2 → K[X] := ![i.1,j.1]
  let z (l : Fin 2) := recenteredShift u a₀.1 (b l) h (A-s)
  have hb (l : Fin 2) : (b l).Monic ∧ (b l).natDegree=B := by
    fin_cases l
    · exact i.2
    · exact j.2
  have hl (l : Fin 2) : inOutputLayer (b l) h A B s u a₀.1 := by fin_cases l <;> assumption
  have hz (l : Fin 2) : (z l).natDegree < A-s+(b l).natDegree := by
    rw [(hb l).2]
    obtain ⟨hdeg,_⟩ := recentered_offset hu (hb l).1 (hb l).2 hs.le (hl l)
    change (z l).degree < (↑(A-s+B):WithBot ℕ) at hdeg
    by_cases heq : z l=0
    · rw [heq,natDegree_zero];omega
    · rw [degree_eq_natDegree heq] at hdeg
      exact WithBot.coe_lt_coe.mp hdeg
  have hx : b 1*z 0+b 0*z 1≠0 := by
    dsimp only [z]
    rw [recenteredShift_cross u a₀.1 (b 0) (b 1) h (A-s)]
    exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (inv_ne_zero hu))
      (fun he => hij (Subtype.ext (add_eq_zero_iff_eq_polyK.mp he).symm))) h0
  apply le_trans ?_ (H b z (fun l => (hb l).1) (fun l => (hb l).2.le) hz hx)
  apply le_of_eq
  congr 1
  apply congrArg wAvg
  funext G
  dsimp only
  rw [recenteredShift_identity hu a₀.1 i.1 h G.1 (A-s),recenteredShift_identity hu a₀.1 j.1 h G.1 (A-s),
    hscale u hu,hscale u hu]
  simp only [Fin.prod_univ_two,Int.cast_mul,b,z,Matrix.cons_val_zero,Matrix.cons_val_one]

def LayerEstimate (f : K[X]→ℤ) (p height : ℕ) : Prop :=
  ∃ C c : ℝ,0<C ∧ 0<c ∧ ∀ᶠ A : ℕ in atTop, ∀ B ≤ A/p, ∀ h : K[X],h≠0 → h.natDegree ≤ A+B+height →
    ∀ α β : K[X]→ℂ, (∀ x, ‖α x‖≤1) → (∀ y, ‖β y‖≤1) →
      ‖Part40e.layerShiftSum f h A B α β‖ ≤ C*(1/Real.sqrt ((qK K:ℝ)^B)+Real.exp (-c*A))

abbrev ThroughSameDegree (f : K[X]→ℤ) (p : ℕ) := LayerEstimate f p 0

set_option maxHeartbeats 1100000 in
/-- Strict lower-degree affine pairs suffice for the entire critical output degree.
Only one extra unit in the bandwidth denominator is used for the output-layer depth. -/
theorem through_same_degree_of_strict {f : K[X]→ℤ} {p : ℕ} (hp : 1≤p)
    (hf : ∀ x, |f x|≤1) (hscale : ∀ (u:K),u≠0 → ∀ x, f (C u*x)=f x) (H : StrictPair f p) :
    ThroughSameDegree f (p+1) := by
  classical
  obtain ⟨C₀,c,hC,hc,H⟩ := H
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  let q := (qK K:ℝ)
  have hq : 1<q := by dsimp [q];exact_mod_cast two_le_qK (K:=K)
  have hqp : 0<q := zero_lt_one.trans hq
  have hqs : 1<Real.sqrt q := by nlinarith [Real.sq_sqrt hqp.le,Real.sqrt_nonneg q]
  let D := q/(1-1/Real.sqrt q)
  have hD : 0<D := div_pos hqp (sub_pos.mpr ((div_lt_one (by positivity)).mpr hqs))
  let z := min (c/4) (Real.log q/(2*(p+1:ℝ)))
  have hz : 0<z := lt_min (by positivity) (div_pos (Real.log_pos hq) (by positivity))
  refine ⟨4*(D*(Real.sqrt C₀+1)+1),z,by positivity,hz,?_⟩
  filter_upwards [eventually_ge_atTop (2*N+2*(p+1)+2)] with A hA
  intro B hB h h0 hd α β hα hβ
  let S := A/(p+1)
  have hSp : S*(p+1)≤A := Nat.div_mul_le_self ..
  have hSA : 2*S≤A := (Nat.mul_le_mul_right S (by omega : 2≤p+1)).trans (by simpa [Nat.mul_comm] using hSp)
  have hSl : A ≤ 2*(p+1)*S := by
    have h1 := Nat.mod_add_div A (p+1)
    have h2 := Nat.mod_lt A (by omega : 0<p+1)
    have hs1 : 1≤S := (Nat.le_div_iff_mul_le (by omega : 0<p+1)).mpr (by omega)
    have h₃ := Nat.mul_le_mul_left (p+1) hs1
    change A ≤ 2*(p+1)*(A/(p+1))
    dsimp [S] at h₃; nlinarith only [h1,h2,h₃]
  let E := C₀*Real.exp (-c*(A:ℝ)/2)
  have hE : 0≤E := by dsimp [E];positivity
  have hgram := complex_output_bilinear_transfer (B:=B) (by omega : S≤A) h (fun x b => (f (b*x+h):ℝ))
    (fun x b => by exact_mod_cast hf (b*x+h)) (fun x => α x.1) (fun b => β b.1)
    (fun x => hα _) (fun b => hβ _) (fun _ => False) E hE
    (fun x i => (degree_add_le ..).trans (max_le (by
      rw [degree_mul,degree_eq_natDegree x.2.1.ne_zero,degree_eq_natDegree i.2.1.ne_zero,i.2.2,x.2.2]
      norm_cast;omega) (degree_le_natDegree.trans (by exact_mod_cast hd)))) (by
      intro s hs u hu i j hij _ _ a₀ h₀ h₁
      apply centered_pair h0 (by omega) hu i j hij a₀ h₀ h₁ f hscale
      intro b z hb hbd hz hcross
      have hh : B ≤ (A-s)/p := (Nat.le_div_iff_mul_le (by omega)).mpr (by
        have hf := Nat.mul_le_mul_right p (show B≤S from hB)
        rw [Nat.mul_add,Nat.mul_one] at hSp;omega)
      have h' := hN (A-s) (by omega) B hh b z hb hbd hz hcross
      apply h'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
      have hAs : (A:ℝ) ≤ 2*((A-s:ℕ):ℝ) := by exact_mod_cast (by omega : A≤2*(A-s))
      nlinarith only [mul_le_mul_of_nonneg_left hAs hc.le])
  simp only [Finset.filter_false,Finset.card_empty,Nat.cast_zero,mul_zero,zero_div,add_zero,
    Complex.ofReal_intCast] at hgram
  change ‖Part40e.layerShiftSum f h A B α β‖ ≤ 4*(q*Real.sqrt (E+1/q^B)/(1-1/Real.sqrt q)+1/q^S) at hgram
  let t := Real.exp (-z*A)
  let d := 1/Real.sqrt (q^B)
  have hroot : Real.sqrt (E+1/q^B) ≤ Real.sqrt C₀*t+d := by
    have hsplit : Real.sqrt (E+1/q^B) ≤ Real.sqrt E + Real.sqrt (1/q^B) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      nlinarith only [Real.sq_sqrt hE,Real.sq_sqrt (by positivity : 0≤1/q^B),
        mul_nonneg (Real.sqrt_nonneg E) (Real.sqrt_nonneg (1/q^B))]
    refine hsplit.trans (add_le_add ?_ ?_)
    · rw [show E=C₀*(Real.exp (-c*A/4))^2 by
        dsimp [E];rw [←Real.exp_nat_mul];congr 2;push_cast;ring,
        Real.sqrt_mul hC.le,Real.sqrt_sq (Real.exp_nonneg _)]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
      nlinarith only [mul_le_mul_of_nonneg_right (min_le_left (c/4) (Real.log q/(2*(p+1:ℝ)))) (Nat.cast_nonneg (α:=ℝ) A)]
    · rw [Real.sqrt_div (by norm_num),Real.sqrt_one]
  have hdeep : 1/q^S ≤ t := by
    rw [one_div,←Real.exp_log (by positivity : 0<q^S),←Real.exp_neg,Real.log_pow]
    apply Real.exp_le_exp.mpr
    have hbound := (le_div_iff₀ (by positivity : 0<2*(p+1:ℝ))).mp (min_le_right (c/4) (Real.log q/(2*(p+1:ℝ))))
    have hSl' : (A:ℝ) ≤ 2*(p+1:ℝ)*S := by exact_mod_cast hSl
    change z*(2*(p+1:ℝ)) ≤ Real.log q at hbound
    nlinarith only [mul_le_mul_of_nonneg_left hSl' hz.le,mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg (α:=ℝ) S)]
  apply hgram.trans
  change 4*(q*Real.sqrt (E+1/q^B)/(1-1/Real.sqrt q)+1/q^S) ≤ 4*(D*(Real.sqrt C₀+1)+1)*(d+t)
  rw [show q*Real.sqrt (E+1/q^B)/(1-1/Real.sqrt q) = D*Real.sqrt (E+1/q^B) by dsimp [D];ring]
  have h₁ := mul_le_mul_of_nonneg_left hroot hD.le
  have hd₀ : 0≤d := by dsimp [d];positivity
  have ht₀ : 0≤t := Real.exp_nonneg _
  nlinarith only [h₁,hdeep,hd₀,mul_nonneg (mul_nonneg hD.le (Real.sqrt_nonneg C₀)) hd₀,
    mul_nonneg hD.le ht₀]

theorem same_degree_mobius : ThroughSameDegree (muK (K:=K)) 18005 :=
  through_same_degree_of_strict (p:=18004) (by decide) abs_muK_le_one (fun _ hu x => muK_C_mul hu x)
    strict_mobius

end SuperPolyChar2.Part42w
