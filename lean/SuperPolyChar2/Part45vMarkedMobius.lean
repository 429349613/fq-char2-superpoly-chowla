import SuperPolyChar2.Part45qFibrePacking
import SuperPolyChar2.Part45tThirdExceptional
import SuperPolyChar2.Part45kWitnessEnergy
import SuperPolyChar2.Part42k2aMarkedFubini

/-! # Signed single-axis moment of two primitive Möbius rows

The actual prime-divisibility counts determine the marks. A product of
positive counts supplies a witness on each row; a common mark is charged
to the same exceptional set as axis divisibility and squarefull conductors.
-/

namespace SuperPolyChar2.Part45v

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A Char2Chowla.Part27b2A Char2Chowla.Part29b
open Part32a Part32c Part33a Part39a Part39j Part42m Part45q Part45k
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

/-- The product of the two prime-witness counts on the original monic layer. -/
noncomputable def pairCount (T : ℕ) (π s h : K[X]) (Q : Fin 2 → K[X]) (a : K[X]) : ℝ :=
  affineCount T (s*Q 0) (axisD π (Q 0*h)) (axisD π a) *
  affineCount T (s*Q 1) (axisD π (Q 1*h)) (axisD π a)

omit [CharP K 2] in
private theorem count_eq_card (t : ℕ) (b v u : K[X]) :
    affineCount t b v u = ((monicIrredFinsetK K t).filter (fun p => p ∣ b*u+v)).card := by
  rw [affineCount,Finset.sum_coe_sort (monicIrredFinsetK K t)
    (fun p => if p ∣ b*u+v then (1:ℝ) else 0),Finset.sum_boole]

private theorem uniform_good_rate {a s π h : K[X]} (Q P : Fin 2 → K[X]) {A B g d : ℕ}
    (ha : a.Monic) (da : a.natDegree=A) (hp : π.Monic) (hi : Irreducible π)
    (hs : s.Monic) (hq : ∀ i, (Q i).Monic) (hSq : ∀ i, Squarefree (Q i))
    (hc : ∀ i, IsCoprime (Q i) h) (hdeg : ∀ i, (s^2*Q i).natDegree=B)
    (height : ∀i, RowHeight a π s (Q i) h d)
    (hg : A+B=3*B+g) (hwide : A+B≤5*B) (hgap : 400≤g)
    (hr : π.natDegree=g/20 ∨ π.natDegree=g/20+1) (hroot : s.natDegree≤g/400)
    (hP : ∀ i, P i ∈ monicIrredFinsetK K (B+3*g/20))
    (hmark : ∀ i, P i ∣ conductor a π s (Q i) h)
    (hiso : ¬P 0 ∣ conductor a π s (Q 1) h)
    (hfull : ∀ i, (sqfullPartK (conductor a π s (Q i) h)).natDegree≤g/100)
    (hunit : ∀ i, ¬π∣conductor a π s (Q i) h) :
    |wAvg (fun x : degreeLT K (A-d) => ∏ i : Fin 2,
      (muK ((s^2*Q i)*(a+π*x.1^2)+h):ℝ))| ≤
      (33/Real.sqrt ((qK K:ℝ)^(g/400)) + 511*((qK K:ℝ)^(g/400))⁻¹)^((512:ℝ)⁻¹) := by
  let D i := conductor a π s (Q i) h
  let R := commonFreeze s D
  have par : 2*d ≤ A+π.natDegree ∧ A+π.natDegree≤2*d+1 := by
    rcases height 0 with ⟨_,h⟩|⟨_,_,h⟩ <;> omega
  have hR : R.natDegree ≤ 2+2*(g/400)+4*(g/100) :=
    (common_freeze_degree hs D hfull).2.trans (by omega)
  have marg := packing_margins hg hwide hgap hr par hR
  have hh := good_shifted_pair Q P ha hp hs hq height hdeg (da ▸ hg) (da ▸ hwide)
    hgap hr hroot (fun i => (mem_monicIrredFinsetK_iff.mp (hP i)).1)
    (fun i => (mem_monicIrredFinsetK_iff.mp (hP i)).2.1)
    (fun i => (mem_monicIrredFinsetK_iff.mp (hP i)).2.2) hmark hiso hfull hi hSq hc hunit
  rw [da] at hh
  apply hh.trans
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  apply add_le_add _ (le_refl _)
  apply div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by
    exact pow_pos (qK_cast_pos (K:=K)) _))
  apply Real.sqrt_le_sqrt
  apply pow_le_pow_right₀ (by have := qK_cast_ge_two (K:=K); linarith)
  change g/400 ≤ A-d-R.natDegree-(B+3*g/20)
  have := marg.2.2.2.2.2.1
  omega

/-- Geometric counts and exceptional mass shared by the two arithmetic weights. -/
structure MarkedPairGeometry (A g d t : ℕ) (π s h : K[X]) (Q : Fin 2 → K[X])
    (Y : K[X] → ℝ) (Bad : K[X] → Prop) (loss : ℝ) : Prop where
  height : ∀ a : MonicDegK K A, ∀ i, RowHeight a.1 π s (Q i) h d
  box : π.natDegree+2*(A-d) ≤ A+1
  nonneg : ∀ a, 0 ≤ Y a
  invariant : ∀ a u, Y (a+π*u^2)=Y a
  cap : ∀ a : MonicDegK K A, Y a.1 ≤ 4
  mean_cap : wAvg (fun a : MonicDegK K A => Y a.1) ≤ 4
  bad_mass : wAvg (fun a : MonicDegK K A => if Bad a.1 then Y a.1 else 0) ≤ loss
  marks : ∀ a : MonicDegK K A, ¬Bad a.1 → 0 < Y a.1 →
    (∀ i, (sqfullPartK (conductor a.1 π s (Q i) h)).natDegree ≤ g/100) ∧
    (∀ i, ¬π ∣ conductor a.1 π s (Q i) h) ∧
    ∃ P : Fin 2 → K[X], (∀ i, P i ∈ monicIrredFinsetK K t) ∧
      (∀ i, P i ∣ conductor a.1 π s (Q i) h) ∧ ¬P 0 ∣ conductor a.1 π s (Q 1) h

/-- A positive witness count on a regular input supplies a distinct prime
marker on each row. The exceptional contribution is bounded on the whole
monic layer for both height conventions. -/
theorem primitive_pair_geometry {A B g d : ℕ} {π s h : K[X]} (Q : Fin 2 → K[X])
    (hp : π.Monic) (hi : Irreducible π) (hs : s.Monic) (hq : ∀ i, (Q i).Monic)
    (hSq : ∀ i, Squarefree (Q i)) (hc : ∀ i, IsCoprime (Q i) h)
    (haxis : ∀ i, ¬ π ∣ Q i) (hne : Q 0 ≠ Q 1)
    (hdeg : ∀ i, (s^2*Q i).natDegree=B)
    (hcase : (A+π.natDegree=2*d+1 ∧ h.natDegree<A+B) ∨
      (A+π.natDegree=2*d ∧ h.Monic ∧ h.natDegree=A+B+1))
    (hg : A+B=3*B+g) (hwide : A+B≤5*B) (hgap : 400≤g)
    (hr : π.natDegree=g/20 ∨ π.natDegree=g/20+1) (hroot : s.natDegree≤g/400) :
    let T := B+3*g/20
    let J := g/400
    let b := fun i => Q i*s^2
    let Δ := b 1*axisD π (b 0*h)+b 0*axisD π (b 1*h)
    ∃ Bad : K[X] → Prop, MarkedPairGeometry A g d T π s h Q (pairCount T π s h Q) Bad
      (4*((Δ.natDegree/T:ℕ)*((qK K:ℝ)^T)⁻¹ +
        2*(squarefullError K d B (2*J)+((qK K:ℝ)^π.natDegree)⁻¹))) := by
  classical
  intro t J b Δ
  let Y := pairCount t π s h Q
  let Bad := badRows π h b (fun i => Q i*s) (fun i => Q i*h) t (4*J)
  have par : 2*d ≤ A+π.natDegree ∧ A+π.natDegree≤2*d+1 := by rcases hcase with ho|he <;> omega
  have ht : 0<t := by dsimp [t];omega
  have dims : d+(A-d)=A ∧ 0<A ∧ 0<d ∧ π.natDegree≤d ∧ t≤d ∧ B≤d ∧
      s.natDegree<π.natDegree ∧ π.natDegree+2*(A-d)≤A+1 ∧ d+B<3*t := by
    dsimp only [t];rcases hr with h|h <;> omega
  have dshort (i : Fin 2) : 2*s.natDegree+(Q i).natDegree=B := by
    have := hdeg i; rwa [natDegree_mul (hs.pow 2).ne_zero (hq i).ne_zero,natDegree_pow] at this
  have height (a : MonicDegK K A) (i : Fin 2) : RowHeight a.1 π s (Q i) h d := by
    have H : (a.1*(s^2*Q i)).natDegree=A+B := by
      rw [natDegree_mul a.2.1.ne_zero ((hs.pow 2).mul (hq i)).ne_zero,a.2.2,hdeg]
    rcases hcase with ⟨ho,hlo⟩|⟨he,hm,hhi⟩
    · left; refine ⟨?_,by rw [a.2.2];exact ho⟩
      apply degree_lt_degree
      rwa [H]
    · exact Or.inr ⟨hm,by rw [a.2.2,hdeg];exact hhi,by rw [a.2.2];exact he⟩
  have hcp (i : Fin 2) : (A+π.natDegree=2*d+1 ∧ ((Q i)*h).natDegree<A+2*((Q i)*s).natDegree) ∨
      (A+π.natDegree=2*d ∧ ((Q i)*h).Monic ∧ ((Q i)*h).natDegree=A+2*((Q i)*s).natDegree+1) := by
    rw [natDegree_mul (hq i).ne_zero hs.ne_zero]
    have := dshort i
    rcases hcase with ⟨ho,hlo⟩|⟨he,hm,hhi⟩
    · left; exact ⟨ho,by have := natDegree_mul_le (p:=Q i) (q:=h); omega⟩
    · right; exact ⟨he,(hq i).mul hm,by rw [natDegree_mul (hq i).ne_zero hm.ne_zero];omega⟩
  have hD (a : K[X]) (i : Fin 2) : rows π (fun i=>Q i*s) (fun i=>Q i*h) a i =
      conductor a π s (Q i) h := by
    rw [rows,Part34.axisD_dil,Part45q.conductor,mul_comm (Q i) s]
  have hraw (a : K[X]) (i : Fin 2) :
      b i*axisD π a+axisD π (b i*h)=s*conductor a π s (Q i) h := by
    have hdil : axisD π (b i*h)=s*axisD π (Q i*h) := by
      rw [show b i*h=s^2*(Q i*h)+0 by dsimp [b];ring,Part34.axisD_dil]
      simp [axisD_eq]
    rw [hdil,Part45q.conductor];dsimp [b];ring
  have hcount (a : K[X]) (i : Fin 2) :
      affineCount t (s*Q i) (axisD π (Q i*h)) (axisD π a) =
        ((monicIrredFinsetK K t).filter (fun p => p ∣ conductor a π s (Q i) h)).card :=
    count_eq_card ..
  have hY (a : K[X]) : 0≤Y a := by dsimp only [Y,pairCount];rw [hcount,hcount];positivity
  have hYfix (a u : K[X]) : Y (a+π*u^2)=Y a := by dsimp only [Y,pairCount]; rw [axisD_add_pi_mul_sq]
  have hYcap (a : MonicDegK K A) : Y a.1≤4 := by
    have hi' (i : Fin 2) : ((monicIrredFinsetK K t).filter (fun p => p ∣ conductor a.1 π s (Q i) h)).card ≤ 2 := by
      have htall := conductor_height a.2.1 hp hs (hq i) (height a i)
      apply (card_irred_dvd_le htall.1.ne_zero ht).trans
      rw [Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul ht, htall.2.1]
      have := dshort i
      omega
    dsimp only [Y,pairCount];simp only [hcount]
    exact_mod_cast (show _* _ ≤ 4 from Nat.mul_le_mul (hi' 0) (hi' 1))
  have hgood (a : MonicDegK K A) (hb : ¬Bad a.1) (hy : 0<Y a.1) :
      (∀ i, (sqfullPartK (conductor a.1 π s (Q i) h)).natDegree ≤ g/100) ∧
      (∀ i, ¬π ∣ conductor a.1 π s (Q i) h) ∧
      ∃ P : Fin 2 → K[X], (∀ i, P i ∈ monicIrredFinsetK K t) ∧
        (∀ i, P i ∣ conductor a.1 π s (Q i) h) ∧ ¬P 0 ∣ conductor a.1 π s (Q 1) h := by
    have existsP (i : Fin 2) : ∃ p ∈ monicIrredFinsetK K t, p ∣ conductor a.1 π s (Q i) h := by
      by_contra! H
      have hempty : ((monicIrredFinsetK K t).filter (fun p => p ∣ conductor a.1 π s (Q i) h)) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr; exact H
      have hz : affineCount t (s*Q i) (axisD π (Q i*h)) (axisD π a.1)=0 := by
        rw [hcount,hempty];simp
      dsimp only [Y,pairCount] at hy
      rcases (show i=0 ∨ i=1 by fin_cases i <;> simp) with rfl | rfl
      · rw [hz,zero_mul] at hy
        exact lt_irrefl _ hy
      · rw [hz,mul_zero] at hy
        exact lt_irrefl _ hy
    choose P hm hdvd using existsP
    have hsi : ¬P 0 ∣ conductor a.1 π s (Q 1) h := by
      intro hx
      apply hb
      left
      refine ⟨P 0,hm 0,?_,?_⟩ <;> rw [hraw]
      · exact dvd_mul_of_dvd_right (hdvd 0) s
      · exact dvd_mul_of_dvd_right hx s
    have hex (i : Fin 2) : ¬(4*J < (sqfullPartK (conductor a.1 π s (Q i) h)).natDegree ∨
        π∣conductor a.1 π s (Q i) h) := by
      intro hx
      exact hb (Or.inr ⟨i,(hD a.1 i).symm ▸ hx⟩)
    have clean (i : Fin 2) : (sqfullPartK (conductor a.1 π s (Q i) h)).natDegree ≤ g/100 := by
      have hh := not_lt.mp (fun h => hex i (Or.inl h))
      dsimp only [J] at hh;omega
    exact ⟨clean,fun i hx => hex i (Or.inr hx),P,hm,hdvd,hsi⟩
  have hcap : wAvg (fun a : MonicDegK K A => Y a.1) ≤ 4 :=
    by
    apply (Part41a.mean_mono hYcap).trans_eq
    simp [wAvg,card_monicDegK, (pow_ne_zero A (qK_cast_pos (K:=K)).ne')]
  have hbad := Part45t.primitive_pair_bad_rows (A:=A) (B:=B) (t:=t) (J:=J) (H:=2*J)
    (g:=(1:K[X])) Q hp hi rfl dims.1 dims.2.1 dims.2.2.1 dims.2.2.2.1 ht
    dims.2.2.2.2.1 hs Polynomial.monic_one hq hSq hc haxis dims.2.2.2.2.2.2.1 hroot
    (fun i => by rw [natDegree_mul (hq i).ne_zero hs.ne_zero]; have := dshort i; omega)
    dims.2.2.2.2.2.1 (by simp [mul_comm (Q 0),hdeg];dsimp [t];omega) hne hcp
  have hbnd : probMonicDegK K A Bad ≤
      (Δ.natDegree/t:ℕ)*((qK K:ℝ)^t)⁻¹+2*(squarefullError K d B (2*J)+((qK K:ℝ)^π.natDegree)⁻¹) := by
    simpa only [Bad,b,Δ,one_mul,show 2*J+2*J=4*J by omega] using hbad
  have weighted : wAvg (fun a : MonicDegK K A => if Bad a.1 then Y a.1 else 0) ≤
      4*probMonicDegK K A Bad := by
    have point (a : MonicDegK K A) :
        (if Bad a.1 then Y a.1 else 0) ≤ (if Bad a.1 then (4:ℝ) else 0) := by
      by_cases hh : Bad a.1 <;> simp [hh,hYcap]
    apply (Part41a.mean_mono point).trans_eq
    rw [wAvg,probMonicDegK_eq_div,←Finset.sum_filter,card_monicDegK,Nat.cast_pow,
      Finset.sum_const,nsmul_eq_mul]
    ring
  exact ⟨Bad,height,by omega,hY,hYfix,hYcap,hcap,
    weighted.trans (mul_le_mul_of_nonneg_left hbnd (by norm_num)),hgood⟩

/-- A quantitative signed double-marked estimate on one fixed regular axis.
The shift may be below the product degree, or monic of degree one above it.
The two cores have no common-divisor or square-part multiplicities hidden in
the normalization of the monic layer. -/
theorem marked_mobius_pair {A B g d : ℕ} {π s h : K[X]} (Q : Fin 2 → K[X])
    (hp : π.Monic) (hi : Irreducible π) (hs : s.Monic) (hq : ∀ i, (Q i).Monic)
    (hSq : ∀ i, Squarefree (Q i)) (hc : ∀ i, IsCoprime (Q i) h)
    (haxis : ∀ i, ¬ π ∣ Q i) (hne : Q 0 ≠ Q 1)
    (hdeg : ∀ i, (s^2*Q i).natDegree=B)
    (hcase : (A+π.natDegree=2*d+1 ∧ h.natDegree<A+B) ∨
      (A+π.natDegree=2*d ∧ h.Monic ∧ h.natDegree=A+B+1))
    (hg : A+B=3*B+g) (hwide : A+B≤5*B) (hgap : 400≤g)
    (hr : π.natDegree=g/20 ∨ π.natDegree=g/20+1) (hroot : s.natDegree≤g/400) :
    let T := B+3*g/20
    let J := g/400
    let b := fun i => Q i*s^2
    let Δ := b 1*axisD π (b 0*h)+b 0*axisD π (b 1*h)
    |wAvg (fun a : MonicDegK K A => pairCount T π s h Q a.1 *
      ∏ i, (muK ((s^2*Q i)*a.1+h):ℝ))| ≤
      4*(33/Real.sqrt ((qK K:ℝ)^J)+511*((qK K:ℝ)^J)⁻¹)^((512:ℝ)⁻¹) +
      4*((Δ.natDegree/T:ℕ)*((qK K:ℝ)^T)⁻¹ +
        2*(squarefullError K d B (2*J)+((qK K:ℝ)^π.natDegree)⁻¹)) := by
  classical
  intro t J b Δ
  let Y := pairCount t π s h Q
  let f (a : K[X]) := ∏ i, (muK ((s^2*Q i)*a+h):ℝ)
  let E := (33/Real.sqrt ((qK K:ℝ)^J)+511*((qK K:ℝ)^J)⁻¹)^((512:ℝ)⁻¹)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨Bad,geo⟩ := primitive_pair_geometry Q hp hi hs hq hSq hc haxis hne hdeg hcase
    hg hwide hgap hr hroot
  have hgood (a : MonicDegK K A) (hh : ¬ Bad a.1) (hy : 0 < Y a.1) :
      |wAvg (fun u : degreeLT K (A-d) => f (a.1+π*u.1^2))| ≤ E := by
    obtain ⟨clean,unit,P,hm,hdvd,hsi⟩ := geo.marks a hh hy
    exact uniform_good_rate Q P a.2.1 a.2.2 hp hi hs hq hSq hc hdeg (geo.height a)
      hg hwide hgap hr hroot hm hdvd hsi clean unit
  have hf (a : K[X]) : |f a|≤1 := by
    dsimp only [f];rw [Finset.abs_prod]
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro i _
    exact_mod_cast abs_muK_le_one _
  have base := Part42k.marked_fubini (m:=A-d) π geo.box Y f geo.nonneg geo.invariant hf
    (fun a : MonicDegK K A => Bad a.1) hE hgood
  apply base.trans
  rw [mul_comm (4:ℝ) E]
  exact add_le_add (mul_le_mul_of_nonneg_left geo.mean_cap hE) geo.bad_mass


/-- After fixing the short degree, the degree of the raw determinant costs
at most eight possible shared prime markers, uniformly at upper height. -/
theorem raw_det_marker_budget {A B g : ℕ} {π s h : K[X]} (Q : Fin 2 → K[X])
    (hdeg : ∀ i, (s^2*Q i).natDegree=B) (hheight : h.natDegree ≤ A+B+1)
    (hwide : A+B ≤ 5*B) (hgap : 400 ≤ g)
    (hr : π.natDegree=g/20 ∨ π.natDegree=g/20+1) :
    let t := B+3*g/20
    let b := fun i => Q i*s^2
    (b 1*axisD π (b 0*h)+b 0*axisD π (b 1*h)).natDegree/t ≤ 8 := by
  intro t b
  have db (i : Fin 2) : (b i).natDegree=B := by simpa only [b,mul_comm (Q i)] using hdeg i
  have upper i : (b i * h).natDegree ≤ A+2*B+1 :=
    natDegree_mul_le.trans (by rw [db];omega)
  have pair i j : (b i*axisD π (b j*h)).natDegree ≤ B+π.natDegree+(A+2*B+1) := by
    apply natDegree_mul_le.trans
    have := axisD_natDegree_le (le_refl π.natDegree) (upper j)
    rw [db]
    omega
  have bound := (natDegree_add_le (b 1*axisD π (b 0*h)) (b 0*axisD π (b 1*h))).trans
    (max_le (pair 1 0) (pair 0 1))
  rw [Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul (by dsimp [t];omega)]
  dsimp [t];rcases hr with h|h <;> omega

/-- Uniform finite error in the signed prime-witness moment. -/
noncomputable def markedRate (K : Type*) [Field K] [Fintype K] (B g : ℕ) : ℝ :=
  let J := g/400
  4*(33/Real.sqrt ((qK K:ℝ)^J)+511*((qK K:ℝ)^J)⁻¹)^((512:ℝ)⁻¹) +
    4*(8*((qK K:ℝ)^(B+3*g/20))⁻¹ +
      2*((1-(qK K:ℝ)^(-(1/2:ℝ)))⁻¹^2*(1+B)*(qK K:ℝ)^(-(J:ℝ)) +
        ((qK K:ℝ)^(g/20))⁻¹))

/-- The retained signed moment with an error independent of the particular
pair of distinct cores and of the particular axis of the scheduled degree. -/
theorem marked_mobius_uniform {A B g d : ℕ} {π s h : K[X]} (Q : Fin 2 → K[X])
    (hp : π.Monic) (hi : Irreducible π) (hs : s.Monic) (hq : ∀ i, (Q i).Monic)
    (hSq : ∀ i, Squarefree (Q i)) (hc : ∀ i, IsCoprime (Q i) h)
    (haxis : ∀ i, ¬ π ∣ Q i) (hne : Q 0 ≠ Q 1)
    (hdeg : ∀ i, (s^2*Q i).natDegree=B)
    (hcase : (A+π.natDegree=2*d+1 ∧ h.natDegree<A+B) ∨
      (A+π.natDegree=2*d ∧ h.Monic ∧ h.natDegree=A+B+1))
    (hg : A+B=3*B+g) (hwide : A+B≤5*B) (hgap : 400≤g)
    (hr : π.natDegree=g/20 ∨ π.natDegree=g/20+1) (hroot : s.natDegree≤g/400) :
    |wAvg (fun a : MonicDegK K A => pairCount (B+3*g/20) π s h Q a.1 *
      ∏ i, (muK ((s^2*Q i)*a.1+h):ℝ))| ≤ markedRate K B g := by
  have main := marked_mobius_pair Q hp hi hs hq hSq hc haxis hne hdeg hcase hg hwide hgap hr hroot
  have dh : h.natDegree ≤ A+B+1 := by rcases hcase with H|H <;> omega
  have hb := raw_det_marker_budget (A:=A) (π:=π) Q hdeg dh hwide hgap hr
  have hsf := (Part45t.third_squarefull_margin (K:=K) (A:=A) (B:=B) (n:=A+B)
    (g:=g) (r:=π.natDegree) (d:=d) rfl hg.symm (by rcases hcase with H|H <;> omega)).2
  have hq' := qK_cast_ge_two (K:=K)
  unfold markedRate
  dsimp only at main hb ⊢
  apply main.trans
  gcongr <;> first | exact_mod_cast hb | omega | linarith

end SuperPolyChar2.Part45v
