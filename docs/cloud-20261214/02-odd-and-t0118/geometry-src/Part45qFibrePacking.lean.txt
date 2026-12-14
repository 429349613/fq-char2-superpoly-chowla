import SuperPolyChar2.Part41hAxisErrors
import SuperPolyChar2.Part41g3AxisLift
import SuperPolyChar2.Part41n2DilatedFibre
import SuperPolyChar2.Part45cThirdBudgets
import SuperPolyChar2.Part45pThreeBinFibre
import SuperPolyChar2.Part42kMarkedTwoRows

/-! # The two transformed rows, their freezing modulus and the three marker bins -/

namespace SuperPolyChar2.Part45q

open Polynomial Finset Char2Chowla.Part27a1
open Part39a Part32a Part34 Part41d Part41e Part41g Part41h
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- In the lower branch the long product supplies the leading term.
In the upper branch a monic target supplies it and the axis parity changes. -/
def RowHeight (a π s q h : K[X]) (d : ℕ) : Prop :=
  (h.degree < (a*(s^2*q)).degree ∧ a.natDegree+π.natDegree=2*d+1) ∨
  (h.Monic ∧ h.natDegree=a.natDegree+(s^2*q).natDegree+1 ∧
    a.natDegree+π.natDegree=2*d)

noncomputable def conductor (a π s q h : K[X]) : K[X] :=
  s*q*axisD π a + axisD π (q*h)

/-- Both choices of axis parity give the same exact height for the transformed
conductor, as well as the height inequality for the even coordinate at infinity. -/
theorem conductor_height {a π s q h : K[X]} {d : ℕ}
    (ha : a.Monic) (hπ : π.Monic) (hs : s.Monic) (hq : q.Monic)
    (height : RowHeight a π s q h d) :
    (conductor a π s q h).Monic ∧
    (conductor a π s q h).natDegree = d+s.natDegree+q.natDegree ∧
    (axisE π (q*(a*(s^2*q)+h))).natDegree ≤ d+s.natDegree+q.natDegree := by
  let f := a*(s^2*q)
  have hf : f.Monic := ha.mul ((hs.pow 2).mul hq)
  have df : f.natDegree = a.natDegree+2*s.natDegree+q.natDegree := by
    dsimp [f]
    rw [natDegree_mul ha.ne_zero ((hs.pow 2).mul hq).ne_zero,
      natDegree_mul (hs.pow 2).ne_zero hq.ne_zero, natDegree_pow]
    omega
  have dsq : (s^2*q).natDegree = 2*s.natDegree+q.natDegree := by
    rw [natDegree_mul (hs.pow 2).ne_zero hq.ne_zero, natDegree_pow]
  have good : (f+h).Monic ∧ (π*(q*(f+h))).natDegree=2*(d+s.natDegree+q.natDegree)+1 := by
    rcases height with ⟨hh,par⟩ | ⟨hm,dh,par⟩
    · have hm : (f+h).Monic := hf.add_of_left hh
      refine ⟨hm,?_⟩
      rw [natDegree_mul hπ.ne_zero (hq.mul hm).ne_zero, natDegree_mul hq.ne_zero hm.ne_zero,
        natDegree_add_eq_left_of_degree_lt hh, df]
      omega
    · have hh : f.degree < h.degree := by
        rw [degree_eq_natDegree hf.ne_zero, degree_eq_natDegree hm.ne_zero]
        exact_mod_cast (by omega : f.natDegree<h.natDegree)
      have hm' : (f+h).Monic := hm.add_of_right hh
      refine ⟨hm',?_⟩
      rw [natDegree_mul hπ.ne_zero (hq.mul hm').ne_zero, natDegree_mul hq.ne_zero hm'.ne_zero,
        natDegree_add_eq_right_of_degree_lt hh]
      omega
  have hd : axisD π (q*(f+h)) = conductor a π s q h := by
    rw [show q*(f+h) = (s*q)^2*a + q*h by dsimp [f]; ring, axisD_dil]
    rfl
  simpa only [hd] using axisD_monic_and_deg_of_odd_prod hπ (hq.mul good.1) good.2

/-- The extra factor s² freezes the square part of the short variable. -/
noncomputable def commonFreeze (s : K[X]) (D : Fin 2 → K[X]) := s^2 * freezeMod D

omit [Fintype K] [CharP K 2] in
theorem common_freeze_degree {s : K[X]} (hs : s.Monic) (D : Fin 2 → K[X]) {H : ℕ}
    (hD : ∀ i, (sqfullPartK (D i)).natDegree ≤ H) :
    (commonFreeze s D).Monic ∧ (commonFreeze s D).natDegree ≤ 2+2*s.natDegree+4*H := by
  have hm := Part41g3.freeze_monic D
  refine ⟨(hs.pow 2).mul hm,?_⟩
  rw [commonFreeze, natDegree_mul (hs.pow 2).ne_zero hm.ne_zero, natDegree_pow]
  have hh := freeze_degree D hD
  omega

omit [Fintype K] [CharP K 2] in
/-- Divisibility by a marker of degree greater than the squarefull budget
already puts the marker in the simple support. -/
theorem marker_simple_support {D P : K[X]} (hD : D ≠ 0) (hm : P.Monic)
    (hi : Irreducible P) (hd : P ∣ D) (cut : (sqfullPartK D).natDegree < P.natDegree) :
    P ∈ irredSuppK (sqfreePartK D) ∧ ¬ P^2 ∣ D := by
  have noSquare := simple_of_sqfull hD hm hi cut
  have supp := (mem_irredSuppK_iff hD).mpr ⟨hm,hi,hd⟩
  have hpos := multK_pos_of_mem_irredSuppK supp
  have hlt : ¬ 2 ≤ multK D P := fun hh => noSquare ((pow_dvd_iff_multK_le hm hi.prime hD 2).mpr hh)
  exact ⟨mem_irredSuppK_sqfreePartK.mpr ⟨supp,by omega⟩, noSquare⟩

/-- The same integer margins survive either parity choice of the axis r. -/
theorem packing_margins {A B g r d R : ℕ} (hn : A+B=3*B+g) (hwide : A+B≤5*B)
    (hgap : 400≤g) (hr : r=g/20 ∨ r=g/20+1) (hd : 2*d≤A+r ∧ A+r≤2*d+1)
    (hR : R≤2+2*(g/400)+4*(g/100)) :
    let t := B+3*g/20
    let J := g/400
    let m := A-d-R
    0 < J ∧ J ≤ t ∧ t ≤ m ∧ m ≤ 2*t ∧ d+B+J ≤ m+t ∧ t+J ≤ m ∧ r < t ∧ g/100 < t := by
  dsimp
  rcases hr with hr|hr <;> omega

/-- Data consumed by the three-bin estimate. Its degree-m box is the quotient
box after fixing one residue modulo the common freezing polynomial. -/
structure PackedRows (D P c : Fin 2 → K[X]) (t J m : ℕ) : Prop where
  monicD : ∀ i, (D i).Monic
  monicP : ∀ i, (P i).Monic
  irreducibleP : ∀ i, Irreducible (P i)
  mark : ∀ i, P i ∈ irredSuppK (sqfreePartK (D i))
  markerDeg : ∀ i, (P i).natDegree = t
  distinct : Function.Injective P
  isolated : ∀ i : Fin 2, i ≠ 0 → ¬ P 0 ∣ D i
  targetDiv : P 0 ∣ D 0
  targetSimple : ¬ (P 0)^2 ∣ D 0
  targetUnit : ¬ P 0 ∣ c 0
  markerMargin : J ≤ t
  complete : t ≤ m
  short : m ≤ 2*t
  rowGap : ∀ i, (D i).natDegree+J ≤ m+(P i).natDegree
  otherGap : t+J ≤ m

/-- Construct the good-box data directly from the two short inputs, two marked
divisors, the squarefull cutoff, and absence of a shared target marker.
Marker simplicity and all three bin degree margins are consequences. -/
theorem pack_affine_rows {a π s h : K[X]} (q P : Fin 2 → K[X]) {B d g : ℕ}
    (ha : a.Monic) (hπ : π.Monic) (hs : s.Monic) (hq : ∀ i, (q i).Monic)
    (height : ∀ i, RowHeight a π s (q i) h d)
    (short_deg : ∀ i, (s^2*q i).natDegree = B)
    (hn : a.natDegree+B=3*B+g) (hwide : a.natDegree+B≤5*B) (hgap : 400≤g)
    (hr : π.natDegree=g/20 ∨ π.natDegree=g/20+1)
    (hroot : s.natDegree≤g/400)
    (hPm : ∀ i, (P i).Monic) (hPi : ∀ i, Irreducible (P i))
    (hPt : ∀ i, (P i).natDegree=B+3*g/20)
    (hmark : ∀ i, P i ∣ conductor a π s (q i) h)
    (hiso : ¬ P 0 ∣ conductor a π s (q 1) h)
    (hfull : ∀ i, (sqfullPartK (conductor a π s (q i) h)).natDegree ≤ g/100) :
    let D := fun i => conductor a π s (q i) h
    let R := commonFreeze s D
    let c := fun i => (π*(s*q i))*R
    PackedRows D P c (B+3*g/20) (g/400) (a.natDegree-d-R.natDegree) := by
  classical
  intro D R c
  have hD (i : Fin 2) := conductor_height ha hπ hs (hq i) (height i)
  have dshort (i : Fin 2) : 2*s.natDegree+(q i).natDegree=B := by
    simpa only [natDegree_mul (hs.pow 2).ne_zero (hq i).ne_zero, natDegree_pow] using short_deg i
  have cap := common_freeze_degree hs D hfull
  have rd : R.natDegree ≤ 2+2*(g/400)+4*(g/100) := by
    change (commonFreeze s D).natDegree ≤ _
    omega
  have par : 2*d≤a.natDegree+π.natDegree ∧ a.natDegree+π.natDegree≤2*d+1 := by
    rcases height 0 with ⟨_,ho⟩|⟨_,_,he⟩ <;> omega
  obtain ⟨_, hj, hm, hm', hrow, hother, hr', hH⟩ :=
    packing_margins hn hwide hgap hr par rd
  have markers (i : Fin 2) := marker_simple_support (hD i).1.ne_zero (hPm i) (hPi i) (hmark i)
    ((hfull i).trans_lt ((hPt i).symm ▸ hH))
  have hi : P 0 ≠ P 1 := fun e => hiso (e ▸ hmark 1)
  have inj : Function.Injective P := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first | rfl | exact (hi eq).elim | exact (hi eq.symm).elim
  have hsize : (s*q 0).natDegree < (P 0).natDegree := by
    rw [natDegree_mul hs.ne_zero (hq 0).ne_zero, hPt]
    have := dshort 0
    omega
  have avoid {p : K[X]} (nz : p ≠ 0) (small : p.natDegree < (P 0).natDegree) : ¬P 0 ∣ p :=
    fun hd => small.not_ge (natDegree_le_of_dvd hd nz)
  have hPdeg : 1 < (P 0).natDegree := by rw [hPt]; omega
  have uX := avoid (X_ne_zero : (X:K[X]) ≠ 0) (by simpa only [natDegree_X] using hPdeg)
  have us : ¬ P 0 ∣ s := fun he => avoid (mul_ne_zero hs.ne_zero (hq 0).ne_zero) hsize
    (dvd_mul_of_dvd_left he _)
  have uR : ¬ P 0 ∣ R := by
    change ¬ P 0 ∣ s^2*(X^2*∏ i, (sqfullPartK (D i))^2)
    apply (hPi 0).prime.not_dvd_mul
    · exact fun hd => us ((hPi 0).prime.dvd_of_dvd_pow hd)
    · apply (hPi 0).prime.not_dvd_mul
      · exact fun hd => uX ((hPi 0).prime.dvd_of_dvd_pow hd)
      · intro hv
        obtain ⟨i,_,hh⟩ := ((hPi 0).prime.dvd_finsetProd_iff _).mp hv
        have hd := (hPi 0).prime.dvd_of_dvd_pow hh
        exact avoid (sqfullPartK_monic (D i)).ne_zero ((hfull i).trans_lt ((hPt 0).symm ▸ hH)) hd
  have uc : ¬ P 0 ∣ c 0 :=
    (hPi 0).prime.not_dvd_mul ((hPi 0).prime.not_dvd_mul
      (avoid hπ.ne_zero ((hPt 0).symm ▸ hr')) (avoid (mul_ne_zero hs.ne_zero (hq 0).ne_zero) hsize)) uR
  refine ⟨fun i => (hD i).1,hPm,hPi,fun i => (markers i).1,hPt,inj,?_,hmark 0,
    (markers 0).2,uc,hj,hm,hm',?_,hother⟩
  · intro i he
    fin_cases i
    · exact (he rfl).elim
    · exact hiso
  · intro i
    rw [hPt]
    change (conductor a π s (q i) h).natDegree+_ ≤ _
    rw [(hD i).2.1]
    have := dshort i
    omega

attribute [local instance] fintypeDegreeLTK

/-- The normalized good-fibre bound for the two original shifted Möbius values,
including arbitrary offsets in the long polynomial and either target height. -/
theorem good_shifted_pair {a π s h : K[X]} (q P : Fin 2 → K[X]) {B d g : ℕ}
    (ha : a.Monic) (hπ : π.Monic) (hs : s.Monic) (hq : ∀ i, (q i).Monic)
    (height : ∀ i, RowHeight a π s (q i) h d)
    (short_deg : ∀ i, (s^2*q i).natDegree = B)
    (hn : a.natDegree+B=3*B+g) (hwide : a.natDegree+B≤5*B) (hgap : 400≤g)
    (hr : π.natDegree=g/20 ∨ π.natDegree=g/20+1)
    (hroot : s.natDegree≤g/400)
    (hPm : ∀ i, (P i).Monic) (hPi : ∀ i, Irreducible (P i))
    (hPt : ∀ i, (P i).natDegree=B+3*g/20)
    (hmark : ∀ i, P i ∣ conductor a π s (q i) h)
    (hiso : ¬ P 0 ∣ conductor a π s (q 1) h)
    (hfull : ∀ i, (sqfullPartK (conductor a π s (q i) h)).natDegree ≤ g/100)
    (hpi_ir : Irreducible π) (hsf : ∀ i, Squarefree (q i)) (hcop : ∀ i, IsCoprime (q i) h)
    (hgoodπ : ∀ i, ¬π ∣ conductor a π s (q i) h) :
    let D := fun i => conductor a π s (q i) h
    let R := commonFreeze s D
    let m := a.natDegree-d
    |wAvg (fun x : degreeLT K m => ∏ i : Fin 2,
      (muK ((s^2*q i)*(a+π*x.1^2)+h) : ℝ))| ≤
      (33/Real.sqrt ((qK K:ℝ)^(m-R.natDegree-(B+3*g/20))) +
        511*((qK K:ℝ)^(g/400))⁻¹)^((512:ℝ)⁻¹) := by
  classical
  intro D R m
  let U (i : Fin 2) := axisE π (q i*(a*(s^2*q i)+h))
  let c (i : Fin 2) := π*(s*q i)
  have geo := pack_affine_rows q P ha hπ hs hq height short_deg hn hwide hgap hr hroot hPm hPi
    hPt hmark hiso hfull
  have hD (i : Fin 2) := conductor_height ha hπ hs (hq i) (height i)
  have par : 2*d≤a.natDegree+π.natDegree ∧ a.natDegree+π.natDegree≤2*d+1 := by
    rcases height 0 with ⟨_,ho⟩|⟨_,_,he⟩ <;> omega
  have tpos : 0 < B+3*g/20 := by omega
  have fit : R.natDegree ≤ m := by
    have hM : B+3*g/20 ≤ m-R.natDegree := geo.complete
    omega
  have freeze (i : Fin 2) : freezeMod D ∣ c i * R :=
    dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have ordinary (i : Fin 2) (x : degreeLT K m) : (U i+c i*x.1).natDegree ≤ (D i).natDegree := by
    apply Part42k.row_height
    · change (axisE π _).natDegree ≤ (conductor a π s (q i) h).natDegree
      rw [(hD i).2.1]
      exact (hD i).2.2
    · change (π*(s*q i)).natDegree+(a.natDegree-d-1) ≤ (conductor a π s (q i) h).natDegree
      rw [natDegree_mul hπ.ne_zero (hs.mul (hq i)).ne_zero,natDegree_mul hs.ne_zero (hq i).ne_zero,
        (hD i).2.1]
      have short := short_deg i
      rw [natDegree_mul (hs.pow 2).ne_zero (hq i).ne_zero, natDegree_pow] at short
      omega
  have other : (∑ i ∈ univ.erase (0 : Fin 2), (P i).natDegree) + g/400 ≤ m-R.natDegree := by
    simpa only [hPt, sum_const, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin, Nat.reduceSub, one_nsmul] using
      (show (B+3*g/20)+g/400 ≤ m-R.natDegree from geo.otherGap)
  have main := Part45p.three_bin_mobius_fibre (m:=m) (J:=g/400) 0 D P U c R geo.monicD
    hPm hPi geo.distinct geo.mark geo.isolated geo.targetDiv geo.targetSimple
    (common_freeze_degree hs D hfull).1 fit freeze geo.targetUnit
    ((hPt 0).symm ▸ geo.markerMargin) ((hPt 0).symm ▸ geo.complete)
    ((hPt 0).symm ▸ geo.short) geo.rowGap other ordinary
  let f (x : degreeLT K m) : ℝ := ∏ i, (muK ((U i+c i*x.1)^2+X*(D i)^2) : ℝ)
  let σ : ℝ := ∏ i, (-(muK (q i):ℝ))
  have hu : |σ| = 1 := by
    dsimp [σ]
    rw [Finset.abs_prod]
    apply Finset.prod_eq_one
    intro i _
    rw [abs_neg, ← Int.cast_abs]
    simp [muK, hsf i]
  have factor (x : degreeLT K m) :
      (∏ i : Fin 2,(muK ((s^2*q i)*(a+π*x.1^2)+h) : ℝ)) = σ*f x := by
    dsimp only [σ, f]
    rw [← Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    have he : (q i*s)^2*a+q i*h = q i*(a*(s^2*q i)+h) := by ring
    have hd : axisD π ((q i*s)^2*a+q i*h) = D i := by
      rw [Part34.axisD_dil]
      change (q i*s)*_+_ = (s*q i)*_+_
      rw [mul_comm (q i) s]
    rw [Part42k.normalize_slope (S:=q i) (r:=s) (by ring) (hsf i) (hcop i),
      Part34.muK_dil_axis_case1 hpi_ir (hd ▸ hgoodπ i), hd, he]
    dsimp only [U,c]
    push_cast
    rw [mul_comm (q i) s]
    ring
  change |wAvg f| ≤ _ at main
  simp_rw [factor]
  rw [wAvg, ← Finset.mul_sum, mul_div_assoc, abs_mul, hu, one_mul]
  simpa only [hPt, wAvg] using main

end SuperPolyChar2.Part45q
