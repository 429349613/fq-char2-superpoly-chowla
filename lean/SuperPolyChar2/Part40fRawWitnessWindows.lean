import SuperPolyChar2.Part39tRegimeCDegreeDrop
import SuperPolyChar2.Part39mLinearWitnessClosure
import SuperPolyChar2.Part37fSemiprimeConductors

/-! # Choosing a middle window on raw two-row Frobenius conductors -/
namespace SuperPolyChar2.Part40f

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b1 Char2Chowla.Part27b2A Char2Chowla.Part27b2D
open SuperPolyChar2.Part32a SuperPolyChar2.Part32d SuperPolyChar2.Part34
open SuperPolyChar2.Part39a SuperPolyChar2.Part39c SuperPolyChar2.Part39f
open SuperPolyChar2.Part39j SuperPolyChar2.Part39m
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance rawWindowFintype (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (degreeLT L n) := fintypeDegreeLTK L n
noncomputable local instance rawWindowMonicFintype (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (MonicDegK L n) := fintypeMonicDegK L n

/-- A window is available when neither raw row has a prime divisor of a degree in it. -/
def clearWindow {N : ℕ} (I : Fin N → Set ℕ) (D : Fin 2 → K[X]) (j : Fin N) : Prop :=
  ∀ i P, P.Monic → Irreducible P → P ∣ D i → P.natDegree ∉ I j

omit [Fintype K] [CharP K 2] in
/-- Each occupied disjoint window consumes a different prime in the product of
the two nonzero raw conductors. The result applies in particular to sixteen windows. -/
theorem exists_clearWindow {N m : ℕ} (I : Fin N → Set ℕ) (D : Fin 2 → K[X])
    (h0 : ∀ i, D i ≠ 0) (hdis : Pairwise fun i j => Disjoint (I i) (I j))
    (hlo : ∀ i t, t ∈ I i → m ≤ t)
    (hfit : (D 0).natDegree+(D 1).natDegree<N*m) :
    ∃ j, clearWindow I D j := by
  classical
  by_contra! H
  have hbad (j : Fin N) : ∃ i P, P.Monic ∧ Irreducible P ∧ P ∣ D i ∧ P.natDegree ∈ I j := by
    specialize H j
    simpa only [clearWindow,not_forall,exists_prop,not_not] using H
  choose i P hm hi hd hI using hbad
  have hcop (a b : Fin N) (hne : a≠b) : IsCoprime (P a) (P b) := by
    apply (hi a).coprime_iff_not_dvd.mpr
    intro hab
    have he := monic_prime_dvd_prime_eq (hm a) (hm b)
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hi a))
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hi b)) hab
    exact (Set.disjoint_left.mp (hdis hne)) (hI a) (he.symm ▸ hI b)
  have hdprod : (∏ j, P j) ∣ D 0*D 1 := by
    apply Finset.prod_dvd_of_coprime (fun a _ b _ hab => hcop a b hab)
    intro a _
    have hh := hd a
    have hor (k : Fin 2) : k=0 ∨ k=1 := by fin_cases k <;> simp
    rcases hor (i a) with he | he
    · rw [he] at hh; exact dvd_mul_of_dvd_left hh _
    · rw [he] at hh; exact dvd_mul_of_dvd_right hh _
  have hl := Polynomial.natDegree_le_of_dvd hdprod (mul_ne_zero (h0 0) (h0 1))
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => hm j),
    Polynomial.natDegree_mul (h0 0) (h0 1)] at hl
  have hsum : N*m ≤ ∑ j, (P j).natDegree := by
    simpa using Finset.sum_le_sum (s:=univ) (fun j _ => hlo j _ (hI j))
  omega

omit [Fintype K] [CharP K 2] in
/-- Standard separated integer endpoints are enough for prime-window disjointness. -/
theorem window_pairwise {N : ℕ} (lo hi : Fin N → ℕ)
    (hsep : ∀ i j, i<j → hi j<lo i) :
    Pairwise fun i j => Disjoint (Set.Icc (lo i) (hi i)) (Set.Icc (lo j) (hi j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hij with hd | hd
  · exact (not_lt_of_ge (hx.1.trans hy.2)) (hsep i j hd)
  · exact (not_lt_of_ge (hy.1.trans hx.2)) (hsep j i hd)

/-- A deterministic selector is measurable with respect to the raw conductor pair. -/
noncomputable def selectedWindow (I : Fin 16 → Set ℕ) (D : Fin 2 → K[X]) : Fin 16 :=
  if h : ∃ j, clearWindow I D j then h.choose else 0

omit [Fintype K] [CharP K 2] in
theorem selectedWindow_clear (I : Fin 16 → Set ℕ) (D : Fin 2 → K[X])
    (h : ∃ j, clearWindow I D j) : clearWindow I D (selectedWindow I D) := by
  simp only [selectedWindow,dite_eq_left h]
  exact h.choose_spec

/-- Give each nonzero pair to exactly one window. -/
noncomputable def windowWeight (I : Fin 16 → Set ℕ) (w : (Fin 2 → K[X]) → ℝ)
    (j : Fin 16) (D : Fin 2 → K[X]) : ℝ :=
  if (∀ i, D i ≠ 0) ∧ selectedWindow I D = j then w D else 0

omit [Fintype K] [CharP K 2] in
theorem sum_windowWeight (I : Fin 16 → Set ℕ) (w : (Fin 2 → K[X]) → ℝ) (D : Fin 2 → K[X]) :
    ∑ j, windowWeight I w j D = if ∀ i, D i≠0 then w D else 0 := by
  classical
  by_cases h : ∀ i, D i≠0 <;> simp [windowWeight,h]

theorem windowWeight_square_axis {π : K[X]} (c z : Fin 2 → K[X])
    (F v u : K[X]) (I : Fin 16 → Set ℕ) (w : (Fin 2 → K[X]) → ℝ) (j : Fin 16) :
    windowWeight I w j (rows π c z (F+(π*u^2)*v^2)) = windowWeight I w j (rows π c z F) := by
  apply congrArg (windowWeight I w j)
  funext i
  rw [show F+(π*u^2)*v^2=F+π*(u*v)^2 by ring]
  exact axisD_dil_shift π (c i) F (z i) (u*v)

/-- The actual mid-windows are separated by the change of square multiplier.
Here (K_j) counts the removed leading coefficients; `lo` and `hi` are the
integer endpoints of the mid band in `isBadSingleCondK`. -/
theorem separated_mid_windows (M step : ℕ) (trim cut : Fin 16 → ℕ)
    (hroom : ∀ j, j.val*step+trim j+cut j ≤ M) (hwidth : ∀ j, trim j+cut j+6 ≤ step) :
    let m₀ := fun j : Fin 16 => M-j.val*step
    let lo := fun j => (m₀ j-trim j-cut j)/2
    let hi := fun j => (m₀ j-trim j+1)/2
    Pairwise fun i j => Disjoint (Set.Icc (lo i) (hi i)) (Set.Icc (lo j) (hi j)) := by
  intro m₀ lo hi
  apply window_pairwise
  intro i j hij
  have hgap : i.val*step+step ≤ j.val*step := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hij
  have := hroom i; have := hroom j; have := hwidth i
  dsimp only [hi,lo,m₀]
  omega

omit [Fintype K] [CharP K 2] in
/-- The first-available selected window excludes every primitive mid-factor
whenever the primitive row divides the square-lift of its raw row. -/
theorem windowWeight_excludes_primitive {I : Fin 16 → Set ℕ} {D V : Fin 2 → K[X]}
    (w : (Fin 2 → K[X]) → ℝ) {j : Fin 16} (hw : windowWeight I w j D ≠ 0)
    (hex : ∃ k, clearWindow I D k) (u : K[X]) (hd : ∀ i, V i ∣ u*D i)
    (hu : ∀ P : K[X], P.Monic → Irreducible P → P.natDegree ∈ I j → ¬ P∣u) :
    ∀ i P, P.Monic → Irreducible P → P ∣ V i → P.natDegree ∉ I j := by
  have hj : selectedWindow I D = j := by
    by_contra hh
    exact hw (by simp [windowWeight,hh])
  have hclear := hj ▸ selectedWindow_clear I D hex
  intro i P hm hi hp hP
  have hdP := (UniqueFactorizationMonoid.irreducible_iff_prime.mp hi).dvd_or_dvd (dvd_trans hp (hd i))
  exact hclear i P hm hi (hdP.resolve_left (hu P hm hi hP)) hP

/-- Sum the sixteen genuinely weighted class estimates and restore the zero-conductor
set with its measure. This is an unlayered bound on the raw weighted correlation. -/
theorem raw_weight_of_windows {n r d m : ℕ} (ho : n+r=2*d+1) (hs : d+m=n) (hn : 0<n)
    (π : K[X]) (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree=r)
    (c z : Fin 2 → K[X]) (hc : ∀ i, (c i).Monic)
    (t : Fin 2 → ℕ) (I : Fin 16 → Set ℕ) (f : degreeLT K n → ℝ) (hf : ∀ x, |f x|≤1)
    (err : ℝ) (hwin : ∀ j, |wAvg (fun x => windowWeight I (conductorWeight t) j
      (rows π c z (monicOfDegLT n x).1)*f x)| ≤ err) :
    |wAvg (fun x => conductorWeight t (rows π c z (monicOfDegLT n x).1)*f x)| ≤
      16*err + (primeTuples K t).card*(2*(qK K:ℝ)^(-(d:ℤ))) := by
  classical
  let D (x : degreeLT K n) := rows π c z (monicOfDegLT n x).1
  let bad (G : K[X]) := ∃ i, rows π c z G i=0
  let total : ℝ := (primeTuples K t).card
  let zeroTerm (x : degreeLT K n) := if bad (monicOfDegLT n x).1 then conductorWeight t (D x)*f x else 0
  let W (j : Fin 16) (x : degreeLT K n) := windowWeight I (conductorWeight t) j (D x)*f x
  have he (x) : conductorWeight t (D x)*f x = (∑ j,W j x)+zeroTerm x := by
    simp only [W,← Finset.sum_mul,sum_windowWeight]
    by_cases hz : ∃ i,D x i=0
    · obtain ⟨i,hi⟩ := hz
      have hn' : ¬ ∀ i,D x i≠0 := fun h => h i hi
      have hz : bad (monicOfDegLT n x).1 := ⟨i,hi⟩
      simp [hn',zeroTerm,hz]
    · have hy : ∀ i,D x i≠0 := by simpa using hz
      change ¬ bad (monicOfDegLT n x).1 at hz
      simp [hy,zeroTerm,hz]
  have prob := Part39c.tail_union_le (n:=n) (fun i G => rows π c z G i=0)
    (fun _ _ => False) ((qK K:ℝ)^(-(d:ℤ))) 0
    (fun i => Part39t.prob_raw_zero hπm hπi hπd ho hs hn (hc i) _) (fun _ => by simp [probMonicDegK])
  have hprob : probMonicDegK K n bad ≤ 2*(qK K:ℝ)^(-(d:ℤ)) := by simpa [bad] using prob
  have zbound : |wAvg zeroTerm| ≤ total*(2*(qK K:ℝ)^(-(d:ℤ))) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hprob (show 0≤total by dsimp [total]; positivity))
    rw [wAvg,abs_div,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ)≤Fintype.card (degreeLT K n)),
      probMonicDegK_eq_avg_degLT,← mul_div_assoc,Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro x _
    by_cases hx : bad (monicOfDegLT n x).1
    · simp only [zeroTerm,ite_eq_left hx,abs_mul,mul_one]
      exact (mul_le_mul (Part39t.abs_weight_le_all_tuples t (D x)) (hf x) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    · simp [zeroTerm,hx]
  change |wAvg (fun x => conductorWeight t (D x)*f x)| ≤ _
  have hsplit : wAvg (fun x => conductorWeight t (D x)*f x) = (∑ j, wAvg (W j))+wAvg zeroTerm := by
    simp only [wAvg,he,Finset.sum_add_distrib,add_div,← Finset.sum_div]
    rw [Finset.sum_comm]
  rw [hsplit]
  apply (abs_add_le _ _).trans (add_le_add _ zbound)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ _j : Fin 16, err := Finset.sum_le_sum (fun j _ => hwin j)
       _ = _ := by simp [nsmul_eq_mul]

/-- Unclip before taking moments.  This controls the actual unweighted correlation
from the sixteen window estimates on each axis, including the exceptional zero rows. -/
theorem raw_corr_of_windows {ι : Type*} [Fintype ι] [Nontrivial ι]
    {n r d m L : ℕ} (ho : n+r=2*d+1) (hs : d+m=n) (hn : 0<n)
    (π : ι → K[X]) (hp : ∀ i, π i ∈ monicIrredFinsetK K r) (hi : Function.Injective π)
    (c z : Fin 2 → K[X]) (hc : ∀ i, (c i).Monic)
    (hdeg : ∀ j (F : MonicDegK K n) i, (rows (π j) c z F.1 i).natDegree ≤ L)
    (t : Fin 2 → ℕ) (ht : Function.Injective t) (hsep : ∀ i, 2*r<t i)
    (htot : ∑ i,t i ≤ m) (hsl : ∀ p ∈ primeTuples K t, ∀ i, IsCoprime (p i) (c i))
    (htu : 0 < (primeTuples K t).card)
    (I : ι → Fin 16 → Set ℕ) (f : degreeLT K n → ℝ) (hf : ∀ x, |f x|≤1)
    (err : ℝ) (hwin : ∀ j w, |wAvg (fun x => windowWeight (I j) (conductorWeight t) w
      (rows (π j) c z (monicOfDegLT n x).1)*f x)| ≤ err) :
    let u : ℝ := (primeTuples K t).card/(qK K:ℝ)^(∑ i,t i)
    let T : ℝ := (primeTuples K t).card
    let rare : ℝ := 2*(qK K:ℝ)^(-(d:ℤ))
    |wAvg f| ≤ (16*err+T*rare)/u +
      Real.sqrt ((((L:ℝ)^2)^2 + T^2*rare)/((Fintype.card ι:ℝ)*u^2)) := by
  intro u T rare
  let Y (j : ι) (x : degreeLT K n) := conductorWeight t (rows (π j) c z (monicOfDegLT n x).1)
  have hπ (j) := mem_monicIrredFinsetK_iff.mp (hp j)
  have hbudget (j) : (π j).natDegree+2*m ≤ n+1 := by rw [(hπ j).2.2]; omega
  have hunit (j l : ι) (hne : j≠l) (P) (hP : P∈primeTuples K t) :=
    primeTuple_axis_unit hsep hP (hp j) (hp l) (fun he => hne (hi he))
  have hu : 0<u := div_pos (by exact_mod_cast htu) (pow_pos (qK_cast_pos (K:=K)) _)
  have hmean (j : ι) : wAvg (Y j)=u := by
    obtain ⟨l,hl⟩ := exists_ne j
    exact dilated_weight_mean t (π j) (π l) c z ht hsl (hunit j l hl.symm) htot (hbudget l)
  have hmix (j l : ι) (hne : j≠l) : wAvg (fun x => Y j x*Y l x)=u^2 :=
    dilated_weight_mixed_mean t (π j) (π l) c z ht hsl (hunit l j hne.symm) htot (hbudget j) (hbudget l)
  have hdiag (j : ι) : wAvg (fun x => Y j x^2) ≤ ((L:ℝ)^2)^2+T^2*rare := by
    have H := Part39t.raw_weight_second_moment (hπ j).1 (hπ j).2.1 (hπ j).2.2 ho hs hn c z hc t (hdeg j)
    convert H using 2; rfl
  exact abs_mean_le_of_witness_moments Y f hu hmean hmix hdiag hf
    (fun j => raw_weight_of_windows ho hs hn (π j) (hπ j).1 (hπ j).2.1 (hπ j).2.2
      c z hc t (I j) f hf err (hwin j))

end SuperPolyChar2.Part40f
