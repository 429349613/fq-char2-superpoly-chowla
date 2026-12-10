import SuperPolyChar2.Part42m2WitnessErrors

/-! # Bad axes and shared targets for the uncentered two-row prime witness -/
namespace SuperPolyChar2.Part42m
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part32c SuperPolyChar2.Part33a SuperPolyChar2.Part34
open SuperPolyChar2.Part39a SuperPolyChar2.Part39j
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

/-- A fixed row pair loses only one determinant-zero axis and the prime axes
dividing either raw slope. The latter count includes multiplicities only once. -/
theorem bad_raw_axes_card {b c h : K[X]} (hb : b ≠ 0) (hc : c ≠ 0)
    (hbc : b ≠ c) (hh : h ≠ 0) {r : ℕ} (hr : 1≤r) :
    ((monicIrredFinsetK K r).filter (fun π => π ∣ b*c ∨
      c*axisD π (b*h)+b*axisD π (c*h)=0)).card ≤ (b.natDegree+c.natDegree)/r+1 := by
  classical
  let I := monicIrredFinsetK K r
  have hD := Part37.card_zero_bilinear_cross_axes_le_one I
    (fun π hp => ⟨(mem_monicIrredFinsetK_iff.mp hp).1,(mem_monicIrredFinsetK_iff.mp hp).2.1⟩)
    hb hc hbc hh
  have hP := card_irred_dvd_le (mul_ne_zero hb hc) hr
  rw [Polynomial.natDegree_mul hb hc] at hP
  rw [Finset.filter_or]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hP hD)

/-- Each admissible degree-t target removes exactly one residue class from
the monic projection. The bound covers both axis parities and arbitrary intercepts. -/
theorem projected_hit {n r d m t : ℕ} {π P c z : K[X]} (hπm : π.Monic)
    (hi : Irreducible π) (hπd : π.natDegree=r) (hpar : n+r=2*d+1 ∨ n+r=2*d)
    (hs : d+m=n) (hn : 0<n) (hPm : P.Monic) (hP : Irreducible P) (hPt : P.natDegree=t)
    (ht : t≤d) (hc : ¬P∣c) :
    probMonicDegK K n (fun F => P∣axisD π (c^2*F+z)) ≤ ((qK K:ℝ)^t)⁻¹ := by
  have ap (v : K[X]) : probMonicDegK K d (fun U => P∣c*U+v) = ((qK K:ℝ)^t)⁻¹ := by
    rw [probMonicDegK_eq_div,card_monicDegK_ap_dvd hPm (hP.coprime_iff_not_dvd.mpr hc).symm (hPt ▸ ht),
      hPt,Nat.cast_pow]
    have hq : 0 < (qK K:ℝ) := qK_cast_pos
    rw [show (qK K:ℝ)^d=(qK K:ℝ)^(d-t)*(qK K:ℝ)^t by rw [←pow_add,Nat.sub_add_cancel ht]]
    field_simp
  rcases hpar with ho | he
  · exact (Part39x.odd_affine_projection hπm hi hπd ho hs hn c z (P∣·)).trans_eq (ap _)
  · exact (Part39q.prob_even_dilated_axis_le hπm hi hπd he hs c z (P∣·)).trans_eq (ap _)

omit [CharP K 2] in
private theorem prob_finset_union {ι : Type*} {n : ℕ} (U : Finset ι) (P : ι → K[X] → Prop)
    (M : ℝ) (hm : ∀ i ∈ U, probMonicDegK K n (P i) ≤ M) :
    probMonicDegK K n (fun F => ∃ i ∈ U, P i F) ≤ U.card*M := by
  classical
  let E (i) : Finset (MonicDegK K n) := univ.filter (fun x => P i x.1)
  have hs : univ.filter (fun x : MonicDegK K n => ∃ i ∈ U, P i x.1) ⊆ U.biUnion E := by
    intro x hx
    obtain ⟨i,hi,hp⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  rw [probMonicDegK_eq_div]
  have h := (card_le_card hs).trans card_biUnion_le
  calc _ ≤ (∑ i ∈ U, ((E i).card:ℝ))/(qK K:ℝ)^n :=
          div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
       _ = ∑ i ∈ U, (E i).card/(qK K:ℝ)^n := by rw [Finset.sum_div]
       _ ≤ ∑ _ ∈ U, M := by
          apply Finset.sum_le_sum
          intro i hi
          simpa only [probMonicDegK_eq_div,E] using hm i hi
       _ = _ := by simp

/-- Coincidence of two marked primes and a mark falling on the other row are
both included in this single event. No independence of the rows is needed. -/
theorem shared_raw_mark_le {n r d m t : ℕ} {π b c h : K[X]} (hπm : π.Monic)
    (hi : Irreducible π) (hπd : π.natDegree=r) (hpar : n+r=2*d+1 ∨ n+r=2*d)
    (hs : d+m=n) (hn : 0<n) (ht : 1 ≤ t) (hfit : t ≤ d)
    (hb : b≠0) (hbdeg : b.natDegree<t)
    (hΔ : c*axisD π (b*h)+b*axisD π (c*h) ≠ 0) :
    probMonicDegK K n (fun F => ∃ P ∈ monicIrredFinsetK K t,
      P∣b*axisD π F+axisD π (b*h) ∧ P∣c*axisD π F+axisD π (c*h)) ≤
      (((c*axisD π (b*h)+b*axisD π (c*h)).natDegree/t:ℕ):ℝ)*((qK K:ℝ)^t)⁻¹ := by
  classical
  let Δ := c*axisD π (b*h)+b*axisD π (c*h)
  let ps := (monicIrredFinsetK K t).filter (fun P => P∣Δ)
  have sub (F : K[X]) (u : ∃ P ∈ monicIrredFinsetK K t,
      P∣b*axisD π F+axisD π (b*h) ∧ P∣c*axisD π F+axisD π (c*h)) :
      ∃ P ∈ ps, P∣axisD π (b^2*F+b*h) := by
    obtain ⟨P,hP,hbF,hcF⟩ := u
    have det : Δ=c*(b*axisD π F+axisD π (b*h))+b*(c*axisD π F+axisD π (c*h)) := by
      dsimp [Δ]
      rw [show c*(b*axisD π F+axisD π (b*h))+b*(c*axisD π F+axisD π (c*h)) =
        c*axisD π (b*h)+b*axisD π (c*h)+(b*c*axisD π F+b*c*axisD π F) by ring,
        CharTwo.add_self_eq_zero,add_zero]
    exact ⟨P,mem_filter.mpr ⟨hP,det ▸ dvd_add (dvd_mul_of_dvd_right hbF _) (dvd_mul_of_dvd_right hcF _)⟩,
      by rwa [axisD_dil]⟩
  apply (probMonicDegK_mono sub).trans
  apply (prob_finset_union ps (fun P F => P∣axisD π (b^2*F+b*h)) _ (fun P hp => ?_)).trans
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_irred_dvd_le hΔ ht) (by positivity)
  · obtain ⟨hPm,hPi,hPt⟩ := mem_monicIrredFinsetK_iff.mp (mem_filter.mp hp).1
    exact projected_hit hπm hi hπd hpar hs hn hPm hPi hPt hfit (fun hd =>
      hbdeg.not_ge (hPt ▸ Polynomial.natDegree_le_of_dvd hd hb))

/-- The raw witness may be kept on the signed local cell provided there is no
shared target, no axis prime dividing a conductor, and no large squarefull part. -/
def badRows (π h : K[X]) (b c z : Fin 2 → K[X]) (T cut : ℕ) (F : K[X]) : Prop :=
  (∃ P ∈ monicIrredFinsetK K T, P∣b 0*axisD π F+axisD π (b 0*h) ∧
      P∣b 1*axisD π F+axisD π (b 1*h)) ∨
  ∃ i, cut < (sqfullPartK (rows π c z F i)).natDegree ∨ π ∣ rows π c z F i

omit [CharP K 2] in
private theorem prob_or_le {n : ℕ} (P Q : K[X] → Prop) :
    probMonicDegK K n (fun x => P x ∨ Q x) ≤ probMonicDegK K n P+probMonicDegK K n Q := by
  classical
  simp only [probMonicDegK_eq_div,←add_div,←Nat.cast_add,Finset.filter_or]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_union_le _ _) (by positivity)

theorem badRows_density {n r d m t cut : ℕ} {π h : K[X]} (b c z : Fin 2 → K[X])
    (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree=r)
    (hpar : n+r=2*d+1 ∨ n+r=2*d) (hs : d+m=n) (hn : 0<n) (hr : r ≤ d)
    (ht : 1 ≤ t) (hfit : t ≤ d) (hb : b 0 ≠ 0) (hbdeg : (b 0).natDegree<t)
    (hΔ : b 1*axisD π (b 0*h)+b 0*axisD π (b 1*h) ≠ 0) (hc : ∀ i, ¬π∣c i)
    {e : ℝ} (hSq : ∀ i, probMonicDegK K n (fun F => cut < (sqfullPartK (rows π c z F i)).natDegree) ≤ e) :
    probMonicDegK K n (badRows π h b c z t cut) ≤
      (((b 1*axisD π (b 0*h)+b 0*axisD π (b 1*h)).natDegree/t:ℕ):ℝ)*((qK K:ℝ)^t)⁻¹+
      2*(e+((qK K:ℝ)^r)⁻¹) := by
  unfold badRows
  refine (prob_or_le _ _).trans (add_le_add
    (shared_raw_mark_le hπm hπi hπd hpar hs hn ht hfit hb hbdeg hΔ) ?_)
  exact Part39c.tail_union_le (n:=n) (fun i F => cut < (sqfullPartK (rows π c z F i)).natDegree)
    (fun i F => π∣rows π c z F i) e _ hSq (fun i => projected_hit hπm hπi hπd hpar hs hn
      hπm hπi hπd hr (hc i))

private abbrev F₂ := ZMod 2
noncomputable local instance (n : ℕ) : Fintype (MonicDegK F₂ n) := fintypeMonicDegK F₂ n

/-- Actual unequal-degree uncentered witnesses restricted to an exceptional
set, measured on their original input box. -/
theorem raw_witness_weight_bad {A D : ℕ} (T : Fin 2 → ℕ) (ht : ∀ i, 1 ≤ T i)
    (π h : F₂[X]) (b : Fin 2 → F₂[X]) (E : F₂[X] → Prop) [DecidablePred E]
    (hn : ∀ a : MonicDegK F₂ A, E a.1 → ∀ i, b i*axisD π a.1+axisD π (b i*h) ≠ 0)
    (hd : ∀ a : MonicDegK F₂ A, E a.1 → ∀ i, (b i*axisD π a.1+axisD π (b i*h)).natDegree ≤ D) :
    wAvg (fun a : MonicDegK F₂ A =>
      (Part42j.primeWitness (T 0) π (b 0) h (axisD π a.1) *
       Part42j.primeWitness (T 1) π (b 1) h (axisD π a.1)) * (if E a.1 then 1 else 0)) ≤
      ((D/T 0:ℕ):ℝ)*((D/T 1:ℕ):ℝ)*probMonicDegK F₂ A E := by
  classical
  let Z (i : Fin 2) (a : MonicDegK F₂ A) := Part42j.primeWitness (T i) π (b i) h (axisD π a.1)
  have hz (a : MonicDegK F₂ A) (ha : E a.1) (i) : |Z i a| ≤ ((D/T i:ℕ):ℝ) := by
    dsimp only [Z]
    rw [Part42j.primeWitness,Finset.sum_coe_sort (monicIrredFinsetK F₂ (T i))
      (fun p => if p∣b i*axisD π a.1+axisD π (b i*h) then (1:ℝ) else 0),←Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.abs_cast]
    exact_mod_cast (card_irred_dvd_le (hn a ha i) (ht i)).trans (Nat.div_le_div_right (hd a ha i))
  have H := weighted_bad_le (fun a : MonicDegK F₂ A => E a.1) (fun a => Z 0 a*Z 1 a)
    (M:=((D/T 0:ℕ):ℝ)*((D/T 1:ℕ):ℝ)) (fun a ha => by
      rw [abs_mul];exact mul_le_mul (hz a ha 0) (hz a ha 1) (abs_nonneg _) (by positivity))
  have he (a : MonicDegK F₂ A) : Z 0 a*Z 1 a*(if E a.1 then (1:ℝ) else 0)=
    if E a.1 then Z 0 a*Z 1 a else 0 := by split <;> simp [*]
  change wAvg (fun a : MonicDegK F₂ A => Z 0 a*Z 1 a*_) ≤ _
  simp_rw [he]
  have hcard : (Fintype.card (MonicDegK F₂ A):ℝ)=(qK F₂:ℝ)^A := by rw [card_monicDegK,Nat.cast_pow]
  exact (le_abs_self _).trans (by simpa only [probMonicDegK_eq_div,hcard,mul_div_assoc] using H)

/-- The original Fourier row has degree d+B throughout the long box, in
both the lower-shift odd regime and the monic moving-target even regime. -/
theorem raw_row_degree {A B r d : ℕ} {π b h : K[X]} (hπ : π.Monic) (hr : π.natDegree=r)
    (hb : b.Monic) (hbd : b.natDegree=B)
    (hcase : (A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1))
    (a : MonicDegK K A) :
    (b*axisD π a.1+axisD π (b*h)).Monic ∧ (b*axisD π a.1+axisD π (b*h)).natDegree=d+B := by
  rw [←axisD_dil]
  rcases hcase with ⟨ho,hh⟩ | ⟨he,hm,hh⟩
  · have hbhu := Polynomial.natDegree_mul_le (p:=b) (q:=h)
    have sh := Part39x.odd_leading_shape hπ hr ho hb (z:=b*h) (by omega) a
    exact ⟨sh.1,hbd ▸ sh.2.1⟩
  · have heN : (b*h).natDegree=A+2*B+1 := by rw [natDegree_mul hb.ne_zero hm.ne_zero,hbd,hh];omega
    have heA : (b^2*a.1).natDegree=A+2*B := by
      rw [natDegree_mul (hb.pow 2).ne_zero a.2.1.ne_zero,hb.natDegree_pow,hbd,a.2.2]
      omega
    have hmon := Part32d.monic_add_shift_of_lt (hb.mul hm) heN (show (b^2*a.1).natDegree<A+2*B+1 by omega)
    rw [add_comm] at hmon
    have ht := axisD_monic_and_deg_of_odd_prod hπ hmon.1
      (show (π*(b^2*a.1+b*h)).natDegree=2*(d+B)+1 by
        rw [Polynomial.natDegree_mul hπ.ne_zero hmon.1.ne_zero,hr,hmon.2];omega)
    exact ⟨ht.1,ht.2.1⟩

/-- The total weighted loss from shared primes, axis divisibility and repeated
factors. The two mark degrees are independent, and all quantities are on the
original two Möbius rows and slope pair. -/
theorem weighted_badRows {A B r d m cut : ℕ} (T : Fin 2 → ℕ) (ht : ∀ i, 1 ≤ T i)
    (π h : F₂[X]) (b c z : Fin 2 → F₂[X]) (hπ : π.Monic) (hi : Irreducible π)
    (hπd : π.natDegree=r) (hs : d+m=A) (hn : 0<A) (hr : r ≤ d) (hfit : T 0 ≤ d)
    (hb : ∀ i, (b i).Monic) (hbd : ∀ i, (b i).natDegree=B) (hBT : B<T 0)
    (hcase : (A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1))
    (hΔ : b 1*axisD π (b 0*h)+b 0*axisD π (b 1*h) ≠ 0) (hc : ∀ i, ¬π∣c i)
    {e : ℝ} (hSq : ∀ i, probMonicDegK F₂ A (fun F => cut < (sqfullPartK (rows π c z F i)).natDegree) ≤ e) :
    wAvg (fun a : MonicDegK F₂ A =>
      (Part42j.primeWitness (T 0) π (b 0) h (axisD π a.1) *
       Part42j.primeWitness (T 1) π (b 1) h (axisD π a.1)) *
        (if badRows π h b c z (T 0) cut a.1 then 1 else 0)) ≤
      (((d+B)/T 0:ℕ):ℝ)*(((d+B)/T 1:ℕ):ℝ)*
      ((((b 1*axisD π (b 0*h)+b 0*axisD π (b 1*h)).natDegree/T 0:ℕ):ℝ)*((2:ℝ)^(T 0))⁻¹+
         2*(e+((2:ℝ)^r)⁻¹)) := by
  classical
  have hshape (i) (a : MonicDegK F₂ A) := raw_row_degree hπ hπd (hb i) (hbd i) hcase a
  apply (raw_witness_weight_bad T ht π h b (badRows π h b c z (T 0) cut)
    (fun a _ i => (hshape i a).1.ne_zero) (fun a _ i => (hshape i a).2.le)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp : A+r=2*d+1 ∨ A+r=2*d := hcase.imp And.left And.left
  have he := badRows_density b c z hπ hi hπd hp hs hn hr (ht 0) hfit
    (hb 0).ne_zero ((hbd 0).trans_lt hBT) hΔ hc hSq
  simpa only [show qK F₂=2 by decide,Nat.cast_ofNat] using he

end SuperPolyChar2.Part42m
