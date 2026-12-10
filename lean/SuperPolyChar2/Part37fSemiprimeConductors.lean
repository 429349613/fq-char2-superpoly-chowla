import SuperPolyChar2.Part39eLinearTypeII
import SuperPolyChar2.Part39jDilatedWitnessFibre
import SuperPolyChar2.Part39mLinearWitnessClosure
import SuperPolyChar2.Part37hFiniteFieldParameters
import SuperPolyChar2.Part37dSemiprimeTransfer

/-! # Pairwise collisions of marked semiprime conductors -/
namespace SuperPolyChar2.Part37f

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b1 Char2Chowla.Part27b2A Char2Chowla.Part27b2D
open SuperPolyChar2.Part32a SuperPolyChar2.Part32c SuperPolyChar2.Part32d
open SuperPolyChar2.Part33a SuperPolyChar2.Part34 SuperPolyChar2.Part39j
open SuperPolyChar2.Part39a SuperPolyChar2.Part39f SuperPolyChar2.Part39m
open Char2Chowla.Part29c1
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (MonicDegK L n) := fintypeMonicDegK L n

noncomputable local instance (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (degreeLT L n) := fintypeDegreeLTK L n

/-- The determinant prior to applying the twisted Frobenius row. -/
noncomputable def crossCore {L : ℕ} (c h : Fin L → K[X]) (i j : Fin L) : K[X] :=
  (c j)^2 * (c i*h i) + (c i)^2 * (c j*h j)

omit [Fintype K] [CharP K 2] in
theorem crossCore_symm {L : ℕ} (c h : Fin L → K[X]) (i j : Fin L) :
    crossCore c h j i = crossCore c h i j := add_comm _ _

theorem crossCore_image {L : ℕ} (c h : Fin L → K[X]) (i j : Fin L) (π : K[X]) :
    axisD π (crossCore c h i j) =
      c j * axisD π (c i*h i) + c i * axisD π (c j*h j) := by
  rw [crossCore,axisD_add,axisD_mul_sq,axisD_mul_sq]

/-- Distinct short primes cannot trade a shift of smaller degree. The same slope
can occur repeatedly with different shifts. -/
theorem crossCore_ne_zero {L B : ℕ} (c h : Fin L → K[X])
    (hc : ∀ i, c i ∈ monicIrredFinsetK K B) (h0 : ∀ i, h i ≠ 0)
    (hdeg : ∀ i, (h i).natDegree < B)
    (hrow : Function.Injective (fun i => (c i,h i))) {i j : Fin L} (hne : i ≠ j) :
    crossCore c h i j ≠ 0 := by
  have Hi := mem_monicIrredFinsetK_iff.mp (hc i)
  have Hj := mem_monicIrredFinsetK_iff.mp (hc j)
  have Hpi : Prime (c i) := UniqueFactorizationMonoid.irreducible_iff_prime.mp Hi.2.1
  have Hpj : Prime (c j) := UniqueFactorizationMonoid.irreducible_iff_prime.mp Hj.2.1
  rw [show crossCore c h i j = (c i * c j) * (c j*h i + c i*h j) by
    unfold crossCore; ring]
  apply mul_ne_zero (mul_ne_zero Hi.1.ne_zero Hj.1.ne_zero)
  intro hsum
  have he := add_eq_zero_iff_eq_polyK.mp hsum
  by_cases hcij : c i = c j
  · rw [hcij] at he
    exact hne (hrow (Prod.ext hcij (mul_left_cancel₀ Hj.1.ne_zero he)))
  · have hd : c i ∣ c j * h i := ⟨h j, he⟩
    have hi := (Hpi.dvd_or_dvd hd).resolve_left (fun heq => hcij
      (monic_prime_dvd_prime_eq Hi.1 Hj.1 Hpi Hpj heq))
    exact (not_lt_of_ge (Polynomial.natDegree_le_of_dvd hi (h0 i))) (Hi.2.2 ▸ hdeg i)

/-- Degree-`r` prime axes with all pair determinants nonzero. -/
noncomputable def coreAxes {L : ℕ} (r : ℕ) (core : Fin L → Fin L → K[X]) : Finset K[X] :=
  (monicIrredFinsetK K r).filter (fun π => ∀ i j, i ≠ j → axisD π (core i j) ≠ 0)

/-- At most one axis for each unordered pair can annihilate a nonzero input. -/
theorem card_coreAxes_ge {L r : ℕ} (core : Fin L → Fin L → K[X])
    (hsym : ∀ i j, core i j = core j i) (hcore : ∀ i j, i ≠ j → core i j ≠ 0) :
    Iq K r - L.choose 2 ≤ (coreAxes r core).card := by
  classical
  let Pset := monicIrredFinsetK K r
  let pairs := (univ : Finset (Fin L)).powersetCard 2
  let bad (s : Finset (Fin L)) := Pset.filter fun π =>
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ axisD π (core i j) = 0
  have hs (s : Finset (Fin L)) (hm : s ∈ pairs) : (bad s).card ≤ 1 := by
    obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hm).2
    have hz (π) (hp : π ∈ bad {u,v}) : axisD π (core u v) = 0 := by
      obtain ⟨i,hi,j,hj,hij,hh⟩ := (Finset.mem_filter.mp hp).2
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact False.elim (hij rfl)
      · exact hh
      · rwa [hsym] at hh
      · exact False.elim (hij rfl)
    apply Finset.card_le_one.mpr
    intro π hp τ ht
    have hπ := mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hp).1
    have hτ := mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp ht).1
    exact Part39.eq_axis_of_zero_rows (hcore u v huv) hπ.1 hπ.2.1 hτ.1 hτ.2.1
      (hz π hp) (hz τ ht)
  have hb : (pairs.biUnion bad).card ≤ L.choose 2 := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun s hm => hs s hm)).trans_eq ?_)
    simp [pairs]
  have hsub : Pset ⊆ coreAxes r core ∪ pairs.biUnion bad := by
    intro π hp
    by_cases H : ∀ i j, i ≠ j → axisD π (core i j) ≠ 0
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,H⟩)
    push Not at H
    obtain ⟨i,j,hij,H⟩ := H
    apply mem_union_right
    refine mem_biUnion.mpr ⟨{i,j}, Finset.mem_powersetCard.mpr ⟨subset_univ _, by simp [hij]⟩, ?_⟩
    exact mem_filter.mpr ⟨hp,i,by simp,j,by simp,hij,H⟩
  have hh := (card_le_card hsub).trans (card_union_le _ _)
  change Pset.card - L.choose 2 ≤ _
  omega

/-- Accept all degree-`r` prime axes except those on which at least one pair
of conductors has identically zero determinant. -/
noncomputable def goodAxes {L : ℕ} (r : ℕ) (c h : Fin L → K[X]) : Finset K[X] :=
  (monicIrredFinsetK K r).filter (fun π => ∀ i j, i ≠ j → axisD π (crossCore c h i j) ≠ 0)

/-- The loss in available axes is at most the number of unordered pairs. -/
theorem card_goodAxes_ge {L r : ℕ} (c h : Fin L → K[X])
    (hcore : ∀ i j, i ≠ j → crossCore c h i j ≠ 0) :
    Iq K r - L.choose 2 ≤ (goodAxes r c h).card :=
  card_coreAxes_ge _ (fun _ _ => crossCore_symm ..) hcore

/-- A prime in a row above the axis degree is coprime to its prime slope whenever
the shift is a nonzero polynomial of smaller degree than the slope. -/
theorem slope_unit_on_row {Q H π P F : K[X]} (hQm : Q.Monic) (hQi : Irreducible Q)
    (hπ : π ≠ 0) (hPm : P.Monic) (hPi : Irreducible P) (hdeg : π.natDegree < P.natDegree)
    (h0 : H ≠ 0) (hH : H.natDegree < Q.natDegree)
    (hd : P ∣ axisD π (Q^2*F+Q*H)) : ¬ P ∣ Q := by
  intro hPQ
  have hpr : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQi
  have heq := monic_prime_dvd_prime_eq hPm hQm
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi) hpr hPQ
  subst P
  rw [axisD_dil] at hd
  have hDQ := (dvd_add_right (dvd_mul_right Q _)).mp hd
  have hDQ' : Q ∣ axisD Q (π*H) := by
    simpa only [axisD, mul_left_comm π Q] using hDQ
  have hQH : Q ∣ π*H := by
    refine ⟨(axisE Q (π*H) /ₘ Q)^2 + X*(axisD Q (π*H) /ₘ Q)^2, ?_⟩
    simpa using axis_case2_factor hQm hQi hDQ' 0
  exact (hpr.dvd_or_dvd hQH).elim
    (fun h => (not_lt_of_ge (Polynomial.natDegree_le_of_dvd h hπ)) hdeg)
    (fun h => (not_lt_of_ge (Polynomial.natDegree_le_of_dvd h h0)) hH)

private theorem prob_fin_exists_le {L n : ℕ} (E : Fin L → K[X] → Prop) {b : ℝ}
    (hb : ∀ i, probMonicDegK K n (E i) ≤ b) :
    probMonicDegK K n (fun F => ∃ i, E i F) ≤ L*b := by
  have hz : probMonicDegK K n (fun _ => False) = 0 := by simp [probMonicDegK_eq_div]
  simpa only [or_false,add_zero] using Part39c.tail_union_le E (fun _ _ => False) b 0 hb
    (fun _ => hz.le)

/-- Determinant input for general dilated affine rows. -/
noncomputable def rowCore {L : ℕ} (c a : Fin L → K[X]) (i j : Fin L) : K[X] :=
  (c j)^2*a i + (c i)^2*a j

theorem rowCore_image {L : ℕ} (c a : Fin L → K[X]) (i j : Fin L) (π : K[X]) :
    axisD π (rowCore c a i j) = c j * axisD π (a i) + c i * axisD π (a j) := by
  rw [rowCore,axisD_add,axisD_mul_sq,axisD_mul_sq]

/-- Collision density for affine rows with a coprime large-prime conductor. -/
theorem dilated_commonPrime_le {L n r d m J : ℕ} (c a : Fin L → K[X]) {π : K[X]}
    (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree = r)
    (hodd : n+r=2*d+1) (hsplit : d+m=n) (hn : 0<n)
    (hreg : ∀ i j, i ≠ j → axisD π (rowCore c a i j) ≠ 0)
    (hsize : ∀ i j, i ≠ j → (axisD π (rowCore c a i j)).natDegree ≤ d)
    (hunit : ∀ i (F : MonicDegK K n) (P : K[X]), P.Monic → Irreducible P →
      J < P.natDegree → P ∣ rows π c a F.1 i → ¬ P ∣ c i) :
    probMonicDegK K n (commonPrime π c a J) ≤ (L:ℝ)^2*d*((qK K:ℝ)^J)⁻¹ := by
  classical
  let E (i j : Fin L) (F : K[X]) := i ≠ j ∧ ∃ P : K[X], P.Monic ∧
    Irreducible P ∧ J < P.natDegree ∧ P ∣ rows π c a F i ∧
    P ∣ rows π c a F j
  let bound := (d:ℝ)*((qK K:ℝ)^J)⁻¹
  have hb (i j : Fin L) : probMonicDegK K n (E i j) ≤ bound := by
    by_cases he : i = j
    · subst j
      simp only [E, ne_self_iff_false,false_and,probMonicDegK_eq_div,Finset.filter_false,
        Finset.card_empty,Nat.cast_zero,zero_div]
      dsimp only [bound]
      positivity
    let c' : Fin 2 → K[X] := ![c i,c j]
    let a' : Fin 2 → K[X] := ![a i,a j]
    have hsub : ∀ F, E i j F → commonPrime π c' a' J F := by
      rintro F ⟨_,P,hPm,hPi,hj,h₁,h₂⟩
      exact ⟨0,1,by decide,P,hPm,hPi,hj,h₁,h₂⟩
    have hi : ∀ (F : MonicDegK K n) (P : K[X]), P.Monic → Irreducible P →
        J < P.natDegree → P ∣ rows π c' a' F.1 0 → ¬ P ∣ c' 0 := hunit i
    exact (probMonicDegK_mono hsub).trans ((commonPrime_pair_le hπm hπi hπd hodd
      hsplit hn c' a' (rowCore_image c a i j π) (hreg i j he)
      (hsize i j he) hi).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hsize i j he) (by positivity)))
  calc
    _ ≤ probMonicDegK K n (fun F => ∃ i j, E i j F) := probMonicDegK_mono (by
      rintro F ⟨i,j,he,hs⟩; exact ⟨i,j,he,hs⟩)
    _ ≤ (L:ℝ)*((L:ℝ)*bound) := prob_fin_exists_le _ (fun i => prob_fin_exists_le (E i) (hb i))
    _ = _ := by dsimp [bound]; ring

/-- Any number of distinct rows, with one exceptional factor per shared irreducible.
The two-row estimate is applied after specializing to each pair. -/
theorem semiprime_commonPrime_le {L n r d m J B : ℕ} (c h : Fin L → K[X])
    (hc : ∀ i, c i ∈ monicIrredFinsetK K B) (h0 : ∀ i, h i ≠ 0)
    (hH : ∀ i, (h i).natDegree < B)
    {π : K[X]} (hp : π ∈ goodAxes r c h)
    (hodd : n+r=2*d+1) (hsplit : d+m=n) (hn : 0<n) (hr : r ≤ J)
    (hsize : ∀ i j, i ≠ j → (axisD π (crossCore c h i j)).natDegree ≤ d) :
    probMonicDegK K n (commonPrime π c (fun i => c i*h i) J) ≤
      (L:ℝ)^2*d*((qK K:ℝ)^J)⁻¹ := by
  have hπ := mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hp).1
  apply dilated_commonPrime_le c _ hπ.1 hπ.2.1 hπ.2.2 hodd hsplit hn
    (Finset.mem_filter.mp hp).2 hsize
  intro i F P hPm hPi hJ hd
  have hci := mem_monicIrredFinsetK_iff.mp (hc i)
  exact slope_unit_on_row hci.1 hci.2.1 hπ.1.ne_zero hPm hPi
    (hπ.2.2 ▸ hr.trans_lt hJ) (h0 i) (hci.2.2 ▸ hH i) hd

/-- A common positive degree bound for all the pair determinants. -/
theorem crossCore_natDegree {L B r : ℕ} (c h : Fin L → K[X]) (π : K[X])
    (hr : π.natDegree ≤ r) (hc : ∀ i, (c i).natDegree ≤ B)
    (hh : ∀ i, (h i).natDegree ≤ B) (i j : Fin L) :
    (axisD π (crossCore c h i j)).natDegree ≤ r+4*B := by
  apply axisD_natDegree_le hr
  apply Polynomial.natDegree_add_le _ _ |>.trans
  apply max_le <;>
    exact Polynomial.natDegree_mul_le.trans
      ((Nat.add_le_add Polynomial.natDegree_pow_le
        Polynomial.natDegree_mul_le).trans (by grind))

/-- Single-axis bound on the original product of Möbius functions of the
linear arguments, with its exceptional-prime term entirely explicit. -/
theorem weighted_semiprime_rows_le {L n r d m B H J D W y a e : ℕ}
    (b : DilatedBudget K L n r d m B H J D W y a e)
    (c h : Fin L → K[X]) (hc : ∀ i, c i ∈ monicIrredFinsetK K B)
    (h0 : ∀ i, h i ≠ 0) (hH : ∀ i, (h i).natDegree < B)
    {π : K[X]} (hp : π ∈ goodAxes r c h) (hsize : r+4*B ≤ d)
    (weight : (Fin L → K[X]) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ F : MonicDegK K n, |weight (rows π c (fun i => c i*h i) F.1)| ≤ M)
    (hmark : ∀ F : MonicDegK K n, weight (rows π c (fun i => c i*h i) F.1) ≠ 0 →
      ∀ i, ∃ P : K[X], P.Monic ∧ Irreducible P ∧ P ∣ rows π c (fun j => c j*h j) F.1 i ∧
        W < P.natDegree ∧ P.natDegree < y) :
    |wAvg (fun x : degreeLT K n => weight (rows π c (fun i => c i*h i) (monicOfDegLT n x).1) *
      ((∏ i, muK (c i*(monicOfDegLT n x).1+h i) : ℤ):ℝ))| ≤
      M*(dilAxisError K L d m B H J D a + (L:ℝ)^2*d*((qK K:ℝ)^J)⁻¹) := by
  have hπ := mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hp).1
  have hq (i) := mem_monicIrredFinsetK_iff.mp (hc i)
  have hB : 0 < B := by have := hH ⟨0,b.k_pos⟩; omega
  have hn : 0 < n := by have := b.split; have := b.m_large; omega
  have ha (i) : (c i*h i).natDegree ≤ 2*B := by
    have H := Polynomial.natDegree_mul_le (p:=c i) (q:=h i)
    have := (hq i).2.2; have := hH i; omega
  have hang (i) : (c i*h i).natDegree < n := by have := ha i; have := b.split; omega
  have hs (i) : (axisD π (c i*h i)).natDegree < d := by
    have := axisD_natDegree_le hπ.2.2.le (ha i); omega
  have hh := weighted_dilated_axis_le b π hπ.1 hπ.2.1 hπ.2.2 c (fun i => c i*h i)
    (fun i => (hq i).1) (fun i => (hq i).2.2.le) hang hs
    (fun _ i _ hPm hPi hJ hd => slope_unit_on_row (hq i).1 (hq i).2.1 hπ.1.ne_zero hPm hPi
      (hπ.2.2 ▸ b.r_le.trans_lt hJ) (h0 i) ((hq i).2.2 ▸ hH i) hd) weight M hM hw hmark
  have hcc := semiprime_commonPrime_le c h hc h0 hH hp b.odd b.split hn b.r_le
    (fun i j _ => (crossCore_natDegree c h π hπ.2.2.le (fun l => (hq l).2.2.le)
      (fun l => (hH l).le) i j).trans hsize)
  let s : ℝ := ((∏ i, muK (c i):ℤ):ℝ)
  have he (x : degreeLT K n) :
      ((∏ i, muK (c i*(monicOfDegLT n x).1+h i):ℤ):ℝ) =
      s * dilCorrIntegrandK c (fun i => c i*h i) n x := by
    dsimp only [s,dilCorrIntegrandK]
    rw [← Int.cast_mul, ← Finset.prod_mul_distrib]
    apply congrArg (fun z : ℤ => (z:ℝ))
    apply Finset.prod_congr rfl
    intro i _
    have hcop := (hq i).2.1.coprime_iff_not_dvd.mpr (fun hz =>
      (not_lt_of_ge (Polynomial.natDegree_le_of_dvd hz (h0 i))) ((hq i).2.2 ▸ hH i))
    simpa using (Part36a.mobius_frob_freeze_identity_Fq (R_b:=1) (S_b:=c i) (by simp)
      (hq i).2.1.squarefree hcop (monicOfDegLT n x).1).1
  unfold wAvg
  simp_rw [he,mul_left_comm _ s]
  rw [← Finset.mul_sum,mul_div_assoc,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_prod_muK_le_one c)).trans
    (hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hcc]) hM))

/-- The witness variance step, given pointwise row sizes and a weighted local estimate. -/
theorem dilated_full_mean_of_local {L n r d m B H J D W y a e : ℕ}
    (b : DilatedBudget K L n r d m B H J D W y a e)
    (c z : Fin L → K[X]) (hmon : ∀ i, (c i).Monic) (hcdeg : ∀ i, (c i).natDegree ≤ B)
    (hcore : ∀ i j, i ≠ j → rowCore c z i j ≠ 0)
    (hrows : ∀ π ∈ coreAxes r (rowCore c z), ∀ (F : MonicDegK K n) i,
      (rows π c z F.1 i).Monic ∧ (rows π c z F.1 i).natDegree ≤ d+B)
    (t : Fin L → ℕ) (ht : Function.Injective t) (hsep : ∀ i, 2*r < t i)
    (hmark : ∀ i, W < t i ∧ t i < y) (htot : ∑ i, t i ≤ m)
    (haxes : 1 < Iq K r - L.choose 2) (E : ℝ) (hE : 0≤E)
    (hweighted' : ∀ π ∈ coreAxes r (rowCore c z),
      |wAvg (fun x : degreeLT K n => conductorWeight t (rows π c z (monicOfDegLT n x).1) *
        dilCorrIntegrandK c z n x)| ≤ ((d+B:ℕ):ℝ)^L * E) :
    |wAvg (dilCorrIntegrandK c z n)| ≤ ((d+B:ℕ):ℝ)^L*(2*n:ℝ)^L*
      (E+1/Real.sqrt ((Iq K r-L.choose 2:ℕ):ℝ)) := by
  classical
  let Ax := ↥(coreAxes r (rowCore c z))
  have hcard : Iq K r-L.choose 2 ≤ Fintype.card Ax := by
    rw [Fintype.card_coe]
    exact card_coreAxes_ge _ (fun i j => add_comm ..) hcore
  let : Nontrivial Ax := Fintype.one_lt_card_iff_nontrivial.mp (haxes.trans_le hcard)
  let u := ((primeTuples K t).card : ℝ) / (qK K : ℝ)^(∑ i, t i)
  let M : ℝ := ((d+B:ℕ):ℝ)^L
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let Y (j : Ax) (x : degreeLT K n) := conductorWeight t
    (rows j.1 c z (monicOfDegLT n x).1)
  let f := dilCorrIntegrandK c z n
  have hroot (j : Ax) : j.1 ∈ monicIrredFinsetK K r := (mem_filter.mp j.2).1
  have hp (j : Ax) := mem_monicIrredFinsetK_iff.mp (hroot j)
  have hdeg (j : Ax) : j.1.natDegree+2*m ≤ n+1 := by
    rw [(hp j).2.2]; have := b.odd; have := b.split; omega
  have hslope (p) (H : p ∈ primeTuples K t) (i) : IsCoprime (p i) (c i) := by
    obtain ⟨_,hi,hd⟩ := primeTuple_spec H i
    apply hi.coprime_iff_not_dvd.mpr
    intro he
    have := Polynomial.natDegree_le_of_dvd he (hmon i).ne_zero
    have := (hmark i).1; have := b.dilCofactor; have := hcdeg i; omega
  have hunit (j l : Ax) (hne : j ≠ l) (P) (hP : P ∈ primeTuples K t) :=
    primeTuple_axis_unit hsep hP (hroot j) (hroot l) (fun he => hne (Subtype.ext he))
  have hmean (j : Ax) : wAvg (Y j) = u := by
    obtain ⟨l,hl⟩ := exists_ne j
    exact dilated_weight_mean t j.1 l.1 _ _ ht hslope (hunit j l hl.symm) htot (hdeg l)
  have hmix (j l : Ax) (hne : j ≠ l) : wAvg (fun x => Y j x * Y l x) = u^2 :=
    dilated_weight_mixed_mean t j.1 l.1 _ _ ht hslope (hunit l j hne.symm) htot (hdeg j) (hdeg l)
  have hw (j : Ax) (F : MonicDegK K n) :
      |conductorWeight t (rows j.1 c z F.1)| ≤ M := by
    exact abs_conductorWeight_le (d:=d+B) (fun i => (hrows j.1 j.2 F i).1)
      (fun i => (hrows j.1 j.2 F i).2)
  have hdiag (j : Ax) : wAvg (fun x => Y j x ^ 2) ≤ M^2 := by
    have hN : (0 : ℝ) < Fintype.card (degreeLT K n) := by exact_mod_cast Fintype.card_pos
    rw [wAvg, div_le_iff₀ hN]
    calc _ ≤ ∑ _x : degreeLT K n, M^2 := Finset.sum_le_sum fun x _ => by
              simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (Y j x)) (hw j (monicOfDegLT n x)) 2
         _ = _ := by simp [nsmul_eq_mul,mul_comm]
  have hweighted (j : Ax) : |wAvg (fun x => Y j x*f x)| ≤ M*E := hweighted' j.1 j.2
  have hlb := primeTuple_density_lb (K:=K) (t:=t) (n:=n) (fun i => by have := hsep i; omega)
    (fun i => by have := (hmark i).2; have := b.y_hi; have := b.split; omega)
  have hcpos : 0 < (primeTuples K t).card := by
    by_contra! hz
    rw [Nat.le_zero.mp hz,Nat.mul_zero] at hlb
    exact (Nat.not_le_of_gt (Nat.pow_pos qK_pos)) hlb
  have hcR : 0 < ((primeTuples K t).card : ℝ) := by exact_mod_cast hcpos
  have hu : 0 < u := div_pos hcR (pow_pos (qK_cast_pos (K:=K)) _)
  have hb := abs_mean_le_of_witness_moments Y f hu hmean hmix hdiag
    (abs_dilCorrIntegrandK_le_one c z n) hweighted
  rw [Real.sqrt_div (sq_nonneg M), Real.sqrt_sq hM, Real.sqrt_mul (by positivity),
    Real.sqrt_sq hu.le] at hb
  have hinv : M/u ≤ M*(2*n:ℝ)^L := by
    dsimp only [u]
    rw [div_div_eq_mul_div, div_le_iff₀ hcR, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlb) hM
  have haxisR : 1 / Real.sqrt (Fintype.card Ax:ℝ) ≤
      1 / Real.sqrt ((Iq K r-L.choose 2:ℕ):ℝ) := by
    apply one_div_le_one_div_of_le
    · apply Real.sqrt_pos.mpr; exact_mod_cast (by omega : 0<Iq K r-L.choose 2)
    · apply Real.sqrt_le_sqrt; exact_mod_cast hcard
  refine hb.trans ?_
  calc M*E/u + M/(Real.sqrt (Fintype.card Ax:ℝ)*u) =
      M/u*(E+1/Real.sqrt (Fintype.card Ax:ℝ)) := by ring
       _ ≤ _ := mul_le_mul hinv (by linarith only [haxisR]) (by positivity) (by positivity)

/-- Full-space dilated Möbius bound for arbitrary affine rows.  The reduced
slopes must be coprime to large row factors on the chosen axes. The determinant
input may contain arbitrarily many prime factors, subject to the degree budget. -/
theorem dilated_full_mean_le {L n r d m B H J D W y a e : ℕ}
    (b : DilatedBudget K L n r d m B H J D W y a e)
    (c z : Fin L → K[X]) (hmon : ∀ i, (c i).Monic) (hcdeg : ∀ i, (c i).natDegree ≤ B)
    (ha : ∀ i, (z i).natDegree < n)
    (hcore : ∀ i j, i ≠ j → rowCore c z i j ≠ 0)
    (hsmall : ∀ π ∈ coreAxes r (rowCore c z), ∀ i, (axisD π (z i)).natDegree < d)
    (hsize : ∀ π ∈ coreAxes r (rowCore c z), ∀ i j, i ≠ j →
      (axisD π (rowCore c z i j)).natDegree ≤ d)
    (hlarge : ∀ π ∈ coreAxes r (rowCore c z), ∀ i (F : MonicDegK K n) (P : K[X]),
      P.Monic → Irreducible P → J < P.natDegree → P ∣ rows π c z F.1 i → ¬ P ∣ c i)
    (t : Fin L → ℕ) (ht : Function.Injective t) (hsep : ∀ i, 2*r < t i)
    (hmark : ∀ i, W < t i ∧ t i < y) (htot : ∑ i, t i ≤ m)
    (haxes : 1 < Iq K r - L.choose 2) :
    |wAvg (dilCorrIntegrandK c z n)| ≤
      ((d+B:ℕ):ℝ)^L*(2*n:ℝ)^L*(dilAxisError K L d m B H J D a +
        (L:ℝ)^2*d*((qK K:ℝ)^J)⁻¹ + 1/Real.sqrt ((Iq K r-L.choose 2:ℕ):ℝ)) := by
  let E := dilAxisError K L d m B H J D a + (L:ℝ)^2*d*((qK K:ℝ)^J)⁻¹
  let M := ((d+B:ℕ):ℝ)^L
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hE : 0 ≤ E := by
    unfold E dilAxisError vdcPowConst vdcTailConst vdcWalshConst
    have := qK_cast_pos (K:=K); positivity
  have hp (π) (hπ : π ∈ coreAxes r (rowCore c z)) :=
    mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hπ).1
  have sh (π) (hπ : π ∈ coreAxes r (rowCore c z)) (F : MonicDegK K n) (i) :
      (rows π c z F.1 i).Monic ∧ (rows π c z F.1 i).natDegree ≤ d+B := by
    have hx := dil_axisD_monic_and_deg (hp π hπ).1 (hp π hπ).2.2 b.odd (hmon i) F.2.1 F.2.2 (ha i)
    exact ⟨hx.1,hx.2.1.le.trans (Nat.add_le_add_left (hcdeg i) d)⟩
  apply dilated_full_mean_of_local b c z hmon hcdeg hcore sh t ht hsep hmark htot haxes E hE
  intro π hπ
  have hn : 0 < n := by have := b.m_large; have := b.split; omega
  have cc := dilated_commonPrime_le c z (hp π hπ).1 (hp π hπ).2.1 (hp π hπ).2.2 b.odd b.split
    hn (mem_filter.mp hπ).2 (hsize π hπ) (hlarge π hπ)
  apply (weighted_dilated_axis_le b π (hp π hπ).1 (hp π hπ).2.1 (hp π hπ).2.2
    c z hmon hcdeg ha (hsmall π hπ) (fun F i => hlarge π hπ i F) (conductorWeight t) M hM ?_ ?_).trans
  · exact mul_le_mul_of_nonneg_left (by dsimp only [E]; linarith only [cc]) hM
  · intro F
    exact abs_conductorWeight_le (d:=d+B) (fun i => (sh π hπ F i).1) (fun i => (sh π hπ F i).2)
  · intro F hF i
    obtain ⟨P,hm,hi,hd,hpd⟩ := conductorWeight_has_marker hF i
    exact ⟨P,hm,hi,hd,hpd ▸ (hmark i).1,hpd ▸ (hmark i).2⟩

/-- Full-space estimate for different prime-slope/shift pairs. The lower bound
on axis count subtracts the actual number of unordered row pairs. -/
theorem semiprime_rows_full_mean_le {L n r d m B H J D W y a e : ℕ}
    (b : DilatedBudget K L n r d m B H J D W y a e)
    (c h : Fin L → K[X]) (hc : ∀ i, c i ∈ monicIrredFinsetK K B)
    (h0 : ∀ i, h i ≠ 0) (hH : ∀ i, (h i).natDegree < B)
    (hrow : Function.Injective (fun i => (c i,h i))) (hsize : r+4*B ≤ d)
    (t : Fin L → ℕ) (ht : Function.Injective t) (hsep : ∀ i, 2*r < t i)
    (hmark : ∀ i, W < t i ∧ t i < y) (htot : ∑ i, t i ≤ m)
    (haxes : 1 < Iq K r - L.choose 2) :
    |wAvg (fun x : degreeLT K n =>
      ((∏ i, muK (c i*(monicOfDegLT n x).1+h i):ℤ):ℝ))| ≤
      ((d+B:ℕ):ℝ)^L*(2*n:ℝ)^L*(dilAxisError K L d m B H J D a +
        (L:ℝ)^2*d*((qK K:ℝ)^J)⁻¹ + 1/Real.sqrt ((Iq K r-L.choose 2:ℕ):ℝ)) := by
  have hq (i) := mem_monicIrredFinsetK_iff.mp (hc i)
  have hB : 0 < B := by have := hH ⟨0,b.k_pos⟩; omega
  let z (i) := c i*h i
  have hz (i) : (z i).natDegree ≤ 2*B := by
    dsimp [z]
    have := Polynomial.natDegree_mul_le (p:=c i) (q:=h i)
    have := (hq i).2.2; have := hH i; omega
  have ha (i) : (z i).natDegree < n := by have := hz i; have := b.split; omega
  have hs (π) (hp : π ∈ coreAxes r (rowCore c z)) (i) : (axisD π (z i)).natDegree < d := by
    have hπ := mem_monicIrredFinsetK_iff.mp (mem_filter.mp hp).1
    have := axisD_natDegree_le hπ.2.2.le (hz i); omega
  have hsz (π) (hp : π ∈ coreAxes r (rowCore c z)) (i j : Fin L) (_ : i ≠ j) :
      (axisD π (rowCore c z i j)).natDegree ≤ d := by
    have hπ := mem_monicIrredFinsetK_iff.mp (mem_filter.mp hp).1
    exact (crossCore_natDegree c h _ hπ.2.2.le (fun l => (hq l).2.2.le) (fun l => (hH l).le) i j).trans hsize
  have hglobal := dilated_full_mean_le b c z (fun i => (hq i).1) (fun i => (hq i).2.2.le)
    ha (fun _ _ hn => crossCore_ne_zero c h hc h0 hH hrow hn) hs hsz
    (fun π hp i F P hPm hPi hJ hd => by
      have hπ := mem_monicIrredFinsetK_iff.mp (mem_filter.mp hp).1
      exact slope_unit_on_row (hq i).1 (hq i).2.1 hπ.1.ne_zero hPm hPi (hπ.2.2 ▸ b.r_le.trans_lt hJ)
        (h0 i) ((hq i).2.2 ▸ hH i) hd) t ht hsep hmark htot haxes
  let s : ℝ := ((∏ i, muK (c i):ℤ):ℝ)
  have he (x : degreeLT K n) :
      ((∏ i, muK (c i*(monicOfDegLT n x).1+h i):ℤ):ℝ) = s * dilCorrIntegrandK c z n x := by
    dsimp only [s,z,dilCorrIntegrandK]
    rw [← Int.cast_mul, ← Finset.prod_mul_distrib]
    apply congrArg (fun a : ℤ => (a:ℝ))
    apply Finset.prod_congr rfl
    intro i _
    have hcop := (hq i).2.1.coprime_iff_not_dvd.mpr (fun hz =>
      (not_lt_of_ge (Polynomial.natDegree_le_of_dvd hz (h0 i))) ((hq i).2.2 ▸ hH i))
    simpa using (Part36a.mobius_frob_freeze_identity_Fq (R_b:=1) (S_b:=c i) (by simp)
      (hq i).2.1.squarefree hcop (monicOfDegLT n x).1).1
  unfold wAvg at hglobal ⊢
  simp_rw [he]
  rw [← Finset.mul_sum,mul_div_assoc,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_prod_muK_le_one c)).trans hglobal

omit [Fintype K] [CharP K 2] in
theorem semiprime_pair_products {k n : ℕ} (g : K[X] → ℤ) (q v : K[X]) (h : Fin k → K[X])
    (hv : q ≠ v) :
    ∃ c h' : Fin (2*k) → K[X],
      (∀ i, c i = q ∨ c i = v) ∧ (∀ i, ∃ j, h' i = h j) ∧
      (Function.Injective h → Function.Injective fun i => (c i,h' i)) ∧
      (∀ F : MonicDegK K n, (∏ i, g (c i*F.1+h' i) : ℤ) =
          ∏ j, g (F.1*q+h j) * g (F.1*v+h j)) := by
  let e : Fin (2*k) ≃ Fin 2 × Fin k := finProdFinEquiv.symm
  let Q : Fin 2 → K[X] := ![q,v]
  have Qinj : Function.Injective Q := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Q]
  refine ⟨fun i => Q (e i).1, fun i => h (e i).2, ?_, fun i => ⟨_,rfl⟩, ?_, ?_⟩
  · intro i
    have hQ (l : Fin 2) : Q l = q ∨ Q l = v := by fin_cases l <;> simp [Q]
    exact hQ _
  · intro hinj i j heq
    apply e.injective
    exact Prod.ext (Qinj (congrArg Prod.fst heq)) (hinj (congrArg Prod.snd heq))
  · intro F
    rw [show (∏ i, g (Q (e i).1*F.1+h (e i).2)) =
        ∏ z : Fin 2 × Fin k, g (Q z.1*F.1+h z.2) from
      Fintype.prod_equiv e _ _ (fun _ => rfl), Fintype.prod_prod_type, Fin.prod_univ_two,
      Finset.prod_mul_distrib]
    simp [Q,mul_comm q F.1,mul_comm v F.1]

/-- Finite (k)-point semiprime estimate. All arithmetic uniformity conditions
for the two rows attached to each shift follow from their prime degrees. -/
theorem shifted_semiprime_finite {k A B r d m H J D W y a e : ℕ}
    (b : DilatedBudget K (2*k) A r d m B H J D W y a e)
    (h : Fin k → K[X]) (hinj : Function.Injective h) (h0 : ∀ i, h i ≠ 0)
    (hH : ∀ i, (h i).natDegree < B) (hA : 1 ≤ A) (hB : 1 ≤ B) (hsize : r+4*B ≤ d)
    (t : Fin (2*k) → ℕ) (ht : Function.Injective t) (hsep : ∀ i, 2*r < t i)
    (hmark : ∀ i, W < t i ∧ t i < y) (htot : ∑ i, t i ≤ m)
    (haxes : 1 < Iq K r - (2*k).choose 2) :
    |(∑ p ∈ monicIrredFinsetK K A, ∑ q ∈ monicIrredFinsetK K B,
      ∏ i, (muK (p*q+h i):ℝ)) / ((Iq K A:ℝ)*(Iq K B:ℝ))| ≤
      Real.sqrt (2*(A:ℝ)*(2*(B:ℝ)/(qK K:ℝ)^B +
        ((d+B:ℕ):ℝ)^(2*k)*(2*A:ℝ)^(2*k)*(dilAxisError K (2*k) d m B H J D a +
        ((2*k:ℕ):ℝ)^2*d*((qK K:ℝ)^J)⁻¹ + 1/Real.sqrt ((Iq K r-(2*k).choose 2:ℕ):ℝ)))) := by
  classical
  have herr : 0 ≤ dilAxisError K (2*k) d m B H J D a := by
    unfold dilAxisError vdcPowConst vdcTailConst vdcWalshConst
    have := qK_cast_pos (K:=K); positivity
  apply Part37d.semiprime_shift_product_transfer hA hB _ (by rfl) h muK abs_muK_le_one (by positivity)
  intro q hq v hv hqv
  obtain ⟨c,s,hc,hs,hrow,hprod⟩ := semiprime_pair_products (n:=A) muK q v h hqv
  have hcs (i) : c i ∈ monicIrredFinsetK K B :=
    (hc i).elim (fun he => he ▸ hq) (fun he => he ▸ hv)
  have hns (i) : s i ≠ 0 := by obtain ⟨j,hh⟩ := hs i; rw [hh]; exact h0 j
  have hds (i) : (s i).natDegree < B := by obtain ⟨j,hh⟩ := hs i; rw [hh]; exact hH j
  have hx := semiprime_rows_full_mean_le b c s hcs hns hds (hrow hinj) hsize t ht hsep hmark htot haxes
  convert hx using 3
  unfold wAvg
  rw [card_degreeLTK, Nat.cast_pow]
  congr 1
  symm
  apply Fintype.sum_equiv (monicOfDegLT (K:=K) A)
  intro x
  rw [hprod, Int.cast_prod]

/-- Removing a fixed number of exceptional axes costs at most a factor of two
in the inverse square root once the degree is large. -/
theorem trimmed_iq_sqrt {r s : ℕ} (hr : 2*s+10 ≤ r) :
    1 < Iq K r - s ∧ 1/Real.sqrt ((Iq K r - s:ℕ):ℝ) ≤
      2*Real.exp (-(Real.log 2/8)*r) := by
  have hpow (j : ℕ) (hj : 10 ≤ j) : 2*j*j ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_right 2 ih, Nat.zero_le ((j-3)^2)]
  have hq : 2 ≤ qK K := two_le_qK
  have hc := Iq_lower_bound (K:=K) (show 1 ≤ r by omega)
  have hbig : r ≤ Iq K r := Nat.le_of_mul_le_mul_left
    ((hpow r (by omega)).trans ((Nat.pow_le_pow_left hq r).trans (by simpa only [Nat.mul_assoc] using hc))) (by omega : 0<2*r)
  have htrim : 1 < Iq K r - s := by omega
  have hiq := Part39g.iq_sqrt_error (K:=K) (r:=r) (by omega) (by omega)
  have hI : (Iq K r:ℝ) ≤ 4*((Iq K r - s:ℕ):ℝ) := by
    exact_mod_cast (show Iq K r ≤ 4*(Iq K r - s) by omega)
  have hsqrt := Real.sqrt_le_sqrt hI
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4)] at hsqrt
  norm_num at hsqrt
  refine ⟨htrim, le_trans ?_ (mul_le_mul_of_nonneg_left hiq.2 (by norm_num : (0:ℝ)≤2))⟩
  have h1 : 0 < Real.sqrt ((Iq K r - s:ℕ):ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<Iq K r-s by omega))
  have h2 : 0 < Real.sqrt (Iq K r:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<Iq K r by omega))
  rw [← mul_div_assoc, mul_one,div_le_div_iff₀ h1 h2,one_mul]
  exact hsqrt

open Filter Part39d Part39l
open scoped Topology

theorem row_error_envelope (L σ : ℕ) (c C : ℝ) (hc : 0<c) (hC : 0<C) :
    ∃ v : ℝ, 0<v ∧ ∀ᶠ A : ℕ in atTop, ∀ r d B : ℕ, 2*L.choose 2+10 ≤ r →
      Real.sqrt A ≤ (2000*((σ:ℝ)+1))*r → d ≤ A → B ≤ A →
      ∀ err : ℝ, 0≤err → err ≤ C*Real.exp (-c*Real.sqrt A) →
      ((d+B:ℕ):ℝ)^L*(2*A:ℝ)^L*(err+(L:ℝ)^2*d*((qK K:ℝ)^(4*r))⁻¹+
        1/Real.sqrt ((Iq K r-L.choose 2:ℕ):ℝ)) ≤ Real.exp (-v*Real.sqrt A) := by
  let Z := 2000*((σ:ℝ)+1)
  have hZ : 0<Z := by dsimp [Z]; positivity
  let v := min c (Real.log 2/(8*Z))
  have hv : 0<v := lt_min hc (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt ((2:ℝ)^(2*L)*(C+(L:ℝ)^2+2))
  refine ⟨v/2, by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1,absorb_polynomial (P:=2*L+2) hv]
    with A hAN hA hpoly
  intro r d B hr hscale hdA hBA' err herrpos he
  have hq : (2:ℝ) ≤ qK K := by exact_mod_cast two_le_qK (K:=K)
  have hrec := (trimmed_iq_sqrt (K:=K) hr).2
  let X := Real.exp (-v*Real.sqrt A)
  have hX : 0 < X := Real.exp_pos _
  have hs : 0 ≤ Real.sqrt (A:ℝ) := Real.sqrt_nonneg _
  have hA1 : (1:ℝ) ≤ A := by exact_mod_cast hA
  have hv1 : v ≤ c := min_le_left .. 
  have hv2 : v ≤ Real.log 2/(8*Z) := min_le_right .. 
  have hscale' : Real.sqrt A ≤ Z*(r:ℝ) := hscale
  have hvZ := (le_div_iff₀ (by positivity : 0<8*Z)).mp hv2
  have hrlog : v*Real.sqrt A ≤ (Real.log 2/8)*r := by
    calc _ ≤ v*(Z*r) := mul_le_mul_of_nonneg_left hscale' hv.le
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hvZ (Nat.cast_nonneg r)]
  have hrecX : 1/Real.sqrt ((Iq K r - L.choose 2:ℕ):ℝ) ≤ 2*X :=
    hrec.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hrlog])) (by norm_num))
  have herr := he.trans (mul_le_mul_of_nonneg_left
    (show Real.exp (-c*Real.sqrt A) ≤ X from Real.exp_le_exp.mpr
      (by nlinarith only [mul_le_mul_of_nonneg_right hv1 hs])) hC.le)
  have hdec : ((2:ℝ)^(4*r))⁻¹ ≤ X := by
    rw [← zpow_natCast, ← zpow_neg, ← Real.rpow_intCast,
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith only [hrlog, mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) (Nat.cast_nonneg r)]
  have hdR : (d:ℝ) ≤ A := by exact_mod_cast hdA
  have hpref : ((d+B:ℕ):ℝ) ≤ 2*(A:ℝ) := by exact_mod_cast (show d+B ≤ 2*A by omega)
  have hdecQ : ((qK K:ℝ)^(4*r))⁻¹ ≤ X :=
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hq (4*r))).trans hdec
  have hcol : (L:ℝ)^2*d*((qK K:ℝ)^(4*r))⁻¹ ≤ (L:ℝ)^2*A*X :=
    mul_le_mul (mul_le_mul_of_nonneg_left hdR (sq_nonneg _)) hdecQ (by positivity) (by positivity)
  have htoterr : err +
      (L:ℝ)^2*d*((qK K:ℝ)^(4*r))⁻¹ + 1/Real.sqrt ((Iq K r-L.choose 2:ℕ):ℝ) ≤
        (C+(L:ℝ)^2+2)*A*X := by
    refine (add_le_add (add_le_add herr hcol) hrecX).trans ?_
    have hhA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA1 (by linarith : 0≤C+2)) hX.le
    linarith only [hhA]
  have hcoeff : (2:ℝ)^(2*L)*(C+(L:ℝ)^2+2) ≤ A :=
    hN.le.trans (by exact_mod_cast hAN)
  calc _ ≤ (2*(A:ℝ))^L*(2*A)^L*((C+(L:ℝ)^2+2)*A*X) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hpref L) (by positivity))
            htoterr (by positivity) (by positivity)
       _ = ((2:ℝ)^(2*L)*(C+(L:ℝ)^2+2))*((A:ℝ)^(2*L)*A*X) := by
              rw [mul_pow,show 2*L = L+L by omega]; simp only [pow_add]; ring
       _ ≤ (A:ℝ)*((A:ℝ)^(2*L)*A*X) :=
              mul_le_mul_of_nonneg_right hcoeff (by positivity)
       _ = (A:ℝ)^(2*L+2)*X := by rw [pow_add]; ring
       _ ≤ _ := hpoly

private theorem semiprime_from_certificate
    (k σ : ℕ) (t : ℕ → Fin (2*k) → ℕ) (smooth : ℕ → ℕ)
    (c C : ℝ) (hc : 0<c) (hC : 0<C)
    (H : ∀ R : ℕ, ∀ᶠ A : ℕ in atTop,
      let r := witnessRadius σ A
      let d := (A+r)/2
      let m := A-d
      R ≤ r ∧ Real.sqrt A ≤ (2000*((σ:ℝ)+1))*r ∧ ∃ a : ℕ,
        ∀ B : ℕ, B ≤ A/(10000*(σ+1)) →
        Function.Injective (t A) ∧
        (∀ i, 2*r < t A i ∧ 5*r+B < t A i ∧ t A i < m/3) ∧
        (∑ i, t A i) ≤ m ∧ r+4*B ≤ d ∧
        DilatedBudget K (2*k) A r d m B (16*r) (4*r) (smooth r) (5*r+B)
          (m/3) a (vdcExpThreshold (4*(2*k)) a) ∧
        dilAxisError K (2*k) d m B (16*r) (4*r) (smooth r) a ≤ C*Real.exp (-c*Real.sqrt A)) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B →
      B ≤ A/(10000*(σ+1)) → ∀ h : Fin k → K[X], Function.Injective h →
      (∀ i, h i ≠ 0) → (∀ i, (h i).natDegree < B) →
      |(∑ p ∈ monicIrredFinsetK K A, ∑ q ∈ monicIrredFinsetK K B,
        ∏ i, (muK (p*q+h i):ℝ)) / ((Iq K A:ℝ)*(Iq K B:ℝ))| ≤
        Real.sqrt (2*(A:ℝ)*(2*(B:ℝ)/(qK K:ℝ)^B + Real.exp (-v*Real.sqrt A))) := by
  classical
  let L := 2*k
  obtain ⟨v,hv,henv⟩ := row_error_envelope (K:=K) L σ c C hc hC
  refine ⟨v,hv,?_⟩
  filter_upwards [H (2*L.choose 2+10),henv,eventually_ge_atTop 1] with A hcert henv hA
  intro B hB hBA h hinj h0 hH
  let r := witnessRadius σ A
  let d := (A+r)/2
  let m := A-d
  obtain ⟨hr,hscale,a,hcert⟩ := hcert
  obtain ⟨ht,hsep,htot,hsize,b,he⟩ := hcert B hBA
  have hax := (trimmed_iq_sqrt (K:=K) hr).1
  have hh := shifted_semiprime_finite b h hinj h0 hH hA hB hsize _ ht (fun i => (hsep i).1)
    (fun i => (hsep i).2) htot hax
  refine hh.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) ?_) (by positivity)))
  have hdA : d≤A := by have HS := b.split; change d+m=A at HS; omega
  apply henv r d B hr hscale hdA (hBA.trans (Nat.div_le_self ..)) _ _ he
  unfold dilAxisError vdcPowConst vdcTailConst vdcWalshConst
  have := qK_cast_pos (K:=K); positivity

/-- Uniform k-point semiprime cancellation throughout a positive linear bandwidth,
with explicit diagonal loss at short degrees. -/
theorem shifted_semiprime_linear_Fq (k : ℕ) (hk : 1 ≤ k) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B →
      B ≤ A/(10000*(Part37h.effectiveRows K (2*k)+1)) →
      ∀ h : Fin k → K[X], Function.Injective h → (∀ i, h i ≠ 0) →
      (∀ i, (h i).natDegree < B) →
      |(∑ p ∈ monicIrredFinsetK K A, ∑ q ∈ monicIrredFinsetK K B,
        ∏ i, (muK (p*q+h i):ℝ)) / ((Iq K A:ℝ)*(Iq K B:ℝ))| ≤
        Real.sqrt (2*(A:ℝ)*(2*(B:ℝ)/(qK K:ℝ)^B + Real.exp (-v*Real.sqrt A))) := by
  obtain ⟨c,hc,C,hC,H⟩ := Part37h.finite_field_linear_certificate (K:=K) (2*k) (by omega)
  exact semiprime_from_certificate k (Part37h.effectiveRows K (2*k))
    (Part37h.fieldMarker (K:=K) (k:=2*k)) (fun r => 128*(qK K+1)*r^2) c C hc hC H

/-- Uniform cancellation for primitive affine conductor rows. Their additive
terms may have double the slope degree allowance. -/
theorem dilated_rows_linear_Fq (L : ℕ) (hL : 1 ≤ L) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ n : ℕ in atTop,
    let σ := Part37h.effectiveRows K L
    let r := witnessRadius σ n
    ∀ S : ℕ, 1 ≤ S → S ≤ n/(10000*(σ+1)) → ∀ c z : Fin L → K[X],
      (∀ i, (c i).Monic) → (∀ i, (c i).natDegree ≤ S) →
      (∀ i, (z i).natDegree ≤ 2*S) → (∀ i j, i ≠ j → rowCore c z i j ≠ 0) →
      (∀ π ∈ monicIrredFinsetK K r, ∀ i (F : MonicDegK K n) (P : K[X]),
        P.Monic → Irreducible P → 4*r < P.natDegree → P ∣ rows π c z F.1 i → ¬ P ∣ c i) →
      |wAvg (dilCorrIntegrandK c z n)| ≤ Real.exp (-v*Real.sqrt n) := by
  classical
  let σ := Part37h.effectiveRows K L
  obtain ⟨b,hb,C,hC,H⟩ := Part37h.finite_field_linear_certificate (K:=K) L hL
  obtain ⟨v,hv,henv⟩ := row_error_envelope (K:=K) L σ b C hb hC
  refine ⟨v,hv,?_⟩
  filter_upwards [H (2*L.choose 2+10),henv] with n hcert henv
  intro _ _ S hS hSn c z hmon hc hz hcore hlarge
  let r := witnessRadius σ n
  let d := (n+r)/2
  let m := n-d
  obtain ⟨hr,hsqrt,a,hs⟩ := hcert
  obtain ⟨hinj,hmk,hsum,hsize,bud,herr⟩ := hs S hSn
  change r+4*S ≤ d at hsize
  have hd : d≤n := by have HH := bud.split; change d+m=n at HH; omega
  have han (i) : (z i).natDegree < n := by have := hz i; omega
  have hsmall (π) (hp : π ∈ coreAxes r (rowCore c z)) (i) : (axisD π (z i)).natDegree < d := by
    have hπ := mem_monicIrredFinsetK_iff.mp (mem_filter.mp hp).1
    have := axisD_natDegree_le hπ.2.2.le (hz i); omega
  have hsz (π) (hp : π ∈ coreAxes r (rowCore c z)) (i j : Fin L) (_ : i ≠ j) :
      (axisD π (rowCore c z i j)).natDegree ≤ d := by
    have hπ := mem_monicIrredFinsetK_iff.mp (mem_filter.mp hp).1
    apply (axisD_natDegree_le hπ.2.2.le _).trans hsize
    apply Polynomial.natDegree_add_le _ _ |>.trans
    apply max_le <;>
      exact Polynomial.natDegree_mul_le.trans
        ((Nat.add_le_add (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (hc _)))
          (hz _)).trans (by omega))
  have hax := (trimmed_iq_sqrt (K:=K) hr).1
  have hraw := dilated_full_mean_le bud c z hmon hc han hcore hsmall hsz
    (fun π hp => hlarge π (mem_filter.mp hp).1) _ hinj (fun i => (hmk i).1)
    (fun i => (hmk i).2) hsum hax
  refine hraw.trans (henv r d S hr hsqrt hd (hSn.trans (Nat.div_le_self ..)) _ ?_ herr)
  unfold dilAxisError vdcPowConst vdcTailConst vdcWalshConst
  have := qK_cast_pos (K:=K); positivity

/-- Optimized bandwidth over the field of two elements. -/
theorem shifted_semiprime_linear_F2 (k : ℕ) (hk : 1 ≤ k) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B →
      B ≤ A/(10000*(2*k+1)) → ∀ h : Fin k → (ZMod 2)[X], Function.Injective h →
      (∀ i, h i ≠ 0) → (∀ i, (h i).natDegree < B) →
      |(∑ p ∈ monicIrredFinsetK (ZMod 2) A, ∑ q ∈ monicIrredFinsetK (ZMod 2) B,
        ∏ i, (muK (p*q+h i):ℝ)) / ((Iq (ZMod 2) A:ℝ)*(Iq (ZMod 2) B:ℝ))| ≤
        Real.sqrt (2*(A:ℝ)*(2*(B:ℝ)/(2:ℝ)^B + Real.exp (-v*Real.sqrt A))) := by
  obtain ⟨c,hc,C,hC,H⟩ := linear_tuple_certificate (2*k) (by omega)
  have hh := semiprime_from_certificate (K:=ZMod 2) k (2*k) (tupleMarker (k:=2*k))
    (fun r => 128*r^2) c C hc hC H
  simpa only [show qK (ZMod 2) = 2 by decide, Nat.cast_ofNat] using hh

private theorem semiprime_diagonal_decay (q : ℕ) (hq : 1≤q) {v : ℝ} (hv : 0<v) :
    ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, A^3≤q^B → B≤A →
      Real.sqrt (2*(A:ℝ)*(2*(B:ℝ)/(q:ℝ)^B + Real.exp (-v*Real.sqrt A))) ≤
        3/Real.sqrt (A:ℝ) := by
  filter_upwards [absorb_polynomial (P:=2) hv,eventually_ge_atTop 1] with A hpoly hA
  intro B hpow hb
  have hqpos : (0:ℝ) < q := by exact_mod_cast (show 0<q by omega)
  have ha : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hBA : (B:ℝ) ≤ A := by exact_mod_cast hb
  have hp : (A:ℝ)^3 ≤ (q:ℝ)^B := by exact_mod_cast hpow
  have hx : (A:ℝ)^2 * Real.exp (-v*Real.sqrt A) ≤ 1 :=
    hpoly.trans (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hv.le (Real.sqrt_nonneg (A:ℝ))]))
  have he : Real.exp (-v*Real.sqrt A) ≤ 1/(A:ℝ)^2 :=
    (le_div_iff₀ (pow_pos ha _)).mpr (by linarith only [hx])
  have hq : 2*(B:ℝ)/(q:ℝ)^B ≤ 2/(A:ℝ)^2 := by
    rw [div_le_div_iff₀ (by positivity) (pow_pos ha _)]
    have hh := mul_le_mul_of_nonneg_right hBA (sq_nonneg (A:ℝ))
    nlinarith only [hh,hp]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  rw [div_pow, Real.sq_sqrt ha.le, le_div_iff₀ ha]
  have hbound := add_le_add hq he
  have hh := mul_le_mul_of_nonneg_right hbound (sq_nonneg (A:ℝ))
  rw [show (2/(A:ℝ)^2 + 1/A^2)*A^2 = 3 by field_simp; norm_num] at hh
  nlinarith only [hh]

/-- Cancellation throughout the full logarithmic-to-linear range. -/
theorem shifted_semiprime_linear_decay_Fq (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → A^3 ≤ qK K^B →
      B ≤ A/(10000*(Part37h.effectiveRows K (2*k)+1)) → ∀ h : Fin k → K[X], Function.Injective h →
      (∀ i, h i ≠ 0) → (∀ i, (h i).natDegree < B) →
      |(∑ p ∈ monicIrredFinsetK K A, ∑ q ∈ monicIrredFinsetK K B,
        ∏ i, (muK (p*q+h i):ℝ)) / ((Iq K A:ℝ)*(Iq K B:ℝ))| ≤
        3 / Real.sqrt (A:ℝ) := by
  obtain ⟨v,hv,H⟩ := shifted_semiprime_linear_Fq (K:=K) k hk
  filter_upwards [H,semiprime_diagonal_decay (qK K) (by have := two_le_qK (K:=K); omega) hv]
    with A hA hdiag
  intro B hB hq hb h hinj h0 hd
  exact (hA B hB hb h hinj h0 hd).trans (hdiag B hq (hb.trans (Nat.div_le_self ..)))

/-- Cancellation throughout the full logarithmic-to-linear range. -/
theorem shifted_semiprime_linear_decay_F2 (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → A^3 ≤ 2^B →
      B ≤ A/(10000*(2*k+1)) → ∀ h : Fin k → (ZMod 2)[X], Function.Injective h →
      (∀ i, h i ≠ 0) → (∀ i, (h i).natDegree < B) →
      |(∑ p ∈ monicIrredFinsetK (ZMod 2) A, ∑ q ∈ monicIrredFinsetK (ZMod 2) B,
        ∏ i, (muK (p*q+h i):ℝ)) / ((Iq (ZMod 2) A:ℝ)*(Iq (ZMod 2) B:ℝ))| ≤
        3 / Real.sqrt (A:ℝ) := by
  obtain ⟨v,hv,H⟩ := shifted_semiprime_linear_F2 k hk
  filter_upwards [H,semiprime_diagonal_decay 2 (by decide) hv] with A hA hdiag
  intro B hB hq hb h hinj h0 hd
  exact (hA B hB hb h hinj h0 hd).trans (by
    simpa using hdiag B hq (hb.trans (Nat.div_le_self ..)))

end SuperPolyChar2.Part37f
