import SuperPolyChar2.Part37fSemiprimeConductors

/-! # Odd-axis cancellation with arbitrary lower-order affine terms -/
namespace SuperPolyChar2.Part39x

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b1 Char2Chowla.Part27b2A Char2Chowla.Part27b2D Char2Chowla.Part29c1
open SuperPolyChar2.Part32a SuperPolyChar2.Part32c SuperPolyChar2.Part32d SuperPolyChar2.Part33a
open SuperPolyChar2.Part34 SuperPolyChar2.Part37f SuperPolyChar2.Part37h
open SuperPolyChar2.Part39a SuperPolyChar2.Part39c SuperPolyChar2.Part39d
open SuperPolyChar2.Part39f SuperPolyChar2.Part39j
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance part39xOddLeadingRowsInst1 (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (MonicDegK L n) := fintypeMonicDegK L n

noncomputable local instance part39xOddLeadingRowsInst2 (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (degreeLT L n) := fintypeDegreeLTK L n

/-- All lower coefficients of the affine term are allowed when the product
provides the leading monomial. -/
theorem odd_leading_shape {n r d : ℕ} {π c z : K[X]} (hπ : π.Monic)
    (hπd : π.natDegree=r) (hodd : n+r=2*d+1) (hcm : c.Monic)
    (hz : z.natDegree < n+2*c.natDegree) (F : MonicDegK K n) :
    (axisD π (c^2*F.1+z)).Monic ∧ (axisD π (c^2*F.1+z)).natDegree=d+c.natDegree ∧
      (axisE π (c^2*F.1+z)).natDegree ≤ d+c.natDegree := by
  have hm := (hcm.pow 2).mul F.2.1
  have hd : (c^2*F.1).natDegree=n+2*c.natDegree := by
    rw [Polynomial.natDegree_mul (hcm.pow 2).ne_zero F.2.1.ne_zero,hcm.natDegree_pow,F.2.2]; omega
  have hlt : z.degree < (c^2*F.1).degree := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero,hd]
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hz)
  have hF := hm.add_of_left hlt
  apply axisD_monic_and_deg_of_odd_prod hπ hF
  rw [Polynomial.natDegree_mul hπ.ne_zero hF.ne_zero,hπd,
    Polynomial.natDegree_add_eq_left_of_degree_lt hlt,hd]; omega

/-- An intercept of degree below the product has odd-coordinate degree below
the full monic AP head, including when the original intercept has degree ≥ n. -/
theorem odd_intercept_lt {n r d : ℕ} {π c z : K[X]} (hπd : π.natDegree=r)
    (hodd : n+r=2*d+1) (hd : 0<d) (hz : z.natDegree < n+2*c.natDegree) :
    (axisD π z).natDegree < c.natDegree+d := by
  by_cases h0 : axisD π z = 0
  · rw [h0,Polynomial.natDegree_zero]; omega
  have hdeg := Polynomial.natDegree_mul_le (p:=π) (q:=z)
  by_contra! hge
  have hlt : (π*z).natDegree < 2*(axisD π z).natDegree+1 := by omega
  have hc : (axisD π z).coeff (axisD π z).natDegree = 0 := by
    unfold axisD at hlt
    rw [axisD,coeff_split1K,Polynomial.coeff_eq_zero_of_natDegree_lt hlt,map_zero]
  exact (Polynomial.leadingCoeff_ne_zero.mpr h0) hc

/-- Project an arbitrary predicate on a single affine row. -/
theorem odd_affine_projection {n r d m : ℕ} {π : K[X]} (hπm : π.Monic)
    (hπi : Irreducible π) (hπd : π.natDegree=r) (hodd : n+r=2*d+1)
    (hsplit : d+m=n) (hn : 0<n) (c z : K[X]) (E : K[X] → Prop) :
    probMonicDegK K n (fun F => E (axisD π (c^2*F+z))) ≤
      probMonicDegK K d (fun U => E (c*U+axisD π z)) := by
  simpa only [add_zero,axisD_dil] using
    prob_axisD_le (h_s:=0) hπm hπi hπd hodd hsplit (by simpa using hn)
      (fun U => E (c*U+axisD π z))

theorem odd_leading_weighted_le {L n r d m B H J D W y a e : ℕ}
    (b : DilatedBudget K L n r d m B H J D W y a e)
    (π : K[X]) (hπ : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree=r)
    (c z : Fin L → K[X]) (hmon : ∀ i, (c i).Monic) (hc : ∀ i, (c i).natDegree≤B)
    (hz : ∀ i, (z i).natDegree < n+2*(c i).natDegree)
    (hlarge : ∀ (F : MonicDegK K n) i (P : K[X]), P.Monic → Irreducible P →
      J < P.natDegree → P ∣ rows π c z F.1 i → ¬ P ∣ c i)
    (weight : (Fin L → K[X]) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ F : MonicDegK K n, |weight (rows π c z F.1)| ≤ M)
    (hmark : ∀ F : MonicDegK K n, weight (rows π c z F.1) ≠ 0 → ∀ i,
      ∃ P : K[X], P.Monic ∧ Irreducible P ∧ P ∣ rows π c z F.1 i ∧ W < P.natDegree ∧ P.natDegree < y) :
    |wAvg (fun x : degreeLT K n => weight (rows π c z (monicOfDegLT n x).1) *
      dilCorrIntegrandK c z n x)| ≤
      M*(dilAxisError K L d m B H J D a + probMonicDegK K n (commonPrime π c z J)) := by
  have hn : 0<n := by have := b.m_large; have := b.split; omega
  have hd : 0<d := by have := b.odd; have := b.m_large; have := b.split; omega
  have hwdeg (i) := odd_intercept_lt hπd b.odd hd (hz i)
  apply weighted_dilated_axis_le_of_row_inputs b (le_refl _) (Or.inl b.odd) π hπ hπi hπd
    c z hc (fun F i => odd_leading_shape hπ hπd b.odd (hmon i) (hz i) F) _ _ hlarge weight M hM hw hmark
  · intro i
    exact (odd_affine_projection hπ hπi hπd b.odd b.split hn (c i) (z i)
      (fun v => H+2*B < (sqfullPartK v).natDegree)).trans
      (monicAP_sqfull_tail (hmon i) (hc i) b.slopeSize hd (hwdeg i))
  · intro i
    exact (odd_affine_projection hπ hπi hπd b.odd b.split hn (c i) (z i)
      (fun v => D+B < (j0SmoothSqfK J v).natDegree)).trans
      (monicAP_smooth_tail b.J_pos (hmon i) (hc i) b.smoothSize (hwdeg i))

/-- A single residue condition costs at most q to the negative cutoff
even when the marked divisor has degree larger than the entire residue box. -/
theorem odd_large_hit_le {n r d m J : ℕ} {π c z P : K[X]} (hπ : π.Monic)
    (hπi : Irreducible π) (hπd : π.natDegree=r) (ho : n+r=2*d+1) (hs : d+m=n)
    (hn : 0<n) (hJ : J≤d) (hm : P.Monic) (hi : Irreducible P)
    (hdeg : J<P.natDegree) (hunit : ¬ P ∣ c) :
    probMonicDegK K n (fun F => P ∣ axisD π (c^2*F+z)) ≤ ((qK K:ℝ)^J)⁻¹ := by
  refine (odd_affine_projection hπ hπi hπd ho hs hn c z (P ∣ ·)).trans ?_
  have hq : (0:ℝ)<qK K := qK_cast_pos
  have hq1 : (1:ℝ)≤qK K := by linarith [qK_cast_ge_two (K:=K)]
  have hcop := (hi.coprime_iff_not_dvd.mpr hunit).symm
  rw [probMonicDegK_eq_div]
  by_cases hpd : P.natDegree ≤ d
  · rw [card_monicDegK_ap_dvd hm hcop hpd]
    push_cast
    calc _ = ((qK K:ℝ)^P.natDegree)⁻¹ := by
           rw [show (qK K:ℝ)^d=(qK K:ℝ)^(d-P.natDegree)*(qK K:ℝ)^P.natDegree by
             rw [← pow_add,Nat.sub_add_cancel hpd]]
           field_simp
         _ ≤ _ := inv_anti₀ (pow_pos hq _) (pow_le_pow_right₀ hq1 hdeg.le)
  · have HH := Part33a.card_monicDegK_ap_dvd_le_one (N:=d) (C:=axisD π z) hm hcop (le_of_not_ge hpd)
    calc _ ≤ (1:ℝ)/(qK K:ℝ)^d := div_le_div_of_nonneg_right (by exact_mod_cast HH) (by positivity)
         _ ≤ _ := by rw [one_div]; exact inv_anti₀ (pow_pos hq _) (pow_le_pow_right₀ hq1 hJ)

private theorem prob_union {L n : ℕ} (E : Fin L → K[X] → Prop) {b : ℝ}
    (hb : ∀ i, probMonicDegK K n (E i) ≤ b) :
    probMonicDegK K n (fun F => ∃ i, E i F) ≤ L*b := by
  have hz : probMonicDegK K n (fun _ => False) = 0 := by simp [probMonicDegK_eq_div]
  simpa only [or_false,add_zero] using tail_union_le E (fun _ _ => False) b 0 hb (fun _ => hz.le)

/-- Pairwise determinant sieve with no upper bound by the projection degree d. -/
theorem odd_commonPrime_le {L n r d m J T : ℕ} (c z : Fin L → K[X]) {π : K[X]}
    (hπ : π.Monic) (hi : Irreducible π) (hπd : π.natDegree=r) (ho : n+r=2*d+1)
    (hs : d+m=n) (hn : 0<n) (hJ : J≤d)
    (hreg : ∀ i j, i≠j → axisD π (rowCore c z i j) ≠ 0)
    (hsize : ∀ i j, i≠j → (axisD π (rowCore c z i j)).natDegree ≤ T)
    (hlarge : ∀ i (F : MonicDegK K n) (P : K[X]), P.Monic → Irreducible P →
      J<P.natDegree → P ∣ rows π c z F.1 i → ¬ P ∣ c i) :
    probMonicDegK K n (commonPrime π c z J) ≤ (L:ℝ)^2*T*((qK K:ℝ)^J)⁻¹ := by
  classical
  let E (i j : Fin L) (F : K[X]) := i≠j ∧ ∃ P : K[X], P.Monic ∧ Irreducible P ∧
    J<P.natDegree ∧ P∣rows π c z F i ∧ P∣rows π c z F j
  let β := (T:ℝ)*((qK K:ℝ)^J)⁻¹
  have hb (i j : Fin L) : probMonicDegK K n (E i j) ≤ β := by
    by_cases he : i=j
    · subst j
      simp only [E,ne_self_iff_false,false_and,probMonicDegK_eq_div,Finset.filter_false,
        Finset.card_empty,Nat.cast_zero,zero_div]
      dsimp only [β]; positivity
    let c' : Fin 2 → K[X] := ![c i,c j]
    let z' : Fin 2 → K[X] := ![z i,z j]
    have hsub : ∀ F, E i j F → commonPrime π c' z' J F := by
      rintro F ⟨_,P,hPm,hPi,hj,h₁,h₂⟩
      exact ⟨0,1,by decide,P,hPm,hPi,hj,h₁,h₂⟩
    have hx := commonPrime_pair_le_of_row_density (n:=n) c' z'
      (rowCore_image c z i j π) (hreg i j he) (hlarge i)
      (fun P hPm hPi _ hj hu => odd_large_hit_le hπ hi hπd ho hs hn hJ hPm hPi hj hu)
    exact (probMonicDegK_mono hsub).trans (hx.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hsize i j he) (by positivity)))
  calc _ ≤ probMonicDegK K n (fun F => ∃ i j, E i j F) := probMonicDegK_mono (by
            rintro F ⟨i,j,he,hh⟩; exact ⟨i,j,he,hh⟩)
       _ ≤ (L:ℝ)*((L:ℝ)*β) := prob_union _ (fun i => prob_union (E i) (hb i))
       _ = _ := by dsimp only [β]; ring

/-- Full-space estimate with the complete lower-order intercept range.
Large determinant factors are charged using their own degrees. -/
theorem odd_leading_rows_finite {L n r d m B H J D W y a e : ℕ}
    (b : DilatedBudget K L n r d m B H J D W y a e) (c z : Fin L → K[X])
    (hmon : ∀ i, (c i).Monic) (hc : ∀ i, (c i).natDegree≤B)
    (hz : ∀ i, (z i).natDegree<n+2*(c i).natDegree)
    (hcore : ∀ i j, i≠j → rowCore c z i j≠0)
    (hlarge : ∀ π ∈ monicIrredFinsetK K r, ∀ i (F : MonicDegK K n) (P : K[X]),
      P.Monic → Irreducible P → J<P.natDegree → P ∣ rows π c z F.1 i → ¬ P ∣ c i)
    (t : Fin L → ℕ) (ht : Function.Injective t) (hsep : ∀ i, 2*r<t i)
    (hmark : ∀ i, W<t i ∧ t i<y) (htot : ∑ i,t i ≤ m) (hax : 1<Iq K r-L.choose 2) :
    |wAvg (dilCorrIntegrandK c z n)| ≤ ((d+B:ℕ):ℝ)^L*(2*n:ℝ)^L*
      (dilAxisError K L d m B H J D a + (L:ℝ)^2*(r+n+4*B:ℕ)*((qK K:ℝ)^J)⁻¹ +
       1/Real.sqrt ((Iq K r-L.choose 2:ℕ):ℝ)) := by
  let M := ((d+B:ℕ):ℝ)^L
  let T := r+n+4*B
  let E := dilAxisError K L d m B H J D a + (L:ℝ)^2*T*((qK K:ℝ)^J)⁻¹
  have hM : 0≤M := by dsimp [M]; positivity
  have hE : 0≤E := by
    unfold E dilAxisError vdcPowConst vdcTailConst vdcWalshConst
    have := qK_cast_pos (K:=K); positivity
  have sh (π) (hp : π ∈ coreAxes r (rowCore c z)) (F : MonicDegK K n) (i) :
      (rows π c z F.1 i).Monic ∧ (rows π c z F.1 i).natDegree ≤ d+B := by
    have hπ := mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hp).1
    have hx := odd_leading_shape hπ.1 hπ.2.2 b.odd (hmon i) (hz i) F
    exact ⟨hx.1,hx.2.1.le.trans (Nat.add_le_add_left (hc i) d)⟩
  apply dilated_full_mean_of_local b c z hmon hc hcore sh t ht hsep hmark htot hax E hE
  intro π hp
  have hπ := mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hp).1
  have hsize (i j : Fin L) (_ : i≠j) : (axisD π (rowCore c z i j)).natDegree ≤ T := by
    refine (axisD_natDegree_le hπ.2.2.le (Hmax:=n+4*B) ?_).trans (by dsimp [T]; omega)
    · apply Polynomial.natDegree_add_le _ _ |>.trans
      apply max_le
      · exact Polynomial.natDegree_mul_le.trans
          ((Nat.add_le_add Polynomial.natDegree_pow_le (hz i).le).trans (by have := hc i; have := hc j; omega))
      · exact Polynomial.natDegree_mul_le.trans
          ((Nat.add_le_add Polynomial.natDegree_pow_le (hz j).le).trans (by have := hc i; have := hc j; omega))
  have hn : 0<n := by have := b.m_large; have := b.split; omega
  have hJ : J≤d := by have := b.smoothSize; omega
  have cc := odd_commonPrime_le c z hπ.1 hπ.2.1 hπ.2.2 b.odd b.split hn hJ
    (mem_filter.mp hp).2 hsize (hlarge π (mem_filter.mp hp).1)
  apply (odd_leading_weighted_le b π hπ.1 hπ.2.1 hπ.2.2 c z hmon hc hz
    (fun F i => hlarge π (mem_filter.mp hp).1 i F) (conductorWeight t) M hM ?_ ?_).trans
  · exact mul_le_mul_of_nonneg_left (by dsimp only [E]; linarith only [cc]) hM
  · intro F
    exact abs_conductorWeight_le (d:=d+B) (fun i => (sh π hp F i).1) (fun i => (sh π hp F i).2)
  · intro F hF i
    obtain ⟨P,hm,hi,hd,hpd⟩ := conductorWeight_has_marker hF i
    exact ⟨P,hm,hi,hd,hpd ▸ (hmark i).1,hpd ▸ (hmark i).2⟩

/-- Exponential saving for all lower intercepts at fixed positive linear
bandwidth. The shifts and slopes may vary throughout the displayed bounds. -/
theorem odd_leading_rows_linear_Fq (L : ℕ) (hL : 1≤L) :
    ∃ v : ℝ, 0<v ∧ ∀ᶠ n : ℕ in atTop,
    let σ := effectiveRows K L
    let r := witnessRadius σ n
    ∀ S : ℕ, 1≤S → S≤n/(10000*(σ+1)) → ∀ c z : Fin L → K[X],
      (∀ i, (c i).Monic) → (∀ i, (c i).natDegree≤S) →
      (∀ i, (z i).natDegree<n+2*(c i).natDegree) → (∀ i j, i≠j → rowCore c z i j≠0) →
      (∀ π ∈ monicIrredFinsetK K r, ∀ i (F : MonicDegK K n) (P : K[X]),
        P.Monic → Irreducible P → 4*r<P.natDegree → P ∣ rows π c z F.1 i → ¬ P ∣ c i) →
      |wAvg (dilCorrIntegrandK c z n)| ≤ Real.exp (-v*Real.sqrt n) := by
  classical
  let σ := effectiveRows K L
  obtain ⟨b,hb,C,hC,H⟩ := finite_field_linear_certificate (K:=K) L hL
  obtain ⟨v,hv,henv⟩ := row_error_envelope (K:=K) L σ b C hb hC
  refine ⟨v/2,by positivity,?_⟩
  filter_upwards [H (2*L.choose 2+10),henv,absorb_polynomial (P:=1) hv,eventually_ge_atTop 6]
    with n hcert henv habs h6
  intro _ _ S hS hSn c z hmon hc hz hcore hlarge
  let r := witnessRadius σ n
  let d := (n+r)/2
  let m := n-d
  obtain ⟨hr,hscale,a,hs⟩ := hcert
  obtain ⟨ht,hmk,hsum,hsize,bud,herr⟩ := hs S hSn
  change r+4*S≤d at hsize
  have hd : d≤n := by have HH := bud.split; change d+m=n at HH; omega
  have hS' : S≤n := hSn.trans (Nat.div_le_self ..)
  have hax := (trimmed_iq_sqrt (K:=K) hr).1
  have hraw := odd_leading_rows_finite bud c z hmon hc hz hcore hlarge _ ht (fun i => (hmk i).1)
    (fun i => (hmk i).2) hsum hax
  let err := dilAxisError K L d m S (16*r) (4*r) (128*(qK K+1)*r^2) a
  have herr0 : 0≤err := by
    unfold err dilAxisError vdcPowConst vdcTailConst vdcWalshConst
    have := qK_cast_pos (K:=K); positivity
  have env := henv r n S hr hscale le_rfl hS' err herr0 herr
  let β : ℝ := ((qK K:ℝ)^(4*r))⁻¹
  let ρ : ℝ := 1/Real.sqrt ((Iq K r-L.choose 2:ℕ):ℝ)
  have hβ : 0≤β := by dsimp only [β]; positivity
  have hρ : 0≤ρ := by dsimp only [ρ]; positivity
  have hcol : (L:ℝ)^2*((r+n+4*S:ℕ):ℝ)*β ≤ 2*((L:ℝ)^2*n*β) := by
    rw [show 2*((L:ℝ)^2*n*β)=(L:ℝ)^2*(2*n)*β by ring]
    gcongr
    exact_mod_cast (show r+n+4*S ≤ 2*n by omega)
  have hloc : err+(L:ℝ)^2*((r+n+4*S:ℕ):ℝ)*β+ρ ≤
      2*(err+(L:ℝ)^2*n*β+ρ) := by linarith only [hcol,hρ,herr0]
  let pref (a : ℕ) := ((a+S:ℕ):ℝ)^L * (2*n:ℝ)^L
  have hp : pref d≤pref n := by dsimp only [pref]; gcongr
  have Hfinal : pref d*(err+(L:ℝ)^2*((r+n+4*S:ℕ):ℝ)*β+ρ) ≤
      2*(pref n*(err+(L:ℝ)^2*n*β+ρ)) := by
    rw [show 2*(pref n*(err+(L:ℝ)^2*n*β+ρ))=pref n*(2*(err+(L:ℝ)^2*n*β+ρ)) by ring]
    exact mul_le_mul hp hloc (by positivity) (by dsimp [pref]; positivity)
  apply (hraw.trans Hfinal).trans ((mul_le_mul_of_nonneg_left env (by norm_num : (0:ℝ)≤2)).trans ?_)
  have H2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2≤n by omega)
  exact (mul_le_mul_of_nonneg_right H2 (Real.exp_pos _).le).trans (by simpa using habs)

/-- On every fixed finite field of characteristic two, every distinct tuple
of shifts of degree less than n satisfies the same square-root exponential
Chowla bound. Both the threshold and the exponent are uniform in the tuple. -/
theorem fullSpaceCorrK_uniform_moving_sqrt (k : ℕ) (hk : 1≤k) :
    ∃ v : ℝ, 0<v ∧ ∀ᶠ n : ℕ in atTop, ∀ h : Fin k → K[X],
      Function.Injective h → (∀ i, (h i).natDegree<n) →
      |fullSpaceCorrK K h n| ≤ Real.exp (-v*Real.sqrt n) := by
  obtain ⟨v,hv,H⟩ := odd_leading_rows_linear_Fq (K:=K) k hk
  refine ⟨v,hv,?_⟩
  let T := 10000*(effectiveRows K k+1)
  have hT : 0<T := by dsimp [T]; omega
  filter_upwards [H,eventually_ge_atTop T] with n Hn hn
  intro h hinj hh
  have hs : 1≤n/T := (Nat.le_div_iff_mul_le hT).mpr (by simpa using hn)
  have hcore : ∀ i j, i≠j → rowCore (fun _ => (1:K[X])) h i j ≠ 0 := by
    intro i j hij hz
    exact hij (hinj (add_eq_zero_iff_eq_polyK.mp (by simpa [rowCore] using hz)))
  have hb := Hn 1 le_rfl hs (fun _ => (1:K[X])) h (fun _ => Polynomial.monic_one)
    (fun _ => by simp) (fun i => by simpa using hh i) hcore
    (fun _ _ _ _ P _ hi _ _ hd => hi.not_isUnit (isUnit_of_dvd_one hd))
  rw [fullSpaceCorrK_eq_avg_degLT]
  simpa only [wAvg,dilCorrIntegrandK,corrIntegrandK,one_pow,one_mul] using hb

end SuperPolyChar2.Part39x
