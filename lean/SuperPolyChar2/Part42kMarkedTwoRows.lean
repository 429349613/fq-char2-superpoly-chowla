import SuperPolyChar2.Part42dBandwidthBudgets
import SuperPolyChar2.Part41g2ProductEstimate
import SuperPolyChar2.Part36b2a1GeneralOffDiagSteps
import SuperPolyChar2.Part34aDilatedSquareReduction
import SuperPolyChar2.Part42mRetainedSlopes

/-! # Marked two-row Möbius fibres with row-dependent slopes -/

namespace SuperPolyChar2.Part42k

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A Char2Chowla.Part27b1A Char2Chowla.Part27b1
open Char2Chowla.Part27b2A Char2Chowla.Part27b2C
open SuperPolyChar2.Part32a SuperPolyChar2.Part32b SuperPolyChar2.Part39a
open SuperPolyChar2.Part41a SuperPolyChar2.Part41g
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance rowBoxFintype (α β : ℕ) : Fintype (GBoxK K α β) :=
  fintypeGBoxK K α β
noncomputable local instance rowPolynomialFintype (m : ℕ) : Fintype (degreeLT K m) :=
  fintypeDegreeLTK K m

private theorem delta_affine {G L : Type*} [Add G] [Add L] (A B : G → L)
    (hA : ∀ x h, A (x+h)=A x+B h) (ds : List G) (f : L → ℝ) (x : G) :
    deltaListR ds (fun y => f (A y)) x = deltaListR (ds.map B) f (A x) := by
  induction ds generalizing f x with
  | nil => rfl
  | cons h ds ih =>
    have he : deltaOneR h (fun x => f (A x)) = fun x => deltaOneR (B h) f (A x) := by
      funext x; simp [deltaOneR,hA]
    simp only [deltaListR,List.map_cons,he,ih]

/-- Frobenius coordinates transfer any polynomial bin, retaining its arithmetic mask. -/
noncomputable def pullBin {G L : Type*} [AddCommGroup G] [AddCommGroup L]
    (φ : G →+ L) (b : Bin L) : Bin G where
  subgroup := b.subgroup.comap φ
  mask x := b.mask (φ x)
  phase x := b.phase (φ x)
  mask_abs x := b.mask_abs _
  mask_inv x h := by rw [map_add]; exact b.mask_inv _ ⟨φ h.1,h.2⟩
  phase_cube u v w := by
    funext x
    rw [delta_affine φ φ (fun _ _ => map_add _ _ _)]
    exact congrFun (b.phase_cube ⟨φ u.1,u.2⟩ ⟨φ v.1,v.2⟩ ⟨φ w.1,w.2⟩) _

/-- Reassembly of the two Frobenius coordinates as a polynomial of the full width. -/
noncomputable def physicalBox {α β : ℕ} (hbal : α=β ∨ α=β+1) :
    GBoxK K α β →+ degreeLT K (α+β) where
  toFun x := ⟨frobNormMapK (gboxValK x), by
    apply (mem_subBoxK_zero_iff_frobNormMapK_mem hbal _).mp
    rw [mem_subBoxK_iff]
    simp [gboxValK]⟩
  map_zero' := by apply Subtype.ext; simp [gboxValK_zero,frobNormMapK_zero]
  map_add' x y := by apply Subtype.ext; simp [gboxValK_add,frobNormMapK_add]

/-- Each occurrence of a prime can have its own row conductor and slope. -/
theorem flexible_prime_terminal (D : GenLamFibreSplitDataK K)
    (bs : List (Bin (GBoxK K D.α D.β))) (hbs : bs.length = D.t)
    (hdirs : binDirs bs = binSubgroupListK_genLam D)
    (I : GBoxK K D.α D.β → ℝ) (hI : ∀ x, |I x| ≤ 1)
    (hi : ∀ x (h : subgroupRK D.α D.β D.R), I (x+h.1)=I x)
    {H : ℕ} (hω : D.omegaStar=1) (hj : H≤D.j₀) (hQ : H+D.Qstar.natDegree≤D.mBox)
    (hR : H+2*D.R.natDegree≤D.mBox) (hB : ∀ i,H+(D.B i).natDegree≤D.mBox) :
    let Q := chiProdK_genLam D.compLam D.compCaff D.compM D.compU D.Qstar
    |wAvg (fun g => I g*withBins bs (fun x => (Q (D.x₀+gboxValK x):ℝ)) g)|^(2^(D.kSteps+1)) ≤
      (2+3*(2:ℝ)^D.kSteps*D.L+(2:ℝ)^(D.kSteps+1)*D.L)*(qK K:ℝ)^(-(H:ℤ)) := by
  intro Q
  let A (g : GBoxK K D.α D.β) := D.x₀+gboxValK g
  let F (g : GBoxK K D.α D.β) := (Q (A g):ℝ)
  have hg : (Fintype.card (GBoxK K D.α D.β):ℝ) = (qK K:ℝ)^D.mBox := by
    unfold rowBoxFintype fintypeGBoxK GenLamFibreSplitDataK.mBox
    rw [Fintype.card_prod,card_degreeLTK,card_degreeLTK,←pow_add]; exact_mod_cast rfl
  have hs (f : (K[X] × K[X]) → ℝ) :
      (∑ g : GBoxK K D.α D.β, f (A g)) = ∑ x ∈ subBoxK D.α D.β D.x₀, f x := by
    unfold subBoxK
    rw [Finset.sum_image]
    · rfl
    · intro _ _ _ _ eq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst eq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd eq)))
  have hleaf (ds : List (GBoxK K D.α D.β)) :
      wAvg (deltaListR ds F) =
        (∑ x ∈ subBoxK D.α D.β D.x₀, (deltaList (ds.map gboxValK) Q x : ℝ))/(qK K:ℝ)^D.mBox := by
    unfold wAvg
    rw [hg]
    congr 1
    have e (g : GBoxK K D.α D.β) : deltaListR ds F g =
        (deltaList (ds.map gboxValK) Q (A g):ℝ) := by
      change deltaListR ds (fun z => (Q (A z):ℝ)) _ = _
      rw [delta_affine A gboxValK (fun _ _ => by simp [A,gboxValK_add,add_assoc]) ds (fun y => (Q y:ℝ)),deltaListR_intCast]
    simp_rw [e]
    exact hs (fun x => (deltaList (ds.map gboxValK) Q x:ℝ))
  have h := first_bin_bound (subgroupRK D.α D.β D.R) I hI hi bs F
  have he : 2*8^bs.length = 2^D.kSteps := by
    simp only [hbs,GenLamFibreSplitDataK.kSteps,pow_succ,pow_mul,show (2:ℕ)^3=8 by decide,
      Nat.mul_comm 2]
  rw [he,hdirs] at h
  simp_rw [hleaf] at h
  have hnn : 0≤ |wAvg (fun g => I g * withBins bs F g)|^(2^D.kSteps) := by positivity
  have hsq := (pow_le_pow_left₀ hnn h 2).trans (vdc_final_Qstar_genLam_K D)
  rw [pow_succ,pow_mul]
  exact hsq.trans (Part42d.prime_walsh_terms hω hj hQ hR hB)

omit [Fintype K] [CharP K 2] in
/-- After extracting the square part of the slope, the normalized row differs
from the original shifted Möbius value by a constant sign. -/
theorem normalize_slope {b S r h : K[X]} (hb : b=S*r^2) (hs : Squarefree S)
    (hcop : IsCoprime S h) (a : K[X]) :
    muK (b*a+h) = muK S * muK ((S*r)^2*a+S*h) := by
  have hd : S ∣ b*a := by rw [hb]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hc : IsCoprime S (b*a+h) := by
    obtain ⟨z,hz⟩ := hd
    rw [hz,add_comm]
    obtain ⟨u,v,hv⟩ := hcop
    exact ⟨u-v*z,v,by linear_combination hv⟩
  have he : (S*r)^2*a+S*h = S*(b*a+h) := by rw [hb]; ring
  rw [he,muK_mul_coprime hc,←mul_assoc]
  have hu : muK S * muK S = 1 := by
    have hsum : |muK S| = 1 := by simp [muK,hs]
    rcases abs_eq (by norm_num : (0:ℤ)≤1) |>.mp hsum with h1 | h1 <;> rw [h1] <;> norm_num
  rw [hu,one_mul]

private noncomputable def markerBin (m : ℕ) (D P c U : K[X]) (hP : Irreducible P) :
    Bin (degreeLT K m) :=
  polynomialBin m P (univ : Finset Unit) (fun _ => ⟨P,D,{0},c,U,hP⟩) (fun _ _ => dvd_rfl)

private theorem markerBin_value (m : ℕ) (D P c U : K[X]) (hP : Irreducible P)
    (x : degreeLT K m) :
    (markerBin m D P c U hP).mask x * (markerBin m D P c U hP).phase x =
      (chiMultiPK D {0} P (splitPairK (U+c*x.1)) : ℝ) := by
  unfold markerBin
  rw [polynomialBin_factorization]
  simp [localArg]

private noncomputable def rowMod (D P : K[X]) := ∏ p ∈ unmarked D P, p

/-- Three two-coordinate arithmetic bins for the unmarked portions of the two
rows and the non-target marker. Shared primes retain both row factors. -/
noncomputable def twoRowBins {α β : ℕ} (hb : α=β ∨ α=β+1)
    (D P c U : Fin 2 → K[X]) (hp : Irreducible (P 1)) : List (Bin (GBoxK K α β)) :=
  [pullBin (physicalBox hb) (rowBin (α+β) (D 0) (P 0) (c 0) (U 0)),
   pullBin (physicalBox hb) (rowBin (α+β) (D 1) (P 1) (c 1) (U 1)),
   pullBin (physicalBox hb) (markerBin (α+β) (D 1) (P 1) (c 1) (U 1) hp)]

private theorem twoRowBins_value {α β : ℕ} (hb : α=β ∨ α=β+1)
    (D P c U : Fin 2 → K[X]) (hp : Irreducible (P 1))
    (hmark : ∀ i, P i ∈ irredSuppK (sqfreePartK (D i))) (x : GBoxK K α β) :
    withBins (twoRowBins hb D P c U hp) (fun g => (chiMultiPK (D 0) {0} (P 0)
      (splitPairK (U 0+c 0*(physicalBox hb g).1)):ℝ)) x =
      ∏ i : Fin 2, ∏ p ∈ irredSuppK (sqfreePartK (D i)), (chiMultiPK (D i) {0} p
        (splitPairK (U i+c i*(physicalBox hb x).1)):ℝ) := by
  classical
  let y := physicalBox hb x
  let f (i : Fin 2) (p : K[X]) : ℝ := chiMultiPK (D i) {0} p (splitPairK (U i+c i*y.1))
  have hrow (i : Fin 2) := rowBin_value (α+β) (D i) (P i) (c i) (U i) y
  have hlast := markerBin_value (α+β) (D 1) (P 1) (c 1) (U 1) hp y
  let A (i : Fin 2) := rowBin (α+β) (D i) (P i) (c i) (U i)
  let B := markerBin (α+β) (D 1) (P 1) (c 1) (U 1) hp
  change (A 0).mask y*((A 0).phase y*((A 1).mask y*((A 1).phase y*(B.mask y*(B.phase y*f 0 (P 0)))))) =
    ∏ i : Fin 2, ∏ p ∈ irredSuppK (sqfreePartK (D i)), f i p
  have hr (i : Fin 2) : (A i).mask y*(A i).phase y*f i (P i) =
      ∏ p ∈ irredSuppK (sqfreePartK (D i)), f i p := by
    rw [show (A i).mask y*(A i).phase y=∏ p ∈ unmarked (D i) (P i), f i p from hrow i]
    exact Finset.prod_erase_mul _ _ (hmark i)
  have he : B.mask y*B.phase y=f 1 (P 1) := hlast
  rw [Fin.prod_univ_two,←hr 0,←hr 1,←he]; ring


/-- Natural degree and divisibility conditions for the two-dimensional marked fibre. -/
structure WideRows (K : Type*) [Field K] [Fintype K] [CharP K 2] where
  α : ℕ
  β : ℕ
  J : ℕ
  hbal : α=β ∨ α=β+1
  R : K[X]
  D : Fin 2 → K[X]
  P : Fin 2 → K[X]
  c : Fin 2 → K[X]
  U : Fin 2 → K[X]
  monicR : R.Monic
  monicD : ∀ i, (D i).Monic
  monicP : ∀ i, (P i).Monic
  primeP : ∀ i, Irreducible (P i)
  mark : ∀ i, P i ∈ irredSuppK (sqfreePartK (D i))
  distinct : Function.Injective P
  targetUnique : ¬ P 0 ∣ D 1
  targetUnit : ¬ P 0 ∣ c 0
  coprimeR : IsCoprime R (P 0)
  squarefull : ∀ i, sqfullPartK (D i) ∣ R
  freezeGap : J+2*R.natDegree ≤ α+β
  freezeA : R.natDegree≤α
  freezeB : R.natDegree≤β
  targetA : α≤(P 0).natDegree
  targetB : β≤(P 0).natDegree
  targetGap : J+(P 0).natDegree≤α+β
  primeGap : J<(P 0).natDegree
  gapPos : 0<J
  rowGap : ∀ i, (D i).natDegree+J ≤ α+β+(P i).natDegree
  otherGap : (P 1).natDegree+J ≤ α+β

omit [Fintype K] [CharP K 2] in
private theorem prime_supp {P : K[X]} (hm : P.Monic) (hi : Irreducible P) :
    irredSuppK P = {P} := by
  classical
  ext p
  rw [mem_irredSuppK_iff hm.ne_zero,mem_singleton]
  constructor
  · rintro ⟨hp,hp',hd⟩
    exact monic_prime_dvd_prime_eq hp hm (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp')
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hi) hd
  · rintro rfl
    exact ⟨hm,hi,dvd_rfl⟩

namespace WideRows

variable (w : WideRows K)

private theorem rowSpec (i : Fin 2) :
    (rowMod (w.D i) (w.P i)).Monic ∧
      (rowMod (w.D i) (w.P i)).natDegree+(w.P i).natDegree≤(w.D i).natDegree ∧
      IsCoprime (rowMod (w.D i) (w.P i)) (w.P 0) := by
  apply row_modulus_spec (w.monicD i) (w.mark i) (w.monicP 0) (w.primeP 0)
  fin_cases i
  · simp [unmarked]
  · intro h
    have h₁ := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_of_mem_erase h)).1
    exact w.targetUnique ((mem_irredSuppK_iff (w.monicD 1).ne_zero).mp h₁).2.2

private noncomputable def B : Fin 3 → K[X] :=
  ![rowMod (w.D 0) (w.P 0),rowMod (w.D 1) (w.P 1),w.P 1]

private theorem Bspec (i : Fin 3) : (w.B i).Monic ∧ (w.B i).natDegree+w.J≤w.α+w.β ∧
    IsCoprime (w.B i) (w.P 0) := by
  fin_cases i
  · have h := w.rowSpec 0
    exact ⟨h.1,by change (rowMod _ _).natDegree+_≤_; have := w.rowGap 0; omega,h.2.2⟩
  · have h := w.rowSpec 1
    exact ⟨h.1,by change (rowMod _ _).natDegree+_≤_; have := w.rowGap 1; omega,h.2.2⟩
  · refine ⟨w.monicP 1,w.otherGap,(w.primeP 1).coprime_iff_not_dvd.mpr ?_⟩
    intro h
    have hq := monic_prime_dvd_prime_eq (w.monicP 1) (w.monicP 0)
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp (w.primeP 1))
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp (w.primeP 0)) h
    exact (by decide : (1:Fin 2)≠0) (w.distinct hq)

/-- Only the distinguished prime supplies a surviving local factor. The auxiliary
per-prime fields away from it have no arithmetic role in the terminal estimate. -/
private noncomputable def geometry : GenLamFibreSplitDataK K where
  α := w.α
  β := w.β
  hbal := w.hbal
  x₀ := 0
  L := 1
  t := 3
  j₀ := w.J
  R := w.R
  B := w.B
  Qstar := w.P 0
  fR := fun _ => 1
  compLam p := if p=w.P 0 then w.c 0 else 1
  compCaff _ := splitPairK (w.U 0)
  compM _ := w.D 0
  compU _ := {0}
  hRm := w.monicR
  hRdegA := w.freezeA
  hRdegB := w.freezeB
  hfR_abs := fun _ => by norm_num
  hfR_inv := fun _ _ _ => rfl
  hBm i := (w.Bspec i).1
  hBdeg i := (w.Bspec i).2.1
  hQmon := w.monicP 0
  hQsqf := (w.primeP 0).squarefree
  hQdegA := w.targetA
  hQdegB := w.targetB
  hQdeg_lt := by have := w.targetGap; have := w.gapPos; omega
  hQdeg1 := (w.primeP 0).natDegree_pos
  hcopRQ := w.coprimeR
  hcopBQ i := (w.Bspec i).2.2
  hQ_lam p hp := by
    rw [prime_supp (w.monicP 0) (w.primeP 0),mem_singleton] at hp
    subst p; simpa using w.targetUnit
  hB_lam i p hp := by
    have hd := ((mem_irredSuppK_iff (w.Bspec i).1.ne_zero).mp hp).2.2
    have hne : p≠w.P 0 := by
      rintro rfl
      exact (w.primeP 0).not_isUnit ((w.Bspec i).2.2.isUnit_of_dvd' hd dvd_rfl)
    simp only [hne,ite_false]
    exact fun he => (prime_of_mem_irredSuppK hp).not_isUnit (isUnit_of_dvd_one he)
  hQ_good p hp := by
    rw [prime_supp (w.monicP 0) (w.primeP 0),mem_singleton] at hp
    subst p
    have ht := mem_irredSuppK_sqfreePartK.mp (w.mark 0)
    have hd := ((mem_irredSuppK_iff (w.monicD 0).ne_zero).mp ht.1).2.2
    refine ⟨hd, ?_, w.primeGap, singleton_nonempty _, by simp, ?_⟩
    · intro he
      have h := (pow_dvd_iff_multK_le (w.monicP 0) ((UniqueFactorizationMonoid.irreducible_iff_prime).mp (w.primeP 0)) (w.monicD 0).ne_zero 2).mp he
      omega
    · simp
  hB_U _ _ _ := by simp

private noncomputable def offsetArg (i : Fin 2) (x : GBoxK K w.α w.β) :=
  genLamAffineK (w.c i) (splitPairK (w.U i)) (gboxValK x)

private theorem offsetArg_eq (i : Fin 2) (x : GBoxK K w.α w.β) :
    w.offsetArg i x = splitPairK (w.U i+w.c i*(physicalBox w.hbal x).1) := by
  apply frobNormMapK_injective
  rw [offsetArg,frobNormMapK_genLamAffineK,frobNormMapK_splitPairK,frobNormMapK_splitPairK]
  change _ = w.U i+w.c i*frobNormMapK (gboxValK x)
  ring

private noncomputable def frozen (x : GBoxK K w.α w.β) : ℝ :=
  ∏ i, ((oddInfSignK K (w.D i).natDegree : ℤ):ℝ) *
    (chiSingleHcanK (w.D i) 0 (w.offsetArg i x):ℝ)

private theorem frozen_abs (x : GBoxK K w.α w.β) : |w.frozen x|≤1 := by
  rw [frozen,Finset.abs_prod]
  apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro i _
  rw [abs_mul,←Int.cast_abs,abs_oddInfSignK,Int.cast_one,one_mul]
  exact_mod_cast abs_chiSingleHcanK_le_one (w.D i) 0 (w.offsetArg i x)

private theorem frozen_inv (x : GBoxK K w.α w.β) (z : subgroupRK w.α w.β w.R) :
    w.frozen (x+z.1) = w.frozen x := by
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨⟨f,hf⟩,⟨g,hg⟩⟩ := z.2
  have hae : gboxValK z.1 = (w.R*f,w.R*g) := Prod.ext hf hg
  have hz : w.offsetArg i (x+z.1) = w.offsetArg i x +
      (w.R*(genLamLinearK (w.c i) (f,g)).1,w.R*(genLamLinearK (w.c i) (f,g)).2) := by
    rw [offsetArg,gboxValK_add,genLamAffineK_add,hae,genLamLinearK_smul (w.c i) w.R (f,g)];rfl
  rw [hz,chiSingleHcanK_periodic (w.squarefull i) _ _ (dvd_mul_right _ _) (dvd_mul_right _ _)]

private theorem physical_factor (i : Fin 2) (x : GBoxK K w.α w.β)
    (hdeg : (w.U i+w.c i*(physicalBox w.hbal x).1).natDegree≤(w.D i).natDegree) :
    muK ((w.U i+w.c i*(physicalBox w.hbal x).1)^2 + X*(w.D i)^2) =
      oddInfSignK K (w.D i).natDegree * chiSingleHcanK (w.D i) 0 (w.offsetArg i x) *
        ∏ p ∈ irredSuppK (sqfreePartK (w.D i)), chiMultiPK (w.D i) {0} p
          (splitPairK (w.U i+w.c i*(physicalBox w.hbal x).1)) := by
  have hp := ((mem_irredSuppK_iff (w.monicD i).ne_zero).mp
    (mem_irredSuppK_sqfreePartK.mp (w.mark i)).1).2.2
  have hpos := (w.primeP i).natDegree_pos.trans_le (Polynomial.natDegree_le_of_dvd hp (w.monicD i).ne_zero)
  rw [w.offsetArg_eq]
  let z := splitPairK (w.U i+w.c i*(physicalBox w.hbal x).1)
  have hnorm : frobNormMapK z + 0 = w.U i+w.c i*(physicalBox w.hbal x).1 := by
    simp [z,frobNormMapK_splitPairK]
  have h := single_crt_split_of_sign_K (M:=w.D i) (u:=0) (w.monicD i) z
    (oddInfSignK K (w.D i).natDegree) (fun W hc hi =>
      muK_frob_single_odd hpos (hnorm ▸ hdeg) (w.monicD i) rfl hc hi)
  simpa only [hnorm,z] using h

/-- Signed two-row good-fibre estimate in the Walsh-completion range. The original
Möbius functions and the entire squarefull factors occur in the proof. Non-target
primes shared by the rows require no separation. -/
theorem mobius_box_weighted_power (I : GBoxK K w.α w.β → ℝ)
    (hI : ∀ x, |I x|≤1) (hi : ∀ x (z : subgroupRK w.α w.β w.R), I (x+z.1)=I x)
    (hdeg : ∀ i (x : GBoxK K w.α w.β),
    (w.U i+w.c i*(physicalBox w.hbal x).1).natDegree≤(w.D i).natDegree) :
    |wAvg (fun x : GBoxK K w.α w.β => I x * ∏ i, (muK ((w.U i+w.c i*(physicalBox w.hbal x).1)^2 +
        X*(w.D i)^2):ℝ))| ^ 2048 ≤ 5122*(qK K:ℝ)^(-(w.J:ℤ)) := by
  classical
  let d := w.geometry
  let bs := twoRowBins w.hbal w.D w.P w.c w.U (w.primeP 1)
  have hdirs : binDirs bs = binSubgroupListK_genLam d := by rfl
  have hω : d.omegaStar=1 := by
    change (irredSuppK (w.P 0)).card = 1
    rw [prime_supp (w.monicP 0) (w.primeP 0),card_singleton]
  let mask (x : GBoxK K w.α w.β) := I x * w.frozen x
  have habs x : |mask x|≤1 := by
    dsimp only [mask]
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hI x) (abs_nonneg _)).trans (by simpa only [one_mul] using w.frozen_abs x)
  have hinv x (z : subgroupRK w.α w.β w.R) : mask (x+z.1)=mask x := by simp only [mask,hi,w.frozen_inv]
  have hh := flexible_prime_terminal d bs rfl hdirs mask habs hinv hω
    (H:=w.J) le_rfl w.targetGap w.freezeGap (fun i => by have := (w.Bspec i).2.1; change w.J+(w.B i).natDegree≤w.α+w.β; omega)
  let Q := chiProdK_genLam d.compLam d.compCaff d.compM d.compU d.Qstar
  have htarget (g : GBoxK K w.α w.β) :
      Q (d.x₀+gboxValK g) = chiMultiPK (w.D 0) {0} (w.P 0)
        (splitPairK (w.U 0+w.c 0*(physicalBox w.hbal g).1)) := by
    change (∏ p ∈ irredSuppK (w.P 0), chiMultiPK_genLam _ _ _ _ p (0+gboxValK g)) = _
    rw [prime_supp (w.monicP 0) (w.primeP 0),prod_singleton,zero_add]
    change chiMultiPK (w.D 0) {0} (w.P 0)
      (genLamAffineK (if w.P 0=w.P 0 then w.c 0 else 1) (splitPairK (w.U 0)) _) = _
    simp only [ite_true]
    rw [←w.offsetArg_eq]
    rfl
  have hfactor (g : GBoxK K w.α w.β) :
      w.frozen g * withBins bs (fun x => (Q (d.x₀+gboxValK x):ℝ)) g =
        ∏ i, (muK ((w.U i+w.c i*(physicalBox w.hbal g).1)^2+X*(w.D i)^2):ℝ) := by
    simp_rw [htarget]
    rw [show bs = _ from rfl, twoRowBins_value w.hbal w.D w.P w.c w.U (w.primeP 1) w.mark,
      frozen,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    exact_mod_cast (w.physical_factor i g (hdeg i g)).symm
  change |wAvg (fun g => (I g*w.frozen g)*withBins bs (fun x => (Q (d.x₀+gboxValK x):ℝ)) g)|^
      (2^(d.kSteps+1)) ≤ _ at hh
  have hw (g : GBoxK K w.α w.β) : (I g*w.frozen g)*withBins bs (fun x => (Q (d.x₀+gboxValK x):ℝ)) g =
      I g * ∏ i, (muK ((w.U i+w.c i*(physicalBox w.hbal g).1)^2+X*(w.D i)^2):ℝ) := by
    rw [mul_assoc,hfactor]
  simp_rw [hw] at hh
  change _^(2^(10+1)) ≤ (2+3*(2:ℝ)^10*1+2^11*1)*(qK K:ℝ)^(-(w.J:ℤ)) at hh
  convert hh using 1
  norm_num

theorem mobius_box_power (hdeg : ∀ i (x : GBoxK K w.α w.β),
    (w.U i+w.c i*(physicalBox w.hbal x).1).natDegree≤(w.D i).natDegree) :
    |wAvg (fun x : GBoxK K w.α w.β => ∏ i, (muK ((w.U i+w.c i*(physicalBox w.hbal x).1)^2 +
        X*(w.D i)^2):ℝ))| ^ 2048 ≤ 5122*(qK K:ℝ)^(-(w.J:ℤ)) := by
  simpa only [one_mul] using w.mobius_box_weighted_power (fun _ => 1) (fun _ => by norm_num)
    (fun _ _ => rfl) hdeg


end WideRows


/-- Normalized averaging in the physical Frobenius rectangle is exactly averaging
over the polynomial in the full coefficient box. -/
theorem physical_mean {α β : ℕ} (hb : α=β ∨ α=β+1) (f : degreeLT K (α+β) → ℝ) :
    wAvg (fun x : GBoxK K α β => f (physicalBox hb x)) = wAvg f := by
  classical
  have hinj : Function.Injective (physicalBox (K:=K) hb) := by
    intro x y h
    have hh := frobNormMapK_injective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (Subtype.ext (congrArg Prod.snd hh))
  have hcard : Fintype.card (GBoxK K α β) = Fintype.card (degreeLT K (α+β)) := by
    unfold rowBoxFintype fintypeGBoxK
    rw [Fintype.card_prod,card_degreeLTK,card_degreeLTK,card_degreeLTK,pow_add]
  let e := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,hcard⟩)
  unfold wAvg
  rw [hcard]
  congr 1
  exact Fintype.sum_equiv e _ f (fun _ => rfl)

/-- The actual unnormalized affine rows over the monic polynomial a on a fixed axis.
The shifts can differ and move, provided the indicated finite conductor conditions hold. -/
theorem shifted_mu_fibre_power (w : WideRows K) (G π : K[X]) (hπ : Irreducible π)
    (b S r h : Fin 2 → K[X])
    (hb : ∀ i, b i = S i*(r i)^2) (hS : ∀ i, Squarefree (S i))
    (hcop : ∀ i, IsCoprime (S i) (h i))
    (hD : ∀ i, w.D i = axisD π ((S i*r i)^2*G+S i*h i))
    (hU : ∀ i, w.U i = axisE π ((S i*r i)^2*G+S i*h i))
    (hc : ∀ i, w.c i = π*(S i*r i))
    (hπD : ∀ i, ¬π ∣ w.D i)
    (hdeg : ∀ i (x : degreeLT K (w.α+w.β)), (w.U i+w.c i*x.1).natDegree≤(w.D i).natDegree) :
    |wAvg (fun x : degreeLT K (w.α+w.β) =>
        ∏ i, (muK (b i*(G+π*x.1^2)+h i):ℝ))| ^ 2048 ≤
      5122*(qK K:ℝ)^(-(w.J:ℤ)) := by
  let f (x : degreeLT K (w.α+w.β)) := ∏ i, (muK ((w.U i+w.c i*x.1)^2+X*(w.D i)^2):ℝ)
  let σ : ℝ := ∏ i, (-(muK (S i):ℝ))
  have hσ : |σ|=1 := by
    rw [show σ = _ from rfl,Finset.abs_prod]
    apply Finset.prod_eq_one
    intro i _
    rw [abs_neg,←Int.cast_abs]
    simp [muK,hS i]
  have eq (a : degreeLT K (w.α+w.β)) :
      (∏ i, (muK (b i*(G+π*a.1^2)+h i):ℝ)) = σ*f a := by
    unfold σ f
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [normalize_slope (hb i) (hS i) (hcop i),Part34.muK_dil_axis_case1 hπ
      (hD i ▸ hπD i),hD,hU,hc]
    push_cast
    ring
  have H := w.mobius_box_power (fun i x => hdeg i (physicalBox w.hbal x))
  change |wAvg (fun x => f (physicalBox w.hbal x))|^2048 ≤ _ at H
  rw [physical_mean] at H
  simp_rw [eq]
  unfold wAvg
  rw [←Finset.mul_sum,mul_div_assoc,abs_mul,hσ,one_mul]
  exact H


omit [Fintype K] [CharP K 2] in
/-- The polynomial degree hypothesis reduces to two row degree inequalities. -/
theorem row_height {m : ℕ} {U c D : K[X]} (hU : U.natDegree≤D.natDegree)
    (hc : c.natDegree+(m-1)≤D.natDegree) (x : degreeLT K m) :
    (U+c*x.1).natDegree ≤ D.natDegree := by
  by_cases hx : x.1=0
  · simpa [hx] using hU
  · apply (Polynomial.natDegree_add_le ..).trans
    apply max_le hU
    have hlt := natDegree_lt_of_mem_degreeLTK x.2 hx
    exact (Polynomial.natDegree_mul_le ..).trans (by omega)

/-- Arbitrary common divisors of the slopes and shifts stay in a bounded periodic
mask, including when they are not squarefree. This estimate concerns the original
two Möbius values, with no coprimality assumed between the original slope and shift. -/
theorem retained_shifted_mu_fibre_power (w : WideRows K) (G π : K[X]) (hπ : Irreducible π)
    (b h g S r z : Fin 2 → K[X])
    (hb : ∀ i, b i=g i*(S i*(r i)^2)) (hh : ∀ i, h i=g i*z i)
    (hs : ∀ i, Squarefree (S i)) (hc : ∀ i, IsCoprime (S i*(r i)^2) (z i))
    (hg : ∀ i, g i ∣ w.R)
    (hD : ∀ i, w.D i=axisD π ((S i*r i)^2*G+S i*z i))
    (hU : ∀ i, w.U i=axisE π ((S i*r i)^2*G+S i*z i))
    (hc' : ∀ i, w.c i=π*(S i*r i)) (hπD : ∀ i, ¬ π ∣ w.D i)
    (hdeg : ∀ i (x : degreeLT K (w.α+w.β)), (w.U i+w.c i*x.1).natDegree≤(w.D i).natDegree) :
    |wAvg (fun x : degreeLT K (w.α+w.β) =>
        ∏ i, (muK (b i*(G+π*x.1^2)+h i):ℝ))| ^ 2048 ≤
      5122*(qK K:ℝ)^(-(w.J:ℤ)) := by
  classical
  let A (x : degreeLT K (w.α+w.β)) := G+π*x.1^2
  let I (i : Fin 2) (x : degreeLT K (w.α+w.β)) : ℤ :=
    (if IsCoprime (g i) ((S i*(r i)^2)*A x+z i) then muK (g i) else 0)*(-muK (S i))
  let f (x : degreeLT K (w.α+w.β)) := ∏ i, (muK (b i*A x+h i):ℝ)
  let W (x : GBoxK K w.α w.β) : ℝ := ∏ i, (I i (physicalBox w.hbal x):ℝ)
  have hi (i) (x) : |I i x|≤1 := by
    dsimp only [I]
    split_ifs
    · rw [abs_mul,abs_neg]
      exact (mul_le_mul_of_nonneg_right (abs_muK_le_one _) (abs_nonneg _)).trans
        (by simpa only [one_mul] using abs_muK_le_one (S i))
    · simp
  have hW (x) : |W x|≤1 := by
    dsimp only [W]
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => by exact_mod_cast hi i _)
  have hinv (x : GBoxK K w.α w.β) (y : subgroupRK w.α w.β w.R) : W (x+y.1)=W x := by
    obtain ⟨⟨v,hv⟩,⟨v',hv'⟩⟩ := y.2
    have hy : gboxValK y.1=(w.R*v,w.R*v') := Prod.ext hv hv'
    have hy' : (physicalBox w.hbal y.1).1=w.R*(w.R*frobNormMapK (v,v')) := by
      change frobNormMapK (gboxValK y.1)=_
      rw [hy]; unfold frobNormMapK; dsimp only; ring
    have hxy : (physicalBox w.hbal (x+y.1)).1 = (physicalBox w.hbal x).1+w.R*(w.R*frobNormMapK (v,v')) := by
      rw [(physicalBox w.hbal).map_add,Submodule.coe_add,hy']
    apply Finset.prod_congr rfl
    intro i _
    have hcop : IsCoprime (g i) (S i*(r i)^2*A (physicalBox w.hbal (x+y.1))+z i) ↔
        IsCoprime (g i) (S i*(r i)^2*A (physicalBox w.hbal x)+z i) := by
      dsimp only [A]
      rw [hxy]
      exact Part42m.mask_on_axis_class (hg i) (S i*(r i)^2) (z i) G π
        (physicalBox w.hbal x).1 (w.R*frobNormMapK (v,v'))
    dsimp only [I]
    rw [hcop]
  have he (x : GBoxK K w.α w.β) : f (physicalBox w.hbal x) = W x *
      ∏ i, (muK ((w.U i+w.c i*(physicalBox w.hbal x).1)^2+X*(w.D i)^2):ℝ) := by
    dsimp only [f,W,I,A]
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [Part42m.retained_mobius (hb i) (hh i) (hs i) (hc i),
      Part34.muK_dil_axis_case1 hπ (hD i ▸ hπD i),hD,hU,hc']
    push_cast
    ring
  change |wAvg f|^2048 ≤ _
  rw [←physical_mean w.hbal f]
  simp_rw [he]
  exact w.mobius_box_weighted_power W hW hinv (fun i x => hdeg i (physicalBox w.hbal x))


end SuperPolyChar2.Part42k
