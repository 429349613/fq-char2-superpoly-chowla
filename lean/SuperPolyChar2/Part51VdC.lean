import SuperPolyChar2.Part41aInvariant
import SuperPolyChar2.Part50SignDifferences
import SuperPolyChar2.Part50SwanBridge
import SuperPolyChar2.Part51

/-!
# Frontier 10A: invariant-bin differencing with full-group extra shifts
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SuperPolyChar2.Part51VdC

open Finset
open scoped Classical
open SuperPolyChar2.Part39a SuperPolyChar2.Part41a
open Char2Chowla.Part27b1A

section Group

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable local instance (H : AddSubgroup G) : Fintype H := Fintype.ofFinite H

private theorem avg_square {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    (wAvg f)^2 ≤ wAvg (fun a => f a ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset A) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  have hN : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [wAvg,wAvg,div_pow,div_le_div_iff₀ (pow_pos hN _) hN]
  nlinarith only [mul_le_mul_of_nonneg_right h hN.le]

private theorem avg_pow_two {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (k : ℕ) :
    (wAvg f)^(2^k) ≤ wAvg (fun a => f a ^ (2^k)) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [show (2 : ℕ)^(k+1) = 2*(2^k) by rw [pow_succ,Nat.mul_comm]]
    simp only [pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (avg_square f) _).trans (ih _)

/-- Iterated averaging over independently chosen subgroup directions. -/
noncomputable def binPostMean (bs : List (Bin G)) (ds : List G) (F : List G → ℝ) : ℝ :=
  match bs with
  | [] => F ds
  | b::bs => wAvg (fun u : b.subgroup => wAvg (fun v : b.subgroup =>
      wAvg (fun w : b.subgroup => binPostMean bs (ds ++ [u.1,v.1,w.1]) F)))

private theorem binPost_mono (bs : List (Bin G)) (ds : List G) {F J : List G → ℝ}
    (h : ∀ t, F t ≤ J t) : binPostMean bs ds F ≤ binPostMean bs ds J := by
  induction bs generalizing ds with
  | nil => exact h ds
  | cons b bs ih =>
    exact mean_mono (fun u => mean_mono (fun v => mean_mono (fun w => ih _)))

private theorem binPost_pow_two (bs : List (Bin G)) (ds : List G) (F : List G → ℝ) (k : ℕ) :
    (binPostMean bs ds F)^(2^k) ≤ binPostMean bs ds (fun ts => F ts ^ (2^k)) := by
  induction bs generalizing ds with
  | nil => exact le_rfl
  | cons b bs ih =>
    simp only [binPostMean]
    apply (avg_pow_two _ k).trans
    apply mean_mono; intro u
    apply (avg_pow_two _ k).trans
    apply mean_mono; intro v
    apply (avg_pow_two _ k).trans
    exact mean_mono (fun w => ih _)

private theorem binPost_eq_boxMean (bs : List (Bin G)) (ds : List G) (f : G → ℝ) :
    binPostMean bs ds (fun ts => wAvg (deltaListR ts f)) = boxMean bs ds f := by
  induction bs generalizing ds with
  | nil => rfl
  | cons b bs ih => simp only [binPostMean,boxMean,ih]

/-- Extra differencing, averaged over the whole group, keeps the previous
    shift list in order and appends each new direction. -/
noncomputable def fullPostMean (k : ℕ) (ds : List G) (F : List G → ℝ) : ℝ :=
  match k with
  | 0 => F ds
  | k+1 => wAvg (fun h : G => fullPostMean k (ds ++ [h]) F)

private theorem full_cs_step (f : G → ℝ) :
    (wAvg f)^2 ≤ wAvg (fun h : G => |wAvg (deltaOneR h f)|) := by
  classical
  have h := invariant_subgroup_cs (⊤ : AddSubgroup G) (fun _ => 1) f
    (by intro; norm_num) (by intros; rfl)
  simp only [one_mul] at h
  apply h.trans
  let e : (⊤ : AddSubgroup G) ≃ G :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, AddSubgroup.mem_top x⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  have he (F : G → ℝ) : wAvg (fun a : (⊤ : AddSubgroup G) => F a.val) = wAvg F := by
    unfold wAvg
    rw [Fintype.card_congr e]
    congr 1
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  exact (le_of_eq (he (fun h => wAvg (deltaOneR h f)))).trans
    (mean_mono (fun _ => le_abs_self _))

/-- Absolute full-group differencing tail after arbitrary previous shifts. -/
theorem full_post_bound (k : ℕ) (ds : List G) (f : G → ℝ) :
    |wAvg (deltaListR ds f)|^(2^k) ≤
      fullPostMean k ds (fun ts => |wAvg (deltaListR ts f)|) := by
  induction k generalizing ds with
  | zero => simp [fullPostMean]
  | succ k ih =>
    rw [show (2 : ℕ)^(k+1) = 2*(2^k) by rw [pow_succ,Nat.mul_comm], pow_mul, sq_abs]
    apply (pow_le_pow_left₀ (sq_nonneg _) (full_cs_step _ ) _).trans
    apply (avg_pow_two _ k).trans
    simp only [fullPostMean]
    apply mean_mono; intro h
    simpa only [delta_append,deltaListR] using ih (ds ++ [h])

/-- Drop invariant bin masks, then apply any chosen number of full-group
    differences. The right-hand side is a genuine finite average. -/
theorem bins_with_extra_post_bound (bs : List (Bin G)) (k : ℕ) (f : G → ℝ) :
    |wAvg (withBins bs f)|^(8^bs.length * 2^k) ≤
      binPostMean bs [] (fun ds => fullPostMean k ds (fun ts => |wAvg (deltaListR ts f)|)) := by
  rw [pow_mul]
  have hb : |wAvg (withBins bs f)|^(8^bs.length) ≤
      binPostMean bs [] (fun ds => |wAvg (deltaListR ds f)|) := by
    cases bs with
    | nil => simp [withBins,binPostMean,deltaListR]
    | cons b bs =>
      have he : Even (8^(b::bs).length) := by
        rw [List.length_cons,pow_succ]
        exact (by decide : Even 8).mul_left _
      rw [he.pow_abs]
      apply (remove_invariant_bins (b::bs) [] f).trans
      rw [← binPost_eq_boxMean]
      exact binPost_mono _ _ (fun _ => le_abs_self _)
  apply (pow_le_pow_left₀ (by positivity) hb _).trans
  apply (binPost_pow_two _ _ _ _).trans
  exact binPost_mono _ _ (fun ds => full_post_bound k ds f)

omit [Fintype G] in
private theorem deltaList_real_sign (ds : List G) (f : G → ZMod 2) (x : G) :
    deltaListR ds (fun y => (Char2Chowla.Part1.signZ2 (f y) : ℝ)) x =
      (Char2Chowla.Part27a3A.deltaList ds (fun y => Char2Chowla.Part1.signZ2 (f y)) x : ℝ) := by
  have aux (ds : List G) (g : G → ℤ) (x : G) :
      deltaListR ds (fun y => (g y : ℝ)) x =
        (Char2Chowla.Part27a3A.deltaList ds g x : ℝ) := by
    induction ds generalizing g x with
    | nil => rfl
    | cons h ds ih =>
      rw [deltaListR, Char2Chowla.Part27a3A.deltaList_cons]
      convert ih (Char2Chowla.Part27a3A.deltaOne h g) x using 2
      funext y
      simp [deltaOneR,Char2Chowla.Part27a3A.deltaOne]
  exact aux ds _ x

omit [Fintype G] in
/-- Exact annihilation of a real sign by a shift list longer than its
    additive Boolean degree. -/
theorem real_sign_extra_kill (ds : List G) (f : G → ZMod 2) {n : ℕ}
    (hf : Part50.DiffDegree f n) (hn : n < ds.length) :
    deltaListR ds (fun x => (Char2Chowla.Part1.signZ2 (f x) : ℝ)) = fun _ => 1 := by
  funext x
  rw [deltaList_real_sign,
    Part50SignDifferences.deltaList_signZ2_eq_one_of_diffDegree ds f hf hn]
  norm_num

omit [Fintype G] in
/-- Any remaining infinity sign can be removed once the accumulated shifts
    outnumber its actual degree bound. -/
theorem delta_product_remove_infinity (ds : List G) (f : G → ZMod 2) (g : G → ℝ)
    {n : ℕ} (hf : Part50.DiffDegree f n) (hn : n < ds.length) :
    deltaListR ds (fun x => (Char2Chowla.Part1.signZ2 (f x) : ℝ) * g x) =
      deltaListR ds g := by
  funext x
  rw [delta_product,real_sign_extra_kill ds f hf hn,one_mul]


omit [AddCommGroup G] in
private theorem fullPost_congr_at_length (k : ℕ) (ds : List G) (F J : List G → ℝ)
    (he : ∀ ts, ts.length = ds.length + k → F ts = J ts) :
    fullPostMean k ds F = fullPostMean k ds J := by
  induction k generalizing ds with
  | zero => exact he ds (by simp)
  | succ k ih =>
    simp only [fullPostMean]
    congr 1
    funext h
    exact ih (ds++[h]) (fun ts ht => he ts (by simp at ht; omega))

private theorem binPost_congr_at_length (bs : List (Bin G)) (ds : List G)
    (F J : List G → ℝ)
    (he : ∀ ts, ts.length = ds.length + 3 * bs.length → F ts = J ts) :
    binPostMean bs ds F = binPostMean bs ds J := by
  induction bs generalizing ds with
  | nil => exact he ds (by simp)
  | cons b bs ih =>
    simp only [binPostMean]
    congr 1
    funext u
    congr 1
    funext v
    congr 1
    funext w
    exact ih (ds++[u.val,v.val,w.val]) (fun ts ht =>
      he ts (by simp only [List.length_append,List.length_cons,List.length_nil] at ht ⊢; omega))

/-- Combined I-Drop and full-group annihilation of the infinity sign.
    At the terminal only the pivot factor `g` remains. -/
theorem bins_with_extra_drop_infinity (bs : List (Bin G)) (k : ℕ)
    (f : G → ZMod 2) (g : G → ℝ) {n : ℕ} (hf : Part50.DiffDegree f n)
    (hlen : n < 3 * bs.length + k) :
    |wAvg (withBins bs (fun x => (Char2Chowla.Part1.signZ2 (f x) : ℝ) * g x))|^
      (2^(3*bs.length+k)) ≤
      binPostMean bs [] (fun ds => fullPostMean k ds
        (fun ts => |wAvg (deltaListR ts g)|)) := by
  have he : (2:ℕ)^(3*bs.length+k) = 8^bs.length*2^k := by
    rw [pow_add, show (2:ℕ)^(3*bs.length) = 8^bs.length by rw [pow_mul]; rfl]
  rw [he]
  apply (bins_with_extra_post_bound bs k _).trans_eq
  apply binPost_congr_at_length
  intro ds hds
  apply fullPost_congr_at_length
  intro ts hts
  rw [delta_product_remove_infinity ts f g hf (by simp at hds; omega)]

omit [Fintype G] in
private theorem diffDegree_precompose {V : Type*} [AddCommGroup V] (L : G →+ V)
    (f : V → ZMod 2) (n : ℕ) (h : Part50.DiffDegree f n) :
    Part50.DiffDegree (fun w => f (L w)) n := by
  induction n generalizing f with
  | zero => intro u v; exact h (L u) (L v)
  | succ n ih =>
    intro u
    have he : Part50.shiftDiff u (fun w => f (L w)) =
        fun w => Part50.shiftDiff (L u) f (L w) := by
      funext w
      simp [Part50.shiftDiff, map_add]
    rw [he]
    exact ih _ (h (L u))

omit [Fintype G] in
private theorem delta_reindex_base {V : Type*} [AddCommGroup V] (j : V →+ G)
    (ds : List V) (f : G → ℝ) (x : G) (z : V) :
    deltaListR (ds.map j) f (x+j z) = deltaListR ds (fun w => f (x+j w)) z := by
  induction ds generalizing f z with
  | nil => rfl
  | cons a ds ih =>
    rw [List.map_cons,deltaListR,deltaListR,ih]
    congr 1
    funext w
    simp only [deltaOneR,map_add,add_assoc]

end Group

section Arithmetic

open Polynomial Char2Chowla.Part27a1
open SuperPolyChar2.Part51

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- A prime-pole indicator to be dropped before the first difference. -/
noncomputable def primePoleMask (P E : K[X]) : ℝ := if P ∣ E then 0 else 1

omit [Fintype K] [CharP K 2] in
theorem primePoleMask_abs_le (P E : K[X]) : |primePoleMask P E| ≤ 1 := by
  unfold primePoleMask
  split_ifs <;> norm_num

omit [Fintype K] [CharP K 2] in
theorem primePoleMask_congr {P E E' : K[X]} (hd : P ∣ E' - E) :
    primePoleMask P E' = primePoleMask P E := by
  have he : P ∣ E' ↔ P ∣ E := by
    constructor
    · intro h
      have ht := dvd_sub h hd
      convert ht using 1; ring
    · intro h
      have ht := dvd_add hd h
      convert ht using 1; ring
  simp only [primePoleMask,he]

/-- Actual invariance of one pole mask for translations divisible by the
    corresponding prime in the linearized input fibre. -/
theorem actual_prime_mask_invariant {d : ℕ} (S Q B F U R P W : K[X])
    (c : Fin d → K[X]) (hPW : P ∣ W) :
    primePoleMask P
      (split0K (linearized 1 (S^2*Q) B c (F+Q*(U+R*W)^2))) =
    primePoleMask P
      (split0K (linearized 1 (S^2*Q) B c (F+Q*U^2))) := by
  obtain ⟨H,rfl⟩ := hPW
  apply primePoleMask_congr
  rw [show R*(P*H) = R*P*H by ring]
  have h := even_fiber_pivot_shift S Q B F U R P H c
  have h₁ : P ∣ _ := dvd_trans (dvd_pow_self P (by decide : 2 ≠ 0)) h
  have h₂ := dvd_add h₁ (dvd_mul_right P (S*Q*R*H))
  rwa [sub_add_cancel] at h₂

/-- The sieve mask of an entire bin is invariant under any translation
    divisible by each of its assigned primes. This applies to one or two bins. -/
theorem actual_bin_mask_invariant {d : ℕ} (S Q B F U R W : K[X])
    (c : Fin d → K[X]) (s : Finset K[X]) (hW : ∀ P ∈ s, P ∣ W) :
    (∏ P ∈ s, primePoleMask P
      (split0K (linearized 1 (S^2*Q) B c (F+Q*(U+R*W)^2)))) =
    (∏ P ∈ s, primePoleMask P
      (split0K (linearized 1 (S^2*Q) B c (F+Q*U^2)))) := by
  exact prod_congr rfl (fun P hP => actual_prime_mask_invariant S Q B F U R P W c (hW P hP))


open Part50SwanBridge Part50FiniteBridge
open Char2Chowla.Part27a2A Char2Chowla.Part27a3A

omit [Fintype K] [CharP K 2] in
private theorem oddModulus_dvd_iff {D P : K[X]} (hD : D ≠ 0) :
    P ∣ oddModulus D ↔ P ∣ D := by
  have hd : C D.leadingCoeff * oddModulus D = D := by
    rw [oddModulus, ← mul_assoc, ←map_mul,
      mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hD), map_one, one_mul]
  constructor
  · intro h
    rw [←hd]
    exact dvd_mul_of_dvd_right h _
  · intro h
    unfold oddModulus
    exact dvd_mul_of_dvd_right h _

private theorem squarefree_iff_no_pole (E D : K[X]) (hD : D ≠ 0) :
    Squarefree (E^2+X*D^2) ↔ ∀ P ∈ irredSuppK (oddModulus D), ¬P ∣ E := by
  rw [frobenius_split_squarefree_iff_isCoprime_K]
  constructor
  · intro hc P hP hPE
    have hp := (mem_irredSuppK_iff (oddModulus_monic hD).ne_zero).mp hP
    have hPD := (oddModulus_dvd_iff hD).mp hp.2.2
    obtain ⟨a,b,hab⟩ := hc
    have h1 : P ∣ 1 := hab ▸ dvd_add (dvd_mul_of_dvd_right hPE a) (dvd_mul_of_dvd_right hPD b)
    exact hp.2.1.not_isUnit (isUnit_of_dvd_one h1)
  · intro h
    apply (isCoprime_of_irreducible_dvd (x := D) (y := E)
      (fun hh => hD hh.1) ?_).symm
    intro p hpi hpd hpe
    have hpm : (normalize p).Monic :=
      (Polynomial.normalize_eq_self_iff_monic (by simpa using hpi.ne_zero)).mp (normalize_idem p)
    have hpn : Irreducible (normalize p) := irreducible_normalize_iff.mpr hpi
    have nd : normalize p ∣ D := (normalize_dvd_iff).mpr hpd
    have ne : normalize p ∣ E := (normalize_dvd_iff).mpr hpe
    exact h _ ((mem_irredSuppK_iff (oddModulus_monic hD).ne_zero).mpr
      ⟨hpm,hpn,(oddModulus_dvd_iff hD).mpr nd⟩) ne

/-- Actual arithmetic separation into one infinity sign, one signed
    pole-masked factor per finite prime. At a pole the product is zero. -/
theorem mobius_eq_masked_phase_product (E D : K[X]) (hD : D ≠ 0) :
    (muK (E^2+X*D^2) : ℝ) =
      (Char2Chowla.Part1.signZ2 (((E^2+X*D^2).natDegree : ZMod 2) + explicitInfinityTrace E D) : ℝ) *
        ∏ P ∈ irredSuppK (oddModulus D),
          primePoleMask P E * (Char2Chowla.Part1.signZ2
            (finitePrimePowerCRTBit (oddModulus D) (C D.leadingCoeff⁻¹ * E) (oddInverse E D) P) : ℝ) := by
  classical
  rw [muK_eq_explicitSwanPhase_all]
  by_cases hsf : Squarefree (E^2+X*D^2)
  · rw [ite_eq_left hsf, ite_eq_right hD]
    have h := (squarefree_iff_no_pole E D hD).mp hsf
    rw [Char2Chowla.Part1.signZ2_add, Int.cast_mul]
    congr 1
    rw [← prod_signZ2_K, Int.cast_prod]
    exact prod_congr rfl (fun P hP => by simp [primePoleMask,h P hP])
  · rw [ite_eq_right hsf,Int.cast_zero]
    have h : ¬ ∀ P ∈ irredSuppK (oddModulus D), ¬P ∣ E :=
      fun hall => hsf ((squarefree_iff_no_pole E D hD).mpr hall)
    push Not at h
    obtain ⟨P,hP,hPE⟩ := h
    rw [prod_eq_zero hP (by simp [primePoleMask,hPE]),mul_zero]


omit [Fintype K] in
private theorem charTwo_derivative_square (r : K[X]) : (r^2).derivative = 0 := by
  rw [derivative_pow, show ((2:ℕ):K) = 0 from CharP.cast_eq_zero K 2, C_0, zero_mul, zero_mul]

omit [Fintype K] [CharP K 2] in
private theorem resInf_congr_at_quotient {M N N' : K[X]} (hm : M.Monic)
    (hd : 1 ≤ M.natDegree) (h : AdjoinRoot.mk M N = AdjoinRoot.mk M N') :
    resInfK N M = resInfK N' M :=
  (residueReadout_mk hm hd N).symm.trans
    ((congrArg (residueReadout hm) h).trans (residueReadout_mk hm hd N'))

set_option maxHeartbeats 1200000 in
omit [Fintype K] in
/-- The local residue only depends on the even coordinate modulo a prime
    power squared, and not the chosen representative for its inverse. -/
theorem finite_residue_congr {r q E E' a a' b : K[X]} (hr : r.Monic)
    (hd : 1 ≤ (r^2).natDegree)
    (hEE : r^2 ∣ E-E') (ha : r^2 ∣ E*a-1) (ha' : r^2 ∣ E'*a'-1) :
    finiteZeroCarryResidue r q E a b = finiteZeroCarryResidue r q E' a' b := by
  let t := AdjoinRoot.mk (r^2)
  have he : t E = t E' := by
    apply sub_eq_zero.mp
    rw [←map_sub]
    exact AdjoinRoot.mk_eq_zero.mpr hEE
  have hder : t E.derivative = t E'.derivative := by
    obtain ⟨v, hv⟩ := hEE
    have hdvd : r^2 ∣ E.derivative-E'.derivative := by
      refine ⟨v.derivative, ?_⟩
      have hh := congrArg derivative hv
      simpa only [derivative_sub, derivative_mul, charTwo_derivative_square, zero_mul, zero_add] using hh
    apply sub_eq_zero.mp
    rw [←map_sub]
    exact AdjoinRoot.mk_eq_zero.mpr hdvd
  have hX (u v : K[X]) (hh : r^2 ∣ u*v-1) : t u*t v=1 := by
    apply sub_eq_zero.mp
    rw [←map_mul, ←t.map_one, ←map_sub]
    exact AdjoinRoot.mk_eq_zero.mpr hh
  have haeq : t a = t a' := by
    have h1 := hX _ _ ha
    have h2 := hX _ _ ha'
    rw [←he] at h2
    calc t a = (t E*t a')*t a := by rw [h2,one_mul]
         _ = (t E*t a)*t a' := by ring
         _ = t a' := by rw [h1,one_mul]
  unfold finiteZeroCarryResidue
  dsimp only
  apply resInf_congr_at_quotient (hr.pow 2) hd
  change t _ = t _
  simp only [map_mul,map_add,map_pow,hder,haeq]

noncomputable def simpleLocalPhase (P Q E : K[X]) : ZMod 2 :=
  if P ∣ E then 0 else trK (finiteZeroCarryResidue P Q E
    (bezoutCofK E (P^2)) (bezoutCofK Q (P^2)))

omit [Fintype K] [CharP K 2] in
private theorem local_inverse_exists {P E : K[X]} (hP : Irreducible P) (hE : ¬ P ∣ E) :
    P^2 ∣ E * bezoutCofK E (P^2) - 1 :=
  bezoutCofK_spec ((hP.coprime_iff_not_dvd.mpr hE).symm.pow_right)

set_option maxHeartbeats 1200000 in
omit [Fintype K] in
private theorem simpleLocalPhase_congr {P Q E E' : K[X]} (hPm : P.Monic)
    (hP : Irreducible P) (h : P^2 ∣ E-E') :
    simpleLocalPhase P Q E = simpleLocalPhase P Q E' := by
  have hh := dvd_trans (dvd_pow_self P (by decide : 2 ≠ 0)) h
  have he : P ∣ E ↔ P ∣ E' := by
    constructor
    · intro he
      have t := dvd_sub he hh
      convert t using 1; ring
    · intro he
      have t := dvd_add hh he
      convert t using 1; ring
  unfold simpleLocalPhase
  rw [←he]
  split_ifs with hz
  · rfl
  · apply congrArg (trK (K := K))
    apply finite_residue_congr hPm _ h (local_inverse_exists hP hz)
      (local_inverse_exists hP (he.not.mp hz))
    rw [natDegree_pow]
    have := hP.natDegree_pos
    omega

omit [Fintype K] in
/-- Local simple-prime signed phase on an affine row has degree at most two.
    Local inverses avoid any global coprimality assumption elsewhere. -/
theorem simple_local_phase_quadratic (P Q E₀ : K[X]) (hPm : P.Monic)
    (hP : Irreducible P) :
    Part50.DiffDegree (fun W => simpleLocalPhase P Q (E₀+P*W)) 2 := by
  classical
  have hiff (W : K[X]) : P ∣ E₀+P*W ↔ P ∣ E₀ := by
    constructor
    · intro h
      simpa only [add_sub_cancel_right] using dvd_sub h (dvd_mul_right P W)
    · intro h
      exact dvd_add h (dvd_mul_right P W)
  by_cases hz : P ∣ E₀
  · have he : (fun W => simpleLocalPhase P Q (E₀+P*W)) = fun _ => 0 := by
      funext W
      simp [simpleLocalPhase, hiff W, hz]
    rw [he]
    exact Part50.DiffDegree.const 0 2
  · have he : (fun W => simpleLocalPhase P Q (E₀+P*W)) = fun W =>
        trK (finiteZeroCarryResidue (P^1) Q (E₀+P^1*W)
          (bezoutCofK (E₀+P^1*W) ((P^1)^2)) (bezoutCofK Q (P^2))) := by
      funext W
      simp [simpleLocalPhase,hiff W,hz]
    rw [he]
    exact (finiteZeroCarryResidue_degree_bounds P Q E₀ (bezoutCofK E₀ (P^2))
      (bezoutCofK Q (P^2)) (fun W => bezoutCofK (E₀+P^1*W) ((P^1)^2))
      1 1 hPm hP.natDegree_pos (by decide) (by decide)
      (by simpa only [pow_one] using local_inverse_exists hP hz)
      (fun W => by
        simpa only [pow_one] using (local_inverse_exists hP (E := E₀+P*W)
          (fun h => hz ((hiff W).mp h))))).2.1 le_rfl


private noncomputable def divideSubgroup {V : Type*} [AddCommGroup V]
    (L : V →+ K[X]) (H : AddSubgroup V) (P : K[X]) (hP : P ≠ 0)
    (hW : ∀ z : H, P ∣ L z.val) : H →+ K[X] where
  toFun z := Classical.choose (hW z)
  map_zero' := by
    have h := Classical.choose_spec (hW 0)
    change L 0 = P * Classical.choose (hW 0) at h
    rw [map_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hP
  map_add' a b := by
    have h := Classical.choose_spec (hW (a+b))
    have ha := Classical.choose_spec (hW a)
    have hb := Classical.choose_spec (hW b)
    change L (a.val+b.val) = P * Classical.choose (hW (a+b)) at h
    rw [map_add,ha,hb,←mul_add] at h
    exact mul_left_cancel₀ hP h.symm

omit [Fintype K] [CharP K 2] in
private theorem divideSubgroup_exact {V : Type*} [AddCommGroup V] (L : V →+ K[X])
    (H : AddSubgroup V) (P : K[X]) (hP : P ≠ 0) (hW : ∀ z : H, P ∣ L z.val)
    (z : H) :
    L z.val = P * divideSubgroup L H P hP hW z := Classical.choose_spec (hW z)

noncomputable def evenDriver {V : Type*} [AddCommGroup V]
    (L : V →+ K[X]) (S Q B F U R : K[X]) {d : ℕ}
    (c : Fin d → K[X]) (x : V) : K[X] :=
  split0K (linearized 1 (S^2*Q) B c (F+Q*(U+R*L x)^2))

/-- The real simple-prime sign is killed by three actual bin directions.
    The pole extension is safe because a prime-divisible direction cannot
    enter or leave that prime's zero-pole cosets. -/
theorem actual_simple_phase_bin_cube {V : Type*} [AddCommGroup V]
    (L : V →+ K[X]) (H : AddSubgroup V)
    (S Q B F U R P Qp : K[X]) {d : ℕ} (c : Fin d → K[X])
    (hPm : P.Monic) (hP : Irreducible P)
    (hW : ∀ z : H, P ∣ L z.val) (a b e : H) :
    deltaListR [a.val,b.val,e.val]
      (fun x => (Char2Chowla.Part1.signZ2
        (simpleLocalPhase P Qp (evenDriver L S Q B F U R c x)) : ℝ)) =
      fun _ => 1 := by
  classical
  funext x
  let E x := evenDriver L S Q B F U R c x
  let f x := (Char2Chowla.Part1.signZ2 (simpleLocalPhase P Qp (E x)) : ℝ)
  let linear : H →+ K[X] :=
    { toFun := fun z => (S*Q*R) * divideSubgroup L H P hPm.ne_zero hW z
      map_zero' := by simp
      map_add' := by intro y z; simp [mul_add] }
  let bit (h : H) := simpleLocalPhase P Qp (E x+P*linear h)
  have hdegree : Part50.DiffDegree bit 2 :=
    diffDegree_precompose linear _ _ (simple_local_phase_quadratic P Qp (E x) hPm hP)
  have hmod (h : H) : P^2 ∣ E (x+h.val) - (E x+P*linear h) := by
    change P^2 ∣ evenDriver L S Q B F U R c (x+h.val) -
      (evenDriver L S Q B F U R c x+P*linear h)
    unfold evenDriver
    rw [map_add, divideSubgroup_exact L H P hPm.ne_zero hW h]
    rw [mul_add, ←add_assoc,
      show R*(P*divideSubgroup L H P hPm.ne_zero hW h) =
        R*P*divideSubgroup L H P hPm.ne_zero hW h by ring,
      ← sub_sub]
    exact even_fiber_pivot_shift S Q B F (U+R*L x) R P _ c
  have hrepr : (fun h : H => f (x+h.val)) =
    fun h => (Char2Chowla.Part1.signZ2 (bit h) : ℝ) := by
    funext h
    unfold f bit
    rw [simpleLocalPhase_congr hPm hP (hmod h)]
  change deltaListR [a.val,b.val,e.val] f x = _
  have h := delta_reindex_base H.subtype [a,b,e] f x 0
  simp only [map_zero,add_zero,List.map_cons,List.map_nil,AddSubgroup.subtype_apply] at h
  rw [h,hrepr,real_sign_extra_kill [a,b,e] bit hdegree (by simp)]


private theorem deltaListR_const_one {V : Type*} [AddCommGroup V] (ds : List V) :
    deltaListR ds (fun _ : V => (1:ℝ)) = fun _ => 1 := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    have e : deltaOneR a (fun _ : V => (1:ℝ)) = fun _ => 1 := by
      funext x; simp [deltaOneR]
    rw [deltaListR,e,ih]

private theorem deltaListR_prod {V ι : Type*} [AddCommGroup V] (ds : List V) (s : Finset ι)
    (f : ι → V → ℝ) (x : V) :
    deltaListR ds (fun y => ∏ i ∈ s, f i y) x = ∏ i ∈ s, deltaListR ds (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; rw [deltaListR_const_one]
  | insert i s hi ih =>
    simp only [prod_insert hi,delta_product,ih]

/-- A concrete invariant bin for a finite set of simple prime powers.
    The cofactor parameter can be chosen separately at each prime. -/
noncomputable def actualLinearizedBin {V : Type*} [AddCommGroup V]
    (L : V →+ K[X]) (H : AddSubgroup V) (S Q B F U R : K[X]) {d : ℕ}
    (c : Fin d → K[X]) (ps : Finset K[X]) (cofactor : K[X] → K[X])
    (hp : ∀ P ∈ ps, P.Monic ∧ Irreducible P)
    (hW : ∀ z : H, ∀ P ∈ ps, P ∣ L z.val) : Bin V where
  subgroup := H
  mask x := ∏ P ∈ ps, primePoleMask P (evenDriver L S Q B F U R c x)
  phase x := ∏ P ∈ ps, (Char2Chowla.Part1.signZ2
    (simpleLocalPhase P (cofactor P) (evenDriver L S Q B F U R c x)) : ℝ)
  mask_abs x := by
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun P _ => primePoleMask_abs_le P _)
  mask_inv x z := by
    simp only [evenDriver,map_add,mul_add,←add_assoc]
    exact actual_bin_mask_invariant S Q B F (U+R*L x) R (L z.val) c ps (hW z)
  phase_cube a b e := by
    funext x
    rw [deltaListR_prod]
    apply prod_eq_one
    intro P hP
    exact congrFun (actual_simple_phase_bin_cube L H S Q B F U R P (cofactor P) c
      (hp P hP).1 (hp P hP).2 (fun z => hW z P hP) a b e) x


set_option maxHeartbeats 1200000 in
omit [Fintype K] in
/-- On the nonzero branch of the actual Möbius product, the simple-prime
    local inverse gives the same bit as the canonical global CRT inverse. -/
theorem simple_local_phase_eq_finiteCRTBit {D E a P : K[X]}
    (hD : D ≠ 0) (hP : P ∈ irredSuppK D) (hm : multK D P = 1)
    (ha : D^2 ∣ E*a-1) :
    simpleLocalPhase P (∏ Q ∈ (irredSuppK D).erase P, crtFactor2K D Q) E =
      finitePrimePowerCRTBit D E a P := by
  have hdata := (mem_irredSuppK_iff hD).mp hP
  have hinv : P^2 ∣ E*a-1 := dvd_trans (pow_dvd_pow_of_dvd hdata.2.2 2) ha
  have he : ¬P∣E := by
    intro h
    have hp := dvd_sub (dvd_mul_of_dvd_left h a)
      (dvd_trans (dvd_pow_self P (by decide : 2 ≠ 0)) hinv)
    rw [sub_sub_cancel] at hp
    exact hdata.2.1.not_isUnit (isUnit_of_dvd_one hp)
  rw [simpleLocalPhase,ite_eq_right he,finitePrimePowerCRTBit]
  rw [show crtFactor2K D P=P by rw [crtFactor2K,hm,pow_one]]
  apply congrArg (trK (K := K))
  refine finite_residue_congr hdata.1 ?_ (by rw [sub_self]; exact dvd_zero _) (local_inverse_exists hdata.2.1 he) hinv
  rw [natDegree_pow]
  have := hdata.2.1.natDegree_pos
  omega


omit [Fintype K] [CharP K 2] in
/-- A fixed top coefficient anchor turns an actual loss of `v` degrees
    into precisely the required reciprocal congruence modulo `X^v`. -/
theorem reverse_fixed_top_gap (E Δ : K[X]) (v : ℕ) (hv : 0 < v)
    (hgap : Δ.natDegree + v ≤ E.natDegree) :
    (E+Δ).natDegree = E.natDegree ∧
    (E+Δ).leadingCoeff = E.leadingCoeff ∧
    (E+Δ).reverse = E.reverse + X^v * Δ.reflect (E.natDegree-v) := by
  have hlt : Δ.natDegree < E.natDegree := by omega
  have hd : (E+Δ).natDegree = E.natDegree := natDegree_add_eq_left_of_natDegree_lt hlt
  have hl : (E+Δ).leadingCoeff = E.leadingCoeff := by
    unfold leadingCoeff
    rw [hd,coeff_add,coeff_eq_zero_of_natDegree_lt hlt,add_zero]
  have href := Polynomial.reflect_mul (1:K[X]) Δ (F := v) (G := E.natDegree-v)
    (by simp) (by omega)
  have hh : Δ.reflect E.natDegree = X^v * Δ.reflect (E.natDegree-v) := by
    simpa only [one_mul, Polynomial.reflect_one,
      show v+(E.natDegree-v)=E.natDegree by omega] using href
  exact ⟨hd,hl,by rw [reverse,hd,reflect_add,hh]; rfl⟩

/-- The actual fibre perturbation to the even coordinate. This separates
    the additive increment from its anchored top coefficients. -/
theorem evenDriver_shift_formula {V : Type*} [AddCommGroup V]
    (L : V →+ K[X]) (S Q B F U R : K[X]) {d : ℕ}
    (c : Fin d → K[X]) (x h : V) :
    evenDriver L S Q B F U R c (x+h) =
      evenDriver L S Q B F U R c x +
        (∑ j, c j * frobIter (j : ℕ) (Q * (R * L h)^2)) +
        S * Q * (R * L h) := by
  unfold evenDriver
  rw [map_add,mul_add,←add_assoc,CharTwo.add_sq,mul_add,←add_assoc,even_fiber_shift]
  ring

/-- Reversing an actual short fibre increment keeps the anchor and the
    leading coefficient unchanged. The degree bound pertains to the
    explicitly displayed additive polynomial, not to a phase placeholder. -/
theorem evenDriver_reverse_top_gap {V : Type*} [AddCommGroup V]
    (L : V →+ K[X]) (S Q B F U R : K[X]) {d : ℕ}
    (c : Fin d → K[X]) (x h : V) (v : ℕ) (hv : 0 < v)
    (hgap : ((∑ j, c j * frobIter (j : ℕ) (Q * (R * L h)^2)) +
      S * Q * (R * L h)).natDegree + v ≤ (evenDriver L S Q B F U R c x).natDegree) :
    let E := evenDriver L S Q B F U R c x
    let Ex := evenDriver L S Q B F U R c (x+h)
    Ex.natDegree = E.natDegree ∧ Ex.leadingCoeff = E.leadingCoeff ∧ X^v ∣ Ex.reverse - E.reverse := by
  let Δ := (∑ j, c j * frobIter (j : ℕ) (Q * (R * L h)^2)) + S * Q * (R * L h)
  dsimp only
  rw [evenDriver_shift_formula, add_assoc]
  change ((evenDriver L S Q B F U R c x) + Δ).natDegree = _ ∧
    ((evenDriver L S Q B F U R c x) + Δ).leadingCoeff = _ ∧ _
  obtain ⟨hd,hl,hr⟩ := reverse_fixed_top_gap (evenDriver L S Q B F U R c x) Δ v hv hgap
  refine ⟨hd,hl,?_⟩
  change X^v ∣ ((evenDriver L S Q B F U R c x) + Δ).reverse -
    (evenDriver L S Q B F U R c x).reverse
  rw [hr,add_sub_cancel_left]
  exact dvd_mul_right _ _


end Arithmetic

/-- A two-bin packing lemma with the sharp `3/2` sufficient budget.
    The lower bound on each weight is satisfied by prime degrees. -/
theorem two_bins_of_three_halves_budget {ι : Type*} (s : Finset ι) (w : ι → ℕ)
    (cap : ℕ) (hpos : ∀ i ∈ s, 0 < w i) (hcap : ∀ i ∈ s, w i ≤ cap)
    (hsum : 2 * (∑ i ∈ s, w i) ≤ 3 * cap) :
    ∃ a b : Finset ι, Disjoint a b ∧ a ∪ b = s ∧
      (∑ i ∈ a, w i) ≤ cap ∧ (∑ i ∈ b, w i) ≤ cap := by
  classical
  let good := s.powerset.filter (fun a => ∑ i ∈ a, w i ≤ cap)
  have hgood : good.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image good (fun a => ∑ i ∈ a, w i) hgood
  have hsub := mem_powerset.mp (mem_filter.mp ha).1
  have hca := (mem_filter.mp ha).2
  let b := s \ a
  have hd : Disjoint a b := Finset.disjoint_left.mpr (fun _ ha' hb' => (mem_sdiff.mp hb').2 ha')
  have hab : a ∪ b = s := union_sdiff_of_subset hsub
  refine ⟨a,b,hd,hab,hca,?_⟩
  have htotal : ∑ i ∈ a, w i + ∑ i ∈ b, w i = ∑ i ∈ s, w i := by rw [←sum_union hd,hab]
  by_contra! hcb
  have habsm : ∀ i ∈ b, cap < (∑ j ∈ a, w j) + w i := by
    intro i hi
    have hia := (mem_sdiff.mp hi).2
    have his := (mem_sdiff.mp hi).1
    by_contra! hi'
    have hk : insert i a ∈ good := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset his hsub), by rw [sum_insert hia]; omega⟩
    have hm := hmax _ hk
    rw [sum_insert hia] at hm
    exact (hpos i his).not_ge (by omega)
  have hbcard : 1 < b.card := by
    by_contra! hb
    have hsum' : ∑ i ∈ b, w i ≤ ∑ _i ∈ b, cap :=
      sum_le_sum (fun i hi => hcap i (mem_sdiff.mp hi).1)
    rw [sum_const,nsmul_eq_mul] at hsum'
    have ht : b.card * cap ≤ cap := by simpa only [one_mul] using Nat.mul_le_mul_right cap hb
    exact hcb.not_ge (hsum'.trans ht)
  obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp hbcard
  have hp : w i + w j ≤ ∑ k ∈ b, w k := by
    calc
      _ = ∑ k ∈ {i,j}, w k := by simp [hne]
      _ ≤ _ := sum_le_sum_of_subset (insert_subset hi (singleton_subset_iff.mpr hj))
  have hbig_i := habsm i hi
  have hbig_j := habsm j hj
  omega

end SuperPolyChar2.Part51VdC
