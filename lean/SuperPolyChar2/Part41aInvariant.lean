import SuperPolyChar2.Part32b2GenLamVdCEngine
import SuperPolyChar2.Part39aWitnessVariance

/-! # Removing an invariant pole indicator before subgroup differencing -/

namespace SuperPolyChar2.Part41a

open Finset Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open SuperPolyChar2.Part39a
open scoped Classical

section Pole

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The physical pole-free predicate for the upstream local character. -/
def offPole (P : K[X]) (U : Finset K[X]) (x : K[X] × K[X]) : Prop :=
  ∀ u ∈ U, ¬ P ∣ frobNormMapK x + u

omit [Fintype K] in
theorem offPole_shift {P : K[X]} {U : Finset K[X]} {h : K[X] × K[X]} (hh : P ∣ frobNormMapK h)
    (x : K[X] × K[X]) : offPole P U (x+h) ↔ offPole P U x := by
  unfold offPole
  simp_rw [frobNormMapK_add]
  apply forall_congr'
  intro u
  rw [show frobNormMapK x + frobNormMapK h + u = frobNormMapK h + (frobNormMapK x + u) by ring,
    dvd_add_right hh]

/-- The unit-valued extension of the actual simple-prime phase, also for
linear primes. Pole points have the constant value one. -/
noncomputable def extendedLocal (P M : K[X]) (U : Finset K[X]) (x : K[X] × K[X]) : ℤ :=
  if offPole P U x then chiMultiPK M U P x else 1

private theorem deltaList_ite_invariant {G : Type*} [Add G] (p : G → Prop) [DecidablePred p]
    (ds : List G) (hp : ∀ h ∈ ds, ∀ x, p (x+h) ↔ p x) (f g : G → ℤ) (x : G) :
    deltaList ds (fun x => if p x then f x else g x) x =
      if p x then deltaList ds f x else deltaList ds g x := by
  induction ds generalizing f g x with
  | nil => rfl
  | cons h ds ih =>
    simp only [deltaList]
    have hfun : deltaOne h (fun y => if p y then f y else g y) =
        fun y => if p y then deltaOne h f y else deltaOne h g y := by
      ext y; simp only [deltaOne,hp h (List.mem_cons_self ..) y]; split_ifs <;> rfl
    rw [hfun,ih (fun d hd => hp d (List.mem_cons_of_mem _ hd))]

theorem extendedLocal_three {P M : K[X]} (hp : Irreducible P) (U : Finset K[X])
    {h₁ h₂ h₃ : K[X] × K[X]} (h₁P : P ∣ frobNormMapK h₁)
    (h₂P : P ∣ frobNormMapK h₂) (h₃P : P ∣ frobNormMapK h₃) (x : K[X] × K[X]) :
    deltaList [h₁,h₂,h₃] (extendedLocal P M U) x = 1 := by
  classical
  unfold extendedLocal
  rw [deltaList_ite_invariant]
  · rw [lem_3step_cubic_annihilation_local_plain_Fq hp h₁P h₂P h₃P x]
    by_cases h : offPole P U x
    · have h' : ∀ u ∈ U, ¬ P ∣ frobNormMapK x+u := h
      rw [ite_eq_left h,ite_eq_left h']
    · simp [h,deltaList,deltaOne]
  · intro h hh x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl | rfl | rfl <;> apply offPole_shift <;> assumption

theorem chiMultiPK_eq_poleMask_mul_extended {P M : K[X]} (hp : Irreducible P) (U : Finset K[X])
    (x : K[X] × K[X]) :
    chiMultiPK M U P x = (if offPole P U x then (1:ℤ) else 0)*extendedLocal P M U x := by
  classical
  by_cases h : offPole P U x
  · simp [extendedLocal,h]
  · rw [ite_eq_right h,zero_mul]
    let _ : Fact (Irreducible P) := ⟨hp⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    unfold chiMultiPK
    rw [dite_eq_left hp]
    unfold chiMultiPKaux
    rw [ite_eq_left]
    rw [poleCoordK_mem_poleSetK_iff]
    simpa [offPole] using h

theorem abs_extendedLocal {P M : K[X]} (hp : Irreducible P) (U : Finset K[X])
    (x : K[X] × K[X]) : |extendedLocal P M U x| = 1 := by
  classical
  unfold extendedLocal
  split_ifs with h
  · let _ : Fact (Irreducible P) := ⟨hp⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    have h' : poleCoordK P x ∉ poleSetK P U := by
      rw [poleCoordK_mem_poleSetK_iff]; simpa [offPole] using h
    unfold chiMultiPK; rw [dite_eq_left hp]
    unfold chiMultiPKaux
    rw [ite_eq_right h',abs_signZ2_K]
  · simp

end Pole

section Mean

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable local instance binSubgroupFintype (H : AddSubgroup G) : Fintype H := Fintype.ofFinite H

private theorem avg_comm {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    wAvg (fun x => wAvg (f x)) = wAvg (fun y => wAvg (fun x => f x y)) := by
  simp only [wAvg,←Finset.sum_div,div_div]
  rw [Finset.sum_comm,mul_comm]

private theorem avg_sq_le {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (wAvg f)^2 ≤ wAvg (fun x => (f x)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset X) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  have hN : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [wAvg,wAvg,div_pow,div_le_div_iff₀ (pow_pos hN _) hN]
  nlinarith only [mul_le_mul_of_nonneg_right h hN.le]

theorem mean_mono {X : Type*} [Fintype X] {f g : X → ℝ} (hle : ∀ x, f x ≤ g x) :
    wAvg f ≤ wAvg g := div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => hle x)) (Nat.cast_nonneg _)

/-- A real factor of absolute value at most one which is constant on the
cosets of H is removed without an exceptional-set error or an absolute value
inside the average on the right. -/
theorem invariant_subgroup_cs (H : AddSubgroup G) (I f : G → ℝ) (hI : ∀ x, |I x| ≤ 1)
    (hInv : ∀ x (h:H), I (x+h.1) = I x) :
    (wAvg (fun x => I x*f x))^2 ≤ wAvg (fun h:H => wAvg (deltaOneR h.1 f)) := by
  classical
  let L (x : G) := wAvg (fun h:H => f (x+h.1))
  have hperiod (x : G) (h : H) : L (x+h.1)=L x := by
    unfold L wAvg
    congr 1
    apply Fintype.sum_equiv (Equiv.addLeft h)
    intro a; change f (x+h.1+a.1)=f (x+(h.1+a.1)); rw [add_assoc]
  have hshift (F : G → ℝ) (h : H) : wAvg (fun x => F (x+h.1)) = wAvg F := by
    unfold wAvg; congr 1; exact Fintype.sum_equiv (Equiv.addRight h.1) _ _ (fun _ => rfl)
  have heq (W : G → ℝ) (hw : ∀ x (h:H), W (x+h.1) = W x) :
      wAvg (fun x => W x*f x) = wAvg (fun x => W x*L x) := by
    have he (x : G) : W x * L x = wAvg (fun h:H => W x*f (x+h.1)) := by
      simp only [L,wAvg,←mul_div_assoc,Finset.mul_sum]
    simp_rw [he]
    rw [avg_comm]
    have hx (h:H) : wAvg (fun x => W x*f (x+h.1)) = wAvg (fun x => W x*f x) := by
      simpa only [hw] using hshift (fun x => W x*f x) h
    simp_rw [hx]
    simp [wAvg]
  rw [heq I hInv]
  apply (avg_sq_le _).trans
  have hsq (x : G) : (I x*L x)^2 ≤ (L x)^2 := by
    rw [mul_pow]
    have hle : I x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hI x,abs_nonneg (I x)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle (sq_nonneg (L x))
  apply (mean_mono hsq).trans_eq
  have hx := heq L hperiod
  simp only [←sq] at hx
  rw [←hx]
  rw [avg_comm]
  unfold deltaOneR
  apply congrArg wAvg
  funext x
  simp only [L,wAvg,mul_comm (f x),div_mul_eq_mul_div,Finset.sum_mul]

private theorem cs_step (H : AddSubgroup G) (f : G → ℝ) :
    (wAvg f)^2 ≤ wAvg (fun h:H => wAvg (deltaOneR h.1 f)) := by
  simpa only [one_mul] using invariant_subgroup_cs H (fun _ => 1) f (by intro; norm_num) (by intros; rfl)

/-- Three differences along a bin, with the indicator removed at the first
step. The terminal average is signed. -/
theorem invariant_three_step (H : AddSubgroup G) (I f : G → ℝ) (hI : ∀ x, |I x| ≤ 1)
    (hInv : ∀ x (h:H), I (x+h.1) = I x) :
    (wAvg (fun x => I x*f x))^8 ≤
      wAvg (fun a:H => wAvg (fun b:H => wAvg (fun c:H =>
        wAvg (deltaListR [a.1,b.1,c.1] f)))) := by
  have e₁ := invariant_subgroup_cs H I f hI hInv
  have e₂ := (pow_le_pow_left₀ (sq_nonneg _) e₁ 2).trans
    ((avg_sq_le _).trans (mean_mono (fun a:H => cs_step H (deltaOneR a.1 f))))
  have e₃ := (pow_le_pow_left₀ (sq_nonneg _) e₂ 2).trans
    ((avg_sq_le _).trans (mean_mono (fun a:H => (avg_sq_le _).trans
      (mean_mono (fun b:H => cs_step H (deltaOneR b.1 (deltaOneR a.1 f)))))))
  simpa only [←pow_mul,deltaListR] using e₃

theorem delta_product {A : Type*} [Add A] (ds : List A) (f g : A → ℝ) (x : A) :
    deltaListR ds (fun y => f y*g y) x = deltaListR ds f x * deltaListR ds g x := by
  induction ds generalizing f g x with
  | nil => rfl
  | cons d ds ih =>
    have e : deltaOneR d (fun y => f y*g y) = fun y => deltaOneR d f y*deltaOneR d g y := by
      funext y; dsimp [deltaOneR]; ring
    simp only [deltaListR,e,ih]

theorem delta_append {A : Type*} [Add A] (xs ys : List A) (f : A → ℝ) :
    deltaListR (xs++ys) f = deltaListR ys (deltaListR xs f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons h xs ih => exact ih (deltaOneR h f)

omit [Fintype G] in
private theorem diff_comm (u v : G) (f : G → ℝ) :
    deltaOneR u (deltaOneR v f) = deltaOneR v (deltaOneR u f) := by
  funext x
  simp only [deltaOneR,show x+u+v=x+v+u by abel]
  ring

omit [Fintype G] in
theorem delta_commute (xs ys : List G) (f : G → ℝ) :
    deltaListR xs (deltaListR ys f) = deltaListR ys (deltaListR xs f) := by
  have step (u : G) (ds : List G) (g : G → ℝ) :
      deltaOneR u (deltaListR ds g) = deltaListR ds (deltaOneR u g) := by
    induction ds generalizing g with
    | nil => rfl
    | cons v ds ih => rw [deltaListR,deltaListR,ih,diff_comm]
  induction xs generalizing f with
  | nil => rfl
  | cons u xs ih => rw [deltaListR,deltaListR,step,ih]

omit [Fintype G] in
theorem delta_invariant (H : AddSubgroup G) (ds : List G) (f : G → ℝ)
    (hi : ∀ x (h:H), f (x+h.1) = f x) (x : G) (h : H) :
    deltaListR ds f (x+h.1) = deltaListR ds f x := by
  induction ds generalizing f x with
  | nil => exact hi x h
  | cons u ds ih =>
    apply ih
    intro x h
    simp only [deltaOneR,hi,show x+h.1+u=x+u+h.1 by abel]

omit [Fintype G] in
theorem delta_abs_le (ds : List G) (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∀ x, |deltaListR ds f x| ≤ 1 := by
  induction ds generalizing f with
  | nil => exact hf
  | cons h ds ih =>
    apply ih
    intro x
    rw [deltaOneR,abs_mul]
    exact (mul_le_mul (hf x) (hf (x+h)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

omit [Fintype G] in
private theorem delta_one (ds : List G) : deltaListR ds (fun _ : G => 1) = fun _ => 1 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have e : deltaOneR d (fun _ : G => 1) = fun _ => 1 := by funext; simp [deltaOneR]
    simpa only [deltaListR,e] using ih

/-- A subgroup, its bounded invariant mask, and its unit phase killed by
three differences. Different bins need not have disjoint supports. -/
structure Bin (G : Type*) [AddCommGroup G] where
  subgroup : AddSubgroup G
  mask : G → ℝ
  phase : G → ℝ
  mask_abs : ∀ x, |mask x| ≤ 1
  mask_inv : ∀ x (h:subgroup), mask (x+h.1) = mask x
  phase_cube : ∀ a b c : subgroup, deltaListR [a.1,b.1,c.1] phase = fun _ => 1

def withBins : List (Bin G) → (G → ℝ) → G → ℝ
  | [], f => f
  | b::bs, f => fun x => b.mask x*(b.phase x * withBins bs f x)

noncomputable def boxMean : List (Bin G) → List G → (G → ℝ) → ℝ
  | [], ds, f => wAvg (deltaListR ds f)
  | b::bs, ds, f => wAvg (fun u : b.subgroup => wAvg (fun v : b.subgroup =>
      wAvg (fun w : b.subgroup => boxMean bs (ds++[u.1,v.1,w.1]) f)))

private theorem eighth_mean_le {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (wAvg f)^8 ≤ wAvg (fun x => f x ^ 8) := by
  have h₂ := avg_sq_le f
  have h₄ := (pow_le_pow_left₀ (sq_nonneg _) h₂ 2).trans (avg_sq_le _)
  have h₈ := (pow_le_pow_left₀ (sq_nonneg _) h₄ 2).trans (avg_sq_le _)
  simpa only [←pow_mul] using h₈

private theorem power_mean_le {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) (t : ℕ) :
    (wAvg f)^(8^t) ≤ wAvg (fun x => f x^(8^t)) := by
  induction t generalizing f with
  | zero => simp
  | succ t ih =>
    rw [show 8^(t+1) = 8*(8^t) by rw [pow_succ,Nat.mul_comm]]
    simp only [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (eighth_mean_le f) _).trans (ih _)

/-- Exact multibin removal, with previous differences allowed. The right
side involves only the final factor, with three independent shifts per bin. -/
theorem remove_invariant_bins (bs : List (Bin G)) (ds : List G) (f : G → ℝ) :
    (wAvg (deltaListR ds (withBins bs f)))^(8^bs.length) ≤ boxMean bs ds f := by
  induction bs generalizing ds with
  | nil => simp [withBins,boxMean]
  | cons b bs ih =>
    let k := 8^bs.length
    let G₀ := withBins bs f
    let F := fun x => deltaListR ds b.phase x * deltaListR ds G₀ x
    have hstep := invariant_three_step b.subgroup (deltaListR ds b.mask) F
      (delta_abs_le ds b.mask b.mask_abs) (delta_invariant b.subgroup ds b.mask b.mask_inv)
    have he (u v w : b.subgroup) :
        deltaListR [u.1,v.1,w.1] F = deltaListR (ds++[u.1,v.1,w.1]) G₀ := by
      funext x
      rw [show F = (fun x => deltaListR ds b.phase x * deltaListR ds G₀ x) by rfl,
        delta_product,delta_commute [u.1,v.1,w.1] ds b.phase,b.phase_cube,delta_one,one_mul,delta_append]
    simp_rw [he] at hstep
    have hrepr : deltaListR ds (withBins (b::bs) f) =
        fun x => deltaListR ds b.mask x * F x := by
      funext x; change deltaListR ds (fun y => b.mask y*(b.phase y * G₀ y)) x = _
      rw [delta_product,delta_product]
    rw [hrepr,List.length_cons,show 8^(bs.length+1)=8*k by dsimp only [k]; rw [pow_succ,Nat.mul_comm],pow_mul]
    apply (pow_le_pow_left₀ (by positivity) hstep k).trans
    apply (power_mean_le _ bs.length).trans
    apply mean_mono; intro u
    apply (power_mean_le _ bs.length).trans
    apply mean_mono; intro v
    apply (power_mean_le _ bs.length).trans
    exact mean_mono (fun w => ih (ds++[u.1,v.1,w.1]))

private noncomputable def listMean : List (AddSubgroup G) → List G → (List G → ℝ) → ℝ
  | [], ds, f => f ds
  | H::Hs, ds, f => wAvg (fun u : H => listMean Hs (ds++[u.1]) f)

private theorem listMean_mono (Hs : List (AddSubgroup G)) (ds : List G) {f g : List G → ℝ}
    (h : ∀ x, f x ≤ g x) : listMean Hs ds f ≤ listMean Hs ds g := by
  induction Hs generalizing ds with
  | nil => exact h ds
  | cons H Hs ih => exact mean_mono (fun u : H => ih (ds++[u.1]))

def binDirs (bs : List (Bin G)) : List (AddSubgroup G) :=
  bs.flatMap (fun b => [b.subgroup,b.subgroup,b.subgroup])

private theorem boxMean_eq_listMean (bs : List (Bin G)) (ds : List G) (f : G → ℝ) :
    boxMean bs ds f = listMean (binDirs bs) ds (fun l => wAvg (deltaListR l f)) := by
  induction bs generalizing ds with
  | nil => rfl
  | cons b bs ih => simp [binDirs,boxMean,listMean,ih]

private theorem listMean_eq [DecidableEq G] (Hs : List (AddSubgroup G)) (ds : List G) (f : List G → ℝ) :
    listMean Hs ds f = (Hs.map (fun Y => (1:ℝ)/(subgroupCard Y:ℝ))).prod *
      ∑ t ∈ listProd Hs, f (ds++t) := by
  classical
  induction Hs generalizing ds with
  | nil => simp [listMean,listProd]
  | cons H Hs ih =>
    simp only [listMean,wAvg,ih,List.map_cons,List.prod_cons,sum_listProd_cons]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    let W := (Hs.map (fun Y => (1:ℝ)/(subgroupCard Y:ℝ))).prod
    let A (u:G) := ∑ t ∈ listProd Hs, f (ds++u::t)
    change (∑ u:H, W * A u.1)/_ = (1/_*W) * ∑ u ∈_, A u
    rw [←Finset.mul_sum, ←Finset.sum_subtype (Finset.univ.filter (· ∈ H)) (fun _ => by simp) A]
    have hcard : subgroupCard H = Fintype.card H := by
      rw [subgroupCard_eq_fintype_card]
      exact congrArg (@Fintype.card H) (Subsingleton.elim _ _)
    rw [hcard]; ring

/-- The absolute terminal form, normalized over the full product of the
three directions from every bin. It includes the empty list of bins. -/
theorem bins_bound [DecidableEq G] (bs : List (Bin G)) (f : G → ℝ) :
    |wAvg (withBins bs f)|^(8^bs.length) ≤
      ((bs.flatMap (fun b => [b.subgroup,b.subgroup,b.subgroup])).map
        (fun Y => (1:ℝ)/(subgroupCard Y:ℝ))).prod *
      ∑ ds ∈ listProd (bs.flatMap (fun b => [b.subgroup,b.subgroup,b.subgroup])), |wAvg (deltaListR ds f)| := by
  calc
    _ ≤ listMean (binDirs bs) [] (fun ds => |wAvg (deltaListR ds f)|) := by
      cases bs with
      | nil => simp [withBins,binDirs,listMean,deltaListR]
      | cons b bs =>
        have he : Even (8^(b::bs).length) := by
          rw [List.length_cons,pow_succ]
          exact (by decide : Even 8).mul_left _
        rw [he.pow_abs]
        apply (remove_invariant_bins (b::bs) [] f).trans
        rw [boxMean_eq_listMean]
        exact listMean_mono _ _ (fun _ => le_abs_self _)
    _ = _ := by
      simpa only [List.nil_append,binDirs] using
        listMean_eq (binDirs bs) [] (fun ds => |wAvg (deltaListR ds f)|)

/-- The first subgroup acts on the frozen factor, followed by three
directions for each bin. This is the exact shift distribution of the
two-coordinate Walsh terminal. -/
theorem first_bin_bound [DecidableEq G] (H : AddSubgroup G) (I : G → ℝ)
    (hI : ∀ x, |I x| ≤ 1) (hi : ∀ x (h:H), I (x+h.1)=I x)
    (bs : List (Bin G)) (f : G → ℝ) :
    |wAvg (fun x => I x * withBins bs f x)|^(2*8^bs.length) ≤
      ((H::binDirs bs).map (fun Y => (1:ℝ)/(subgroupCard Y:ℝ))).prod *
        ∑ ds ∈ listProd (H::binDirs bs), |wAvg (deltaListR ds f)| := by
  classical
  rw [pow_mul,sq_abs]
  apply (pow_le_pow_left₀ (sq_nonneg _) (invariant_subgroup_cs H I _ hI hi) _).trans
  apply (power_mean_le _ bs.length).trans
  have h (u:H) : (wAvg (deltaOneR u.1 (withBins bs f)))^(8^bs.length) ≤
      listMean (binDirs bs) [u.1] (fun ds => |wAvg (deltaListR ds f)|) := by
    apply (remove_invariant_bins bs [u.1] f).trans
    rw [boxMean_eq_listMean]
    exact listMean_mono _ _ (fun _ => le_abs_self _)
  apply (mean_mono h).trans_eq
  simpa only [listMean,List.nil_append] using
    listMean_eq (H::binDirs bs) [] (fun ds => |wAvg (deltaListR ds f)|)

end Mean

section ArithmeticBin

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The input polynomial ranges over all polynomials of degree less than m.
Translations in this subgroup preserve every residue modulo a divisor of B. -/
def binSubgroup (m : ℕ) (B : K[X]) : AddSubgroup (degreeLT K m) where
  carrier := {x | B ∣ x.1}
  zero_mem' := dvd_zero _
  add_mem' := fun h₁ h₂ => dvd_add h₁ h₂
  neg_mem' := fun hx => dvd_neg.mpr hx

/-- A factor is indexed by a row as well as a prime, so distinct rows at
the same simple prime are accommodated. -/
structure PrimeFactor (K : Type*) [Field K] where
  prime : K[X]
  conductor : K[X]
  shifts : Finset K[X]
  slope : K[X]
  offset : K[X]
  irreducible : Irreducible prime

noncomputable def localArg (j : PrimeFactor K) (x : K[X]) : K[X] × K[X] :=
  splitPairK (j.offset+j.slope*x)

private theorem delta_affine_reindex {G L : Type*} [Add G] [Add L] (A D : G → L)
    (hA : ∀ x h, A (x+h) = A x + D h) (ds : List G) (f : L → ℤ) (x : G) :
    deltaList ds (fun x => f (A x)) x = deltaList (ds.map D) f (A x) := by
  induction ds generalizing f x with
  | nil => rfl
  | cons h ds ih =>
    have e : deltaOne h (fun x => f (A x)) = fun x => deltaOne (D h) f (A x) := by
      funext y; simp [deltaOne,hA]
    simp only [deltaList_cons,List.map_cons,e,ih]

private theorem localArg_add (j : PrimeFactor K) (x h : K[X]) :
    localArg j (x+h) = localArg j x + splitPairK (j.slope*h) := by
  simp only [localArg,mul_add,←add_assoc,splitPairK_add]

private theorem delta_prod {G ι : Type*} [Add G] (ds : List G) (s : Finset ι)
    (f : ι → G → ℝ) (x : G) :
    deltaListR ds (fun y => ∏ i ∈ s, f i y) x = ∏ i ∈ s, deltaListR ds (f i) x := by
  classical
  induction ds generalizing f x with
  | nil => rfl
  | cons h ds ih =>
    have e : deltaOneR h (fun y => ∏ i ∈ s, f i y) = fun y => ∏ i ∈ s, deltaOneR h (f i) y := by
      funext y; simp only [deltaOneR,Finset.prod_mul_distrib]
    simp only [deltaListR,e,ih]

noncomputable local instance polynomialBoxFintype (m : ℕ) : Fintype (degreeLT K m) := fintypeDegreeLTK K m

/-- Assemble the subgroup, masks and extended phases corresponding to one
polynomial bin. No coprimality between different rows is required. -/
noncomputable def polynomialBin {ι : Type*} (m : ℕ) (B : K[X]) (s : Finset ι)
    (F : ι → PrimeFactor K) (hB : ∀ i ∈ s, (F i).prime ∣ B) : Bin (degreeLT K m) where
  subgroup := binSubgroup m B
  mask x := ∏ i ∈ s, if offPole (F i).prime (F i).shifts (localArg (F i) x.1) then (1:ℝ) else 0
  phase x := ∏ i ∈ s, (extendedLocal (F i).prime (F i).conductor (F i).shifts (localArg (F i) x.1) : ℝ)
  mask_abs x := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => by split_ifs <;> norm_num)
  mask_inv x h := by
    apply Finset.prod_congr rfl
    intro i hi
    have hd : (F i).prime ∣ (F i).slope * h.1.1 := dvd_mul_of_dvd_right (dvd_trans (hB i hi) h.2) _
    have hfn : (F i).prime ∣ frobNormMapK (splitPairK ((F i).slope*h.1.1)) := by
      rwa [frobNormMapK_splitPairK]
    change (if offPole _ _ (localArg (F i) (x.1+h.1.1)) then _ else _) = _
    rw [localArg_add,offPole_shift hfn]
  phase_cube a b c := by
    funext x
    rw [delta_prod]
    apply Finset.prod_eq_one
    intro i hi
    let f := F i
    let lin (y : degreeLT K m) := splitPairK (f.slope*y.1)
    have htrans (y z : degreeLT K m) : localArg f (y+z).1 = localArg f y.1 + lin z :=
      localArg_add f y.1 z.1
    have hd (y : binSubgroup m B) : f.prime ∣ frobNormMapK (lin y.1) := by
      rw [show lin y.1=splitPairK (f.slope*y.1.1) by rfl,frobNormMapK_splitPairK]
      exact dvd_mul_of_dvd_right (dvd_trans (hB i hi) y.2) _
    rw [deltaListR_intCast, delta_affine_reindex (fun y : degreeLT K m => localArg f y.1) lin htrans]
    simp only [List.map_cons,List.map_nil]
    exact_mod_cast extendedLocal_three (M := f.conductor) f.irreducible f.shifts (hd a) (hd b) (hd c)
      (localArg f x.1)

/-- Restoring the original (zero at a pole) factors is an exact identity. -/
theorem polynomialBin_factorization {ι : Type*} (m : ℕ) (B : K[X]) (s : Finset ι)
    (F : ι → PrimeFactor K) (hB : ∀ i ∈ s, (F i).prime ∣ B) (x : degreeLT K m) :
    (polynomialBin m B s F hB).mask x * (polynomialBin m B s F hB).phase x =
      ∏ i ∈ s, (chiMultiPK (F i).conductor (F i).shifts (F i).prime (localArg (F i) x.1) : ℝ) := by
  classical
  change (∏ i ∈ s, _) * (∏ i ∈ s, _) = _
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [chiMultiPK_eq_poleMask_mul_extended (F i).irreducible,Int.cast_mul]
  split_ifs <;> simp

end ArithmeticBin

section TwoDimensional

open Char2Chowla.Part27a2A Char2Chowla.Part27a2B Char2Chowla.Part27b1
open SuperPolyChar2.Part32b

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private noncomputable def genArg (D : GenLamFibreSplitDataK K) (P : K[X]) (x : GBoxK K D.α D.β) :=
  genLamAffineK (D.compLam P) (D.compCaff P) (D.x₀ + gboxValK x)

private noncomputable def genShift (D : GenLamFibreSplitDataK K) (P : K[X]) (x : GBoxK K D.α D.β) :=
  genLamLinearK (D.compLam P) (gboxValK x)

private theorem genArg_add (D : GenLamFibreSplitDataK K) (P : K[X]) (x y : GBoxK K D.α D.β) :
    genArg D P (x+y) = genArg D P x + genShift D P y := by
  rw [genArg,gboxValK_add,←add_assoc,genLamAffineK_add]; rfl

private theorem genShift_dvd (D : GenLamFibreSplitDataK K) (r : Fin D.t)
    {P : K[X]} (hP : P ∈ irredSuppK (D.B r)) (y : subgroupFNK D.α D.β (D.B r)) :
    P ∣ frobNormMapK (genShift D P y.1) := by
  rw [genShift,frobNormMapK_genLamLinearK]
  exact dvd_mul_of_dvd_right (dvd_trans ((mem_irredSuppK_iff (D.hBm r).ne_zero).mp hP).2.2 y.2) _

/-- The exact bin in the two-coordinate Walsh engine. Its subgroup agrees
definitionally with the subgroup in the existing stabilization estimate. -/
noncomputable def genLamBin (D : GenLamFibreSplitDataK K) (r : Fin D.t) : Bin (GBoxK K D.α D.β) where
  subgroup := subgroupFNK D.α D.β (D.B r)
  mask x := ∏ P ∈ irredSuppK (D.B r), if offPole P (D.compU P) (genArg D P x) then (1:ℝ) else 0
  phase x := ∏ P ∈ irredSuppK (D.B r), (extendedLocal P (D.compM P) (D.compU P) (genArg D P x) : ℝ)
  mask_abs x := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => by split_ifs <;> norm_num)
  mask_inv x y := by
    apply Finset.prod_congr rfl
    intro P hP
    rw [genArg_add,offPole_shift (genShift_dvd D r hP y)]
  phase_cube a b c := by
    funext x; rw [delta_prod]
    apply Finset.prod_eq_one
    intro P hP
    rw [deltaListR_intCast,delta_affine_reindex (genArg D P) (genShift D P) (genArg_add D P)]
    simp only [List.map_cons,List.map_nil]
    exact_mod_cast extendedLocal_three (M := D.compM P) (irreducible_of_mem_irredSuppK hP)
      (D.compU P) (genShift_dvd D r hP a) (genShift_dvd D r hP b) (genShift_dvd D r hP c) (genArg D P x)

theorem genLamBin_factorization (D : GenLamFibreSplitDataK K) (r : Fin D.t) (x : GBoxK K D.α D.β) :
    (genLamBin D r).mask x * (genLamBin D r).phase x =
      (chiProdK_genLam D.compLam D.compCaff D.compM D.compU (D.B r) (D.x₀ + gboxValK x) : ℝ) := by
  change (∏ P ∈ irredSuppK (D.B r), _) * (∏ P ∈ irredSuppK (D.B r), _) = _
  rw [←Finset.prod_mul_distrib,chiProdK_genLam,Int.cast_prod]
  apply Finset.prod_congr rfl
  intro P hP
  rw [chiMultiPK_genLam,chiMultiPK_eq_poleMask_mul_extended (irreducible_of_mem_irredSuppK hP),Int.cast_mul]
  unfold genArg
  split_ifs <;> simp

private theorem withBins_eq (D : GenLamFibreSplitDataK K) (rs : List (Fin D.t))
    (f : GBoxK K D.α D.β → ℝ) (x : GBoxK K D.α D.β) :
    withBins (rs.map (genLamBin D)) f x =
      (rs.map (fun r => (chiProdK_genLam D.compLam D.compCaff D.compM D.compU (D.B r)
        (D.x₀ + gboxValK x) : ℝ))).prod * f x := by
  induction rs with
  | nil => simp [withBins]
  | cons r rs ih =>
    simp only [List.map_cons,List.prod_cons,withBins,ih]
    rw [←mul_assoc ((genLamBin D r).mask x),genLamBin_factorization]
    ring

theorem walsh_cube_constant {G : Type*} [AddCommGroup G] (χ : G →+ ZMod 2)
    {ds : List G} (hne : ds ≠ []) :
    ∃ s : ℤ, |s|=1 ∧ deltaList ds (fun x => Char2Chowla.Part1.signZ2 (χ x)) = fun _ => s := by
  cases ds with
  | nil => exact False.elim (hne rfl)
  | cons h ds =>
    have hc (l : List G) (s : ℤ) (hs : |s|=1) :
        ∃ t : ℤ, |t|=1 ∧ deltaList l (fun _ => s) = fun _ => t := by
      induction l generalizing s with
      | nil => exact ⟨s,hs,rfl⟩
      | cons a l ih => exact ih (s*s) (by rw [abs_mul,hs,one_mul])
    have he : deltaOne h (fun x => Char2Chowla.Part1.signZ2 (χ x)) =
        fun _ => Char2Chowla.Part1.signZ2 (χ h) := by
      funext x; rw [deltaOne,← Char2Chowla.Part1.signZ2_add,map_add,←add_assoc,
        CharTwo.add_self_eq_zero,zero_add]
    rw [deltaList_cons,he]
    exact hc ds _ (abs_signZ2_K _)

/-- Two-dimensional Walsh completion with exact removal of all bin
indicators, uniform in the additive twist. -/
theorem genLam_zero_pole_walsh_bound (D : GenLamFibreSplitDataK K) (χ : (K[X] × K[X]) →+ ZMod 2) :
    (|(subBoxSumK_genLam_walsh D χ : ℝ)| / (qK K:ℝ)^D.mBox)^(2^D.kSteps) ≤
      Real.sqrt (D.diagTerm+D.divTerm+D.stabTerm+D.walshTerm) := by
  classical
  let _ : Fintype (GBoxK K D.α D.β) := fintypeGBoxK K D.α D.β
  let bs := (List.finRange D.t).map (genLamBin D)
  let H := subgroupRK D.α D.β D.R
  let I (g : GBoxK K D.α D.β) := (D.fR (D.x₀ + gboxValK g) : ℝ)
  let Q := chiProdK_genLam D.compLam D.compCaff D.compM D.compU D.Qstar
  let W (x : K[X] × K[X]) := Char2Chowla.Part1.signZ2 (χ x)
  let N x := W x * Q x
  let F (g : GBoxK K D.α D.β) := (N (D.x₀ + gboxValK g) : ℝ)
  have hs (f : (K[X] × K[X]) → ℝ) :
      (∑ g : GBoxK K D.α D.β, f (D.x₀+gboxValK g)) = ∑ x ∈ subBoxK D.α D.β D.x₀, f x := by
    unfold subBoxK
    rw [Finset.sum_image]
    · rfl
    · intro _ _ _ _ eq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst eq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd eq)))
  have hg : (Fintype.card (GBoxK K D.α D.β):ℝ) = (qK K:ℝ)^D.mBox := by
    change (@Fintype.card _ (fintypeGBoxK K D.α D.β):ℝ) = _
    unfold fintypeGBoxK GenLamFibreSplitDataK.mBox
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, ←pow_add]; exact_mod_cast rfl
  have hf : wAvg (fun x => I x * withBins bs F x) = (subBoxSumK_genLam_walsh D χ:ℝ)/(qK K:ℝ)^D.mBox := by
    rw [wAvg,hg]
    congr 1
    dsimp only [bs,I,F]
    simp_rw [withBins_eq,←Fin.prod_univ_def]
    rw [hs (fun x => (D.fR x:ℝ)*((∏ r : Fin D.t, (chiProdK_genLam D.compLam D.compCaff D.compM
      D.compU (D.B r) x:ℝ))*(N x:ℝ)))]
    unfold subBoxSumK_genLam_walsh N W Q; push_cast
    apply Finset.sum_congr rfl
    intro x _; ring
  have hI (x) : |I x| ≤ 1 := by dsimp [I]; exact_mod_cast D.hfR_abs _
  have hi (g : GBoxK K D.α D.β) (h:H) : I (g+h.1)=I g := by
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h.2
    unfold I
    have eq : D.x₀+gboxValK (g+h.1) =
        ((D.x₀+gboxValK g).1+D.R*a,(D.x₀+gboxValK g).2+D.R*b) := by
      ext <;> simp [gboxValK,ha,hb,add_assoc]
    rw [eq,D.hfR_inv]
  have hleaf (ds : List (GBoxK K D.α D.β)) :
      wAvg (deltaListR ds F) =
        (∑ x ∈ subBoxK D.α D.β D.x₀, (deltaList (ds.map gboxValK) N x : ℝ))/(qK K:ℝ)^D.mBox := by
    rw [wAvg,hg]; congr 1
    have eq (g) : deltaListR ds F g = (deltaList (ds.map gboxValK) N (D.x₀+gboxValK g):ℝ) := by
      rw [show F = (fun g => (N (D.x₀+gboxValK g):ℝ)) by rfl,deltaListR_intCast]
      rw [delta_affine_reindex (fun y : GBoxK K D.α D.β => D.x₀+gboxValK y) gboxValK
        (fun _ _ => by rw [gboxValK_add,add_assoc])]
    simp_rw [eq]; exact hs (fun x => (deltaList (ds.map gboxValK) N x : ℝ))
  have hdirs : binDirs bs = binSubgroupListK_genLam D := by
    simp [bs,binDirs,binSubgroupListK_genLam,genLamBin,List.flatMap_map]
  have he : 2*8^bs.length = 2^D.kSteps := by
    simp only [bs,List.length_map,List.length_finRange,GenLamFibreSplitDataK.kSteps,pow_succ,
      pow_mul,show (2:ℕ)^3=8 by decide,Nat.mul_comm 2]
  have hh := first_bin_bound H I hI hi bs F
  rw [hf,abs_div,abs_of_pos (pow_pos (qK_cast_pos (K := K)) _),he,hdirs] at hh
  simp_rw [hleaf] at hh
  refine hh.trans (le_of_eq ?_ |>.trans (Real.le_sqrt_of_sq_le (vdc_final_Qstar_genLam_K D)))
  congr 1
  apply Finset.sum_congr rfl
  intro ds hds
  have hn : ds.map gboxValK ≠ [] := by
    have e := mem_listProd_length hds
    intro h
    have h' := List.map_eq_nil_iff.mp h
    simp [h'] at e
  obtain ⟨s,hs,hc⟩ := walsh_cube_constant χ hn
  have eq (x) : (deltaList (ds.map gboxValK) N x : ℝ) = s * (deltaList (ds.map gboxValK) Q x : ℝ) := by
    dsimp only [N,W]; rw [deltaList_mul,hc,Int.cast_mul]
  simp_rw [eq]
  rw [←Finset.mul_sum,mul_div_assoc,abs_mul,← Int.cast_abs, hs,Int.cast_one,one_mul]

/-- Untwisted form of the exact-indicator two-dimensional bound. -/
theorem genLam_zero_pole_bound (D : GenLamFibreSplitDataK K) :
    (|(subBoxSumK_genLam D : ℝ)| / (qK K:ℝ)^D.mBox)^(2^D.kSteps) ≤
      Real.sqrt (D.diagTerm+D.divTerm+D.stabTerm+D.walshTerm) := by
  have eq : subBoxSumK_genLam_walsh D 0 = subBoxSumK_genLam D := by
    unfold subBoxSumK_genLam_walsh subBoxSumK_genLam
    simp only [AddMonoidHom.zero_apply,Char2Chowla.Part1.signZ2_zero,one_mul]
  rw [←eq]
  exact genLam_zero_pole_walsh_bound D 0

end TwoDimensional
end SuperPolyChar2.Part41a
