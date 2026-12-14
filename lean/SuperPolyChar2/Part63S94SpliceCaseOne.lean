import SuperPolyChar2.Part63S94SpliceLimit
import SuperPolyChar2.Part63S86CaseOneTuples

/-! Connect the actual Case 1 rough-prime tuple sum to the same fixed splice
and exact smooth-degree split as Case 2. A non-Simple row is absorbed by
the already checked square-thick divisor-pair tail. -/

namespace SuperPolyChar2.Part63.S94Splice
open Polynomial Finset Filter Part46f Part46h1 Part36b1b
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open S86CaseTwo
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K]

/-- The real strict cutoff and the natural `ceil` cutoff remove exactly
the same primes, retaining full multiplicities on the small part. -/
theorem smoothPart_eq_cofactor {y : ℝ} {F : K[X]} (fm : F.Monic)
    (Hs : S86.CaseOne.Simple ⌈y⌉₊ F) :
    smoothPart y F = S86.CaseOne.cofactor ⌈y⌉₊ F := by
  let R := S86.CaseOne.rough ⌈y⌉₊ F
  have rM : (∏ P∈R,P).Monic := monic_prod_of_monic _ _ (fun _ h =>
    (S86.CaseOne.rough_properties fm h).1)
  have r1 (P : K[X]) (hP : P∈R) : multK F P=1 := by
    have m := S86.CaseOne.rough_properties fm hP
    have ip := m.2.1.prime
    have hP' := (mem_filter.mp hP).1
    have p := multK_pos_of_mem_irredSuppK hP'
    have h : ¬ 2≤multK F P := fun t =>
      Hs P hP ((pow_dvd_iff_multK_le m.1 ip fm.ne_zero 2).mpr t)
    omega
  have R_eq : R = (irredSuppK F).filter (fun P => ¬ (P.natDegree:ℝ)<y) := by
    ext P
    simp only [R,S86.CaseOne.rough,mem_filter,Nat.ceil_le,not_lt]
  apply mul_right_cancel₀ rM.ne_zero
  rw [show S86.CaseOne.cofactor ⌈y⌉₊ F * (∏ P∈R,P)=F from S86.CaseOne.split _ fm]
  calc
    _ = smoothPart y F*(∏ P∈R,P^multK F P) := by
      congr 1
      apply prod_congr rfl
      intro Q hQ
      rw [r1 Q hQ,pow_one]
    _ = _ := by
      rw [R_eq, smoothPart, smoothSupport, prod_filter_mul_prod_filter_not]
      exact (monic_eq_prod_irredSuppK fm).symm

variable [Fintype K]
attribute [local instance] fintypeMonicDegK

private theorem entry_cap {x : ℝ} (hx : 20000<x) {n : ℕ} (hn : 0<n)
    {h F : K[X]} (fM : F.Monic) (fd : F.natDegree=n) :
    S86.CaseOne.entry x n h (fun G => |fixedGammaUnnormalized n G|) F ≤
      (n:ℝ)^2 * supBound collarSchwartz * supBound spliceSchwartz *
        ((monicDivisorsK F).card*(monicDivisorsK (F+h)).card) := by
  have xp : 0<x := (by norm_num : (0:ℝ)<20000).trans hx
  have x1 : 1≤x := (by norm_num : (1:ℝ)≤20000).trans hx.le
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have d1 : 1/x≤1 := (div_le_iff₀ xp).mpr (by simpa only [one_mul] using x1)
  have E := normalized_collar_abs hn fM fd (one_div_pos.mpr xp)
  rw [one_div_one_div, abs_div,abs_of_pos hn'] at E
  have f1 := schwartzMu_divisor_bound collarSchwartz ((1/x)*n) (n/2) F
  have f2 := schwartzMu_divisor_bound spliceSchwartz n 0 (F+h)
  have fcap : |movingSmoothCollar n (s86SmoothDegreeWeight x n) F| ≤
      (n:ℝ)*supBound collarSchwartz*(monicDivisorsK F).card := by
    have H := (mul_le_of_le_one_left (norm_nonneg _) d1).trans f1
    calc
      _ ≤ supBound collarSchwartz*(monicDivisorsK F).card*(n:ℝ) :=
        (div_le_iff₀ hn').mp (E.trans_le H)
      _ = _ := by ring
  have gcap : |fixedGammaUnnormalized n (F+h)| ≤
      (n:ℝ)*supBound spliceSchwartz*(monicDivisorsK (F+h)).card := by
    rw [fixedGammaUnnormalized,abs_mul,abs_of_pos hn',fixedGamma_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left f2 hn'.le
  calc
    _ ≤ ((n:ℝ)*supBound collarSchwartz*(monicDivisorsK F).card) *
      ((n:ℝ)*supBound spliceSchwartz*(monicDivisorsK (F+h)).card) := by
      unfold S86.CaseOne.entry
      exact mul_le_mul fcap gcap (abs_nonneg _) (mul_nonneg (mul_nonneg hn'.le (supBound_nonneg _)) (Nat.cast_nonneg _))
    _ = _ := by ring

variable [CharP K 2]

/-- An actual light row is counted by the tuple family, except that a
repeated rough prime sends it to the independently bounded exceptional
square-thick set. This is a finite bound with no asymptotic hypotheses. -/
theorem light_case_family_exception {x : ℝ} (hx : 20000<x) :
    ∃ D : ℝ, 0≤D ∧ ∀ (n : ℕ) (h : K[X]), 0<n → MovingPrimePower.Admissible n h →
      |movingGatedBracket n h (lightActualCollar x n) (fixedGammaUnnormalized n)| / s86MovingScale n h ≤
      (∑ F∈S86.CaseOne.family x n h, S86.CaseOne.entry x n h (fun G => |fixedGammaUnnormalized n G|) F) /
         s86MovingScale n h + D*(n:ℝ)^2*(qK K:ℝ)^(-(1/x)*n/4:ℝ) := by
  let δ := 1/x
  let A := supBound collarSchwartz
  let B := supBound spliceSchwartz
  have xp : 0<x := (by norm_num : (0:ℝ)<20000).trans hx
  have dp : 0<δ := one_div_pos.mpr xp
  have A0 : 0≤A := supBound_nonneg _
  have B0 : 0≤B := supBound_nonneg _
  obtain ⟨D,D0,ED⟩ := actual_exceptional_divisor_pair (K:=K) dp
  refine ⟨9*A*B*D,by positivity,?_⟩
  intro n h hn ha
  let S := s86MovingScale n h
  let σ := movingSingular h
  let q : ℝ := qK K
  let E := sqfullExceptional (K:=K) δ n
  let P := S86.CaseOne.family x n h
  let T := fun F : K[X] => S86.CaseOne.entry x n h (fun G => |fixedGammaUnnormalized n G|) F
  let τ := fun F : MonicDegK K n =>
    ((monicDivisorsK F.val).card:ℝ)*(monicDivisorsK (F.val+h)).card
  let L := fun F : MonicDegK K n => |if IsCoprime h F.val then
    lightActualCollar x n F.val * fixedGammaUnnormalized n (F.val+h) else 0|
  let C := (n:ℝ)^2*A*B
  have P0 (F : K[X]) : 0≤T F := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have T0 (F : MonicDegK K n) : 0≤C*τ F := by unfold C τ; positivity
  have row (F : MonicDegK K n) :
      L F ≤ (if F.val∈P then T F.val else 0) + (if F∈E then C*τ F else 0) := by
    have t1 : 0≤(if F.val∈P then T F.val else 0) := by split; exact P0 _; exact le_refl _
    have t2 : 0≤(if F∈E then C*τ F else 0) := by split <;> positivity
    by_cases g : IsCoprime h F.val
    · by_cases s : (2:ℝ)/5*n < ((smoothPart (δ*n) F.val).natDegree:ℝ)
      · have z : L F=0 := by simp [L,g,lightActualCollar,show 1/x=δ by rfl,s]
        rw [z]
        exact add_nonneg t1 t2
      · have eq : L F = T F.val := by
          simp [L,T,g,lightActualCollar,show 1/x=δ by rfl,s,S86.CaseOne.entry,abs_mul]
        rw [eq]
        by_cases ss : S86.CaseOne.Simple ⌈(n:ℝ)/x⌉₊ F.val
        · have ff : F.val∈P := by
            apply mem_filter.mpr
            refine ⟨mem_monic_layer.mpr F.prop,g,ss,?_⟩
            have id : (n:ℝ)/x = δ*n := by unfold δ; ring
            have ES : smoothPart (δ*n) F.val = S86.CaseOne.cofactor ⌈(n:ℝ)/x⌉₊ F.val := by
              rw [←id]
              exact smoothPart_eq_cofactor F.prop.1 ss
            have small : (5:ℝ)*(S86.CaseOne.cofactor ⌈(n:ℝ)/x⌉₊ F.val).natDegree ≤ 2*n := by
              rw [←ES]
              linarith only [le_of_not_gt s]
            exact_mod_cast small
          rw [ite_eq_left ff]
          exact le_add_of_nonneg_right t2
        · have fe : F∈E := by
            by_contra ff
            apply ss
            intro p hp hdiv
            have pro := S86.CaseOne.rough_properties F.prop.1 hp
            have pr := pro.2.1.prime
            have pp : δ*n≤p.natDegree := by
              rw [show δ*(n:ℝ)=(n:ℝ)/x by unfold δ; ring]
              exact Nat.ceil_le.mp pro.2.2.2
            have er := rough_repeat_exceptional F.prop.1.ne_zero pro.1 pr hdiv
              (mul_pos dp (by positivity)) pp
            exact ff (mem_filter.mpr ⟨mem_univ _,er⟩)
          rw [ite_eq_left fe]
          have hcap : T F.val≤C*τ F := entry_cap hx hn F.prop.1 F.prop.2
          exact hcap.trans (le_add_of_nonneg_left t1)
    · have z : L F=0 := by simp [L,g]
      rw [z]
      exact add_nonneg t1 t2
  have sumGood : (∑ F : MonicDegK K n, if F.val∈P then T F.val else 0) = ∑ F∈P,T F := by
    rw [←sum_filter]
    apply sum_bij (fun F _ => F.val)
    · intro F t
      exact (mem_filter.mp t).2
    · intro F _ G _ eq
      exact Subtype.ext eq
    · intro F t
      have fm := (mem_filter.mp t).1
      refine ⟨⟨F,mem_monic_layer.mp fm⟩,mem_filter.mpr ⟨mem_univ _,t⟩,rfl⟩
    · intros
      rfl
  have sumExc : (∑ F : MonicDegK K n, if F∈E then C*τ F else 0) = C*∑ F∈E,τ F := by
    rw [←sum_filter]
    have e : (univ.filter fun F : MonicDegK K n => F∈E)=E := by ext F; simp
    rw [e,←mul_sum]
  have mass := sum_le_sum (s:=univ) (fun F _=>row F)
  rw [sum_add_distrib,sumGood,sumExc] at mass
  have triangle : |movingGatedBracket n h (lightActualCollar x n) (fixedGammaUnnormalized n)| ≤
      (∑ F∈P,T F)+C*∑ F∈E,τ F := by
    unfold movingGatedBracket
    exact (abs_sum_le_sum_abs _ _).trans mass
  have Sp : 0<S := scale_pos ha
  have sig : (1:ℝ)/9≤σ := movingSingular_ge_ninth ha.2.2
  have sig0 : 0<σ := (by norm_num : (0:ℝ)<1/9).trans_le sig
  have qt : (∑ F∈E,τ F)/q^n≤D*q^(-δ*n/4:ℝ) := ED n h ha.2.1
  have et : ((∑ F∈E,τ F)/q^n)/σ≤9*D*q^(-δ*n/4:ℝ) := by
    apply (div_le_iff₀ sig0).mpr
    apply qt.trans
    have m : 1≤9*σ := by linarith only [sig]
    calc
      _ = (D*q^(-δ*n/4:ℝ))*1 := by ring
      _ ≤ (D*q^(-δ*n/4:ℝ))*(9*σ) :=
        mul_le_mul_of_nonneg_left m (by unfold q; positivity)
      _ = _ := by ring
  change _/S ≤ (∑ F∈P,T F)/S + (9*A*B*D)*(n:ℝ)^2*q^(-δ*n/4:ℝ)
  calc
    _ ≤ ((∑ F∈P,T F)+C*∑ F∈E,τ F)/S := div_le_div_of_nonneg_right triangle Sp.le
    _ = (∑ F∈P,T F)/S+C*((∑ F∈E,τ F)/q^n/σ) := by
      unfold S s86MovingScale
      change ((∑ F∈P,T F)+C*∑ F∈E,τ F)/(q^n*σ) = _
      ring
    _ ≤ _ := by
      apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left et (by unfold C; positivity))).trans_eq
      unfold C
      ring

/-- This is the target of the separate Case 1 lane, with the exact true
prime-box weights and no altered partition. -/
def TupleFamilyEstimate (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ x : ℝ, 20000<x → ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], MovingPrimePower.Admissible n h →
      (∑ F∈S86.CaseOne.family x n h, S86.CaseOne.entry x n h
        (fun G => |fixedGammaUnnormalized n G|) F) ≤ s86MovingScale n h*(C*smoothCollarRate x)

theorem caseOne_of_tupleFamily (HT : TupleFamilyEstimate K) : CaseOneEstimate K := by
  obtain ⟨C,c0,HC⟩ := HT
  refine ⟨C+1,by positivity,?_⟩
  intro x hx
  have xp : 0<x := (by norm_num : (0:ℝ)<20000).trans hx
  have J : 0<smoothCollarRate x := rate_pos ((by norm_num : (1:ℝ)<20000).trans hx)
  obtain ⟨D,_,ED⟩ := light_case_family_exception (K:=K) hx
  have lim := exceptional_decay (K:=K) D (one_div_pos.mpr xp)
  have small := (tendsto_order.1 lim).2 (smoothCollarRate x) J
  filter_upwards [HC x hx,small,eventually_ge_atTop (1:ℕ)] with n H e n1
  intro h ha
  apply (ED n h n1 ha).trans
  have lb : (∑ F∈S86.CaseOne.family x n h, S86.CaseOne.entry x n h
      (fun G => |fixedGammaUnnormalized n G|) F) / s86MovingScale n h ≤ C*smoothCollarRate x :=
    (div_le_iff₀ (scale_pos ha)).mpr (by rw [mul_comm (C*smoothCollarRate x)]; exact H h ha)
  exact (add_le_add lb e.le).trans_eq (by ring)

end
end SuperPolyChar2.Part63.S94Splice

#print axioms SuperPolyChar2.Part63.S94Splice.smoothPart_eq_cofactor
#print axioms SuperPolyChar2.Part63.S94Splice.light_case_family_exception
#print axioms SuperPolyChar2.Part63.S94Splice.caseOne_of_tupleFamily


