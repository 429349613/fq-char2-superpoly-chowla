import SuperPolyChar2.Part44t2bMovingRectangles
import SuperPolyChar2.Part40dMovingBilinearClosure
import SuperPolyChar2.Part41p4LiouvilleCubes

/-! # Exponential thresholds for shift-dependent bilinear weights -/
namespace SuperPolyChar2.Part44t

open Polynomial Finset Filter Char2Chowla.Part27a1 Part39a
open scoped Classical Topology

section Probability

variable {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S] [Nonempty X] [Nonempty Y]

/-- If the rectangle has rate 5c then both the threshold and the exceptional
fraction have rate c. Each individual exceptional shift permits its own weights. -/
theorem adaptive_bad_exponential (f : S→X→Y→ℝ) {q C c : ℝ} {n : ℕ} (hq : 0<q)
    (H : wAvg (fun s => rectangle (f s)) ≤ C*q^(-(5*c)*(n:ℝ))) :
    wAvg (fun s => if adaptiveBad f (q^(-c*(n:ℝ))) s then (1:ℝ) else 0) ≤ C*q^(-c*(n:ℝ)) := by
  classical
  have hq' : 0<q^(-c*(n:ℝ)) := Real.rpow_pos_of_pos hq _
  apply (adaptive_exception f hq').trans
  apply (div_le_iff₀ (pow_pos hq' 4)).mpr
  convert H using 1
  rw [mul_assoc C]
  congr 1
  rw [←Real.rpow_natCast (q^(-c*(n:ℝ))) 4,←Real.rpow_mul hq.le,←Real.rpow_add hq]
  congr 1
  ring

/-- The two diagonals have exponential size in a positive-proportion band.
Their constants are kept outside the exponent. -/
theorem adaptive_monics_of_rectangle (f : S→X→Y→ℝ) {q C θ δ : ℝ} {n A B : ℕ}
    (hq : 1≤q) (hC : 0≤C) (hA : θ*n≤A) (hB : θ*n≤B)
    (H : wAvg (fun s => rectangle (f s)) ≤ C*q^(-δ*(n:ℝ))+3/q^A+1/q^B) :
    let c := min δ θ/5
    wAvg (fun s => if adaptiveBad f (q^(-c*(n:ℝ))) s then (1:ℝ) else 0) ≤ (C+4)*q^(-c*(n:ℝ)) := by
  intro c
  let u := min δ θ
  have hq' : 0<q := zero_lt_one.trans_le hq
  have rate (L : ℕ) (hL : θ*n≤L) : 1/q^L ≤ q^(-u*n) := by
    rw [Part41k.inv_nat_pow q hq']
    exact Real.rpow_le_rpow_of_exponent_le hq (by
      have ht := mul_le_mul_of_nonneg_right (min_le_right δ θ) (Nat.cast_nonneg (α:=ℝ) n)
      dsimp only [u];linarith)
  have hδ : q^(-δ*n) ≤ q^(-u*n) := Real.rpow_le_rpow_of_exponent_le hq
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left δ θ)) (Nat.cast_nonneg _))
  apply adaptive_bad_exponential f hq'
  rw [show 5*c=u by dsimp only [c,u];ring]
  have ha := mul_le_mul_of_nonneg_left (rate A hA) (by norm_num : (0:ℝ)≤3)
  have hb := rate B hB
  have hd := mul_le_mul_of_nonneg_left hδ hC
  rw [div_eq_mul_one_div 3] at H
  linarith

end Probability

section MonicInputs

universe u
variable {K : Type u} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

/-- A target admits a pair of bounded weights above the threshold.
The weights are quantified inside the exceptional set. -/
def badWeightedShift (f : K[X]→ℤ) (A B : ℕ) (t : ℝ) (h : K[X]) : Prop :=
  ∃ α β : K[X]→ℂ, (∀ a, ‖α a‖≤1) ∧ (∀ b, ‖β b‖≤1) ∧
    t≤‖Part40d.weightedShift f h A B α β‖

/-- Both natural height windows are sampled uniformly, with a common rate. -/
def BalancedExceptions (f : K[X]→ℤ) (θ c C : ℝ) (n : ℕ) : Prop :=
  ∀ A B : ℕ, A+B=n → θ*n≤A → θ*n≤B →
    let t := (qK K:ℝ)^(-c*n)
    (wAvg (fun h : degreeLT K n => if badWeightedShift f A B t h.1 then (1:ℝ) else 0) ≤ C*t) ∧
    (wAvg (fun h : MonicDegK K (n+1) => if badWeightedShift f A B t h.1 then (1:ℝ) else 0) ≤ C*t)

omit [CharP K 2] in
private theorem adaptive_window {A B n : ℕ} {θ δ C : ℝ} (hC : 0≤C) (f : K[X]→ℤ)
    {S : Type*} [Fintype S] (z : S→K[X]) (hA : θ*n≤A) (hB : θ*n≤B)
    (H : wAvg (fun s => arithRectangle f (id : MonicDegK K A → _) (id : MonicDegK K B → _) (z s)) ≤
      C*(qK K:ℝ)^(-δ*n)+3/((qK K:ℝ)^A)+1/((qK K:ℝ)^B)) :
    let t := (qK K:ℝ)^(-(min δ θ/5)*(n:ℝ))
    wAvg (fun s => if badWeightedShift f A B t (z s) then (1:ℝ) else 0) ≤ (C+4)*t := by
  classical
  intro t
  let _ : Nonempty (MonicDegK K A) := ⟨⟨X^A,monic_X_pow _,natDegree_X_pow _⟩⟩
  let _ : Nonempty (MonicDegK K B) := ⟨⟨X^B,monic_X_pow _,natDegree_X_pow _⟩⟩
  let M (s:S) (a:MonicDegK K A) (b:MonicDegK K B) : ℝ := f (a.1*b.1+z s)
  have hq : 1≤(qK K:ℝ) := by exact_mod_cast (show 1≤Fintype.card K from Fintype.card_pos)
  have hb (s : S) (hs : badWeightedShift f A B t (z s)) : adaptiveBad M t s := by
    obtain ⟨α,β,hα,hβ,h⟩ := hs
    refine ⟨fun a=>α a.1,fun b=>β b.1,fun a=>hα a.1,fun b=>hβ b.1,?_⟩
    have eq (a:MonicDegK K A) (b:MonicDegK K B) : (f (b.1*a.1+z s):ℝ)=M s a b := by rw [mul_comm b.1]
    simpa only [weightedMean,Part40d.weightedShift,eq] using h
  apply le_trans _ (adaptive_monics_of_rectangle M hq hC hA hB H)
  apply Part41a.mean_mono
  intro s
  by_cases hs : badWeightedShift f A B t (z s)
  · rw [ite_eq_left hs,ite_eq_left (hb s hs)]
  · rw [ite_eq_right hs];split <;> norm_num

private theorem of_both {f : K[X]→ℤ} {θ δ C : ℝ} {n : ℕ} (hC : 0≤C)
    (H : BothRectangles.{u,u} K f n (C*(qK K:ℝ)^(-δ*n))) :
    BalancedExceptions f θ (min δ θ/5) (C+4) n := by
  intro A B hab ha hb t
  let _ : Nonempty (MonicDegK K A) := ⟨⟨X^A,monic_X_pow _,natDegree_X_pow _⟩⟩
  let _ : Nonempty (MonicDegK K B) := ⟨⟨X^B,monic_X_pow _,natDegree_X_pow _⟩⟩
  have he := H (MonicDegK K A) (MonicDegK K B) id id Function.injective_id Function.injective_id hab
  rw [card_monicDegK,card_monicDegK,Nat.cast_pow,Nat.cast_pow] at he
  exact ⟨adaptive_window hC f Subtype.val ha hb he.1,adaptive_window hC f Subtype.val ha hb he.2⟩

/-- The four-point Möbius rate supplies an exponential exceptional proportion
for arbitrary complex weights chosen after observing each target. -/
theorem mobius_balanced_adaptive (θ : ℝ) :
    ∀ᶠ n : ℕ in atTop, BalancedExceptions (muK (K:=K)) θ (min (848/1000000000:ℝ) θ/5) 5 n := by
  filter_upwards [mobius_rectangles.{u,u,u} (K:=K)] with n hn
  have h := of_both (K:=K) (f:=muK) (n:=n) (δ:=848/1000000000) (θ:=θ) (by norm_num : (0:ℝ)≤1)
    (by simpa only [one_mul] using hn)
  simpa only [show (1:ℝ)+4=5 by norm_num] using h

/-- The four-point Liouville rate gives the same two uniform height windows. -/
theorem liouville_balanced_adaptive (θ : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, BalancedExceptions (lambdaK (K:=K)) θ
      (min (Part41n.lambdaRate 4 (Part41n6.rate 4/2)) θ/5) C n := by
  obtain ⟨C,hC,H⟩ := liouville_rectangles.{u,u,u} (K:=K)
  exact ⟨C+4,by positivity,H.mono (fun _ h => of_both hC.le h)⟩

omit [Field K] [Fintype K] [CharP K 2] in
theorem balanced_rates_pos {θ : ℝ} (hθ : 0<θ) :
    0 < min (848/1000000000:ℝ) θ/5 ∧
      0 < min (Part41n.lambdaRate 4 (Part41n6.rate 4/2)) θ/5 :=
  ⟨div_pos (lt_min (by norm_num) hθ) (by norm_num),
    div_pos (lt_min (Part41n.lambdaRate_pos (by decide : 0<4) (half_pos (Part41n6.rate_pos _))) hθ) (by norm_num)⟩

/-- One target can be tested against all balanced degree splits and all weights. -/
def badAnySplit (f : K[X]→ℤ) (θ : ℝ) (n : ℕ) (t : ℝ) (h : K[X]) : Prop :=
  ∃ A : Fin (n+1), θ*(n:ℝ)≤A.val ∧ θ*(n:ℝ)≤(n-A.val:ℕ) ∧
    badWeightedShift f A.val (n-A.val) t h

omit [CharP K 2] in
theorem union_splits {S : Type*} [Fintype S] (z : S→K[X]) (f : K[X]→ℤ) (θ t Q : ℝ)
    (n : ℕ) (hQ : 0≤Q)
    (H : ∀ A B, A+B=n → θ*(n:ℝ)≤A → θ*(n:ℝ)≤B →
      wAvg (fun s => if badWeightedShift f A B t (z s) then (1:ℝ) else 0) ≤ Q) :
    wAvg (fun s => if badAnySplit f θ n t (z s) then (1:ℝ) else 0) ≤ (n+1:ℕ)*Q := by
  classical
  let P (i : Fin (n+1)) : Prop := θ*(n:ℝ) ≤ i.val ∧ θ*(n:ℝ) ≤ (n-i.val:ℕ)
  let F (i : Fin (n+1)) (s : S) : ℝ :=
    if P i ∧ badWeightedShift f i.val (n-i.val) t (z s) then 1 else 0
  have Fnn i s : 0≤F i s := by unfold F;split <;> norm_num
  have row (i) : wAvg (F i)≤Q := by
    by_cases hp : P i
    · have h := H i.val (n-i.val) (by have := i.isLt;omega) hp.1 hp.2
      simpa only [F,hp,true_and] using h
    · simp only [F,hp,false_and,ite_false,wAvg,Finset.sum_const_zero,zero_div]
      exact hQ
  have p (s) : (if badAnySplit f θ n t (z s) then (1:ℝ) else 0) ≤ ∑ i, F i s := by
    by_cases hs : badAnySplit f θ n t (z s)
    · rw [ite_eq_left hs]
      obtain ⟨i,hA,hB,hw⟩ := hs
      have hh := Finset.single_le_sum (s:=univ) (f:=fun i => F i s) (fun i _ => Fnn i s) (mem_univ i)
      rwa [show F i s=1 from ite_eq_left ⟨⟨hA,hB⟩,hw⟩] at hh
    · rw [ite_eq_right hs]
      exact sum_nonneg (fun i _ => Fnn i s)
  apply (Part41a.mean_mono p).trans
  have swap : wAvg (fun s => ∑ i,F i s) = ∑ i,wAvg (F i) := by
    unfold wAvg
    rw [sum_comm,Finset.sum_div]
  rw [swap]
  apply (Finset.sum_le_sum (fun i _ => row i)).trans_eq
  simp [nsmul_eq_mul]

/-- A single target works for all degree splits in the given proportion range. -/
def SimultaneousExceptions (f : K[X]→ℤ) (θ c : ℝ) (n : ℕ) : Prop :=
    let t := (qK K:ℝ)^(-c*n)
    let p := (qK K:ℝ)^(-(c/2)*(n:ℝ))
    (wAvg (fun h : degreeLT K n => if badAnySplit f θ n t h.1 then (1:ℝ) else 0) ≤ p) ∧
    (wAvg (fun h : MonicDegK K (n+1) => if badAnySplit f θ n t h.1 then (1:ℝ) else 0) ≤ p)

omit [CharP K 2] in
/-- The surviving targets work for every degree split at once. The exceptional
fraction pays a factor n+1 before absorption into a smaller exponential rate. -/
theorem simultaneous_balanced_exceptions {f : K[X]→ℤ} {θ c C : ℝ} (hc : 0<c) (hC : 0<C)
    (H : ∀ᶠ n : ℕ in atTop, BalancedExceptions f θ c C n) :
    ∀ᶠ n : ℕ in atTop, SimultaneousExceptions f θ c n := by
  have hq : 1<(qK K:ℝ) := by exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  filter_upwards [H,eventually_ge_atTop (1:ℕ),
    Part41k.absorb_q_polynomial hq (half_lt_self hc) (mul_pos (by norm_num : (0:ℝ)<2) hC) 1]
    with n hn hp he
  unfold SimultaneousExceptions
  let t := (qK K:ℝ)^(-c*n)
  let p := (qK K:ℝ)^(-(c/2)*(n:ℝ))
  have bound : ((n+1:ℕ):ℝ)*(C*t)≤p := by
    apply le_trans _ he
    rw [pow_one,Nat.cast_add_one]
    change ((n:ℝ)+1)*(C*t)≤2*C*(n:ℝ)*t
    have h := mul_le_mul_of_nonneg_right (show (n:ℝ)+1≤2*n by exact_mod_cast (by omega : n+1≤2*n))
      (mul_nonneg hC.le (Real.rpow_nonneg (zero_lt_one.trans hq).le _ : 0≤t))
    linarith only [h]
  have q0 : 0≤C*t := mul_nonneg hC.le (Real.rpow_nonneg (zero_lt_one.trans hq).le _)
  exact ⟨(union_splits Subtype.val f θ t (C*t) n q0 (fun A B h ha hb => (hn A B h ha hb).1)).trans bound,
    (union_splits Subtype.val f θ t (C*t) n q0 (fun A B h ha hb => (hn A B h ha hb).2)).trans bound⟩

/-- Outside one exponentially small set in each height window, all balanced
monic degree pairs admit cancellation even with target-dependent weights. -/
theorem mobius_liouville_all_balanced_splits {θ : ℝ} (hθ : 0<θ) :
    ∀ᶠ n : ℕ in atTop,
      SimultaneousExceptions (muK (K:=K)) θ (min (848/1000000000:ℝ) θ/5) n ∧
      SimultaneousExceptions (lambdaK (K:=K)) θ (min (Part41n.lambdaRate 4 (Part41n6.rate 4/2)) θ/5) n := by
  obtain ⟨h₁,h₂⟩ := balanced_rates_pos hθ
  obtain ⟨C,hC,H⟩ := liouville_balanced_adaptive (K:=K) θ
  exact (simultaneous_balanced_exceptions h₁ (by norm_num) (mobius_balanced_adaptive (K:=K) θ)).and
    (simultaneous_balanced_exceptions h₂ hC H)

end MonicInputs

end SuperPolyChar2.Part44t
