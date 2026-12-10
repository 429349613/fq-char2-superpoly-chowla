import SuperPolyChar2.Part44tAdaptiveRectangle

/-! # Combining output masks before choosing shift-dependent complex weights -/
namespace SuperPolyChar2.Part44u
open Finset Part39a Part39s Part44t
open scoped Classical
variable {X Y H S : Type*} [Fintype X] [Fintype Y] [Fintype H] [Fintype S] [Nonempty X] [Nonempty Y]

omit [Nonempty X] [Nonempty Y] [Fintype S] in
private theorem split_mean (K : S→X→Y→ℝ) (a:X→ℂ) (b:Y→ℂ) (s:Finset S) :
    weightedMean (fun x y=>∑ i∈s,K i x y) a b = ∑ i∈s,weightedMean (K i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedMean,complexAvg]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    rw [←ih]
    simp only [weightedMean,complexAvg,Complex.ofReal_add,mul_add,sum_add_distrib,add_div]

private theorem cauchy (u x : S→ℝ) (hu:∀s,0<u s) :
    (∑ s,x s)^2 ≤ (∑ s,u s)*(∑ s,(x s)^2/u s) := by
  let v (s:S) := Real.sqrt (u s)
  have ps s : 0<v s := Real.sqrt_pos.mpr (hu s)
  have sqv s : (v s)^2=u s := Real.sq_sqrt (hu s).le
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ:Finset S) v (fun s=>x s/v s)
  have eq s : v s*(x s/v s)=x s := by field_simp [ne_of_gt (ps s)]
  simp only [eq,sqv,div_pow] at h
  exact h

private theorem fourth (u x : S→ℝ) (hu:∀s,0<u s) :
    (∑ s,x s)^4≤(∑ s,u s)^3*(∑ s,(x s)^4/(u s)^3) := by
  have h:=cauchy u x hu
  have h₁:=pow_le_pow_left₀ (sq_nonneg _) h 2
  have h₂:=cauchy u (fun s=>(x s)^2/u s) hu
  have eq s : ((x s)^2/u s)^2/u s=(x s)^4/(u s)^3 := by field_simp
  simp only [eq] at h₂
  rw [←pow_mul,mul_pow] at h₁
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans_eq (by ring))

/-- Weighted fourth-power combination of all component rectangles. -/
theorem masked_fourth (K : S→X→Y→ℝ) (u:S→ℝ) (hu:∀s,0<u s)
    (a:X→ℂ) (b:Y→ℂ) (ha:∀x,‖a x‖≤1) (hb:∀y,‖b y‖≤1) :
    ‖weightedMean (fun x y=>∑ s,K s x y) a b‖^4 ≤
      (∑ s,u s)^3*(∑ s,rectangle (K s)/(u s)^3) := by
  rw [split_mean]
  have h := norm_sum_le (univ : Finset S) (fun s=>weightedMean (K s) a b)
  apply (pow_le_pow_left₀ (norm_nonneg _) h 4).trans
  apply (fourth u (fun s=>‖weightedMean (K s) a b‖) hu).trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sum_nonneg (fun s _=>(hu s).le)) _)
  exact sum_le_sum (fun s _=>div_le_div_of_nonneg_right (weighted_fourth_le_rectangle (K s) a b ha hb)
    (pow_nonneg (hu s).le _))

theorem mask_exception (K : S→H→X→Y→ℝ) (u:S→ℝ) (hu:∀s,0<u s) (E:S→ℝ)
    (hE:∀s,wAvg (fun h=>rectangle (K s h))≤E s) {t:ℝ} (ht:0<t) :
    wAvg (fun h=>if adaptiveBad (fun h x y=>∑ s,K s h x y) t h then (1:ℝ) else 0)≤
      ((∑ s,u s)^3*(∑ s,E s/(u s)^3))/t^4 := by
  classical
  let g (h:H) := if adaptiveBad (fun h x y=>∑ s,K s h x y) t h then (1:ℝ) else 0
  have pt (h:H) : g h*t^4≤ (∑ s,u s)^3*(∑ s,rectangle (K s h)/(u s)^3) := by
    by_cases hb : adaptiveBad (fun h x y=>∑ s,K s h x y) t h
    · obtain ⟨a,b,ha,hb',hval⟩ := hb
      rw [show g h=1 by simp [g,show adaptiveBad (fun h x y=>∑s,K s h x y) t h from ⟨a,b,ha,hb',hval⟩],one_mul]
      exact (pow_le_pow_left₀ ht.le hval 4).trans (masked_fourth (fun s=>K s h) u hu a b ha hb')
    · rw [show g h=0 by simp [g,hb],zero_mul]
      exact mul_nonneg (pow_nonneg (sum_nonneg (fun s _=>(hu s).le)) _) (sum_nonneg (fun s _=>div_nonneg (rectangle_nonnegative _) (pow_nonneg (hu s).le _)))
  have eq : wAvg (fun h=>(∑ s,u s)^3*(∑ s,rectangle (K s h)/(u s)^3))=
      (∑ s,u s)^3*(∑ s,wAvg (fun h=>rectangle (K s h))/(u s)^3) := by
    simp only [wAvg,←Finset.mul_sum]
    rw [mul_div_assoc,Finset.sum_comm]
    congr 1
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro i _
    rw [←Finset.sum_div,div_div,div_div,mul_comm]
  have hh := Part41a.mean_mono pt
  rw [eq] at hh
  apply (le_div_iff₀ (pow_pos ht 4)).mpr
  have e : wAvg g*t^4=wAvg (fun h=>g h*t^4) := by simp only [wAvg,←sum_mul];ring
  change wAvg g*t^4≤_
  rw [e]
  exact hh.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun s _=>
    div_le_div_of_nonneg_right (hE s) (pow_nonneg (hu s).le _))) (pow_nonneg (sum_nonneg (fun s _=>(hu s).le)) _))

theorem uniform_mask_exception (K : S→H→X→Y→ℝ) {E:ℝ}
    (hE:∀s,wAvg (fun h=>rectangle (K s h))≤E) {t:ℝ} (ht:0<t) :
    wAvg (fun h=>if adaptiveBad (fun h x y=>∑ s,K s h x y) t h then (1:ℝ) else 0)≤
      (Fintype.card S:ℝ)^4*E/t^4 := by
  have h:=mask_exception K (fun _=>1) (fun _=>by norm_num) (fun _=>E) hE ht
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,one_pow,div_one,←mul_assoc,
    ←pow_succ] using h

end SuperPolyChar2.Part44u
