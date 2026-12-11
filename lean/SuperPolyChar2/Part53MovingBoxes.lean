import SuperPolyChar2.Part52Diagonal
import SuperPolyChar2.Part53AbsoluteRayBins
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Moving boxes by a slow diagonal and the actual singular tail budget -/
namespace SuperPolyChar2.Part53MovingBoxes
open Filter Finset Polynomial
open Part53AbsoluteRayBins
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 900000

/-- A fixed-window asymptotic can be diagonalized while respecting both
the degree of the chosen modulus and any prescribed diverging upper cap.
The extra input is any fixed-window eventual arithmetic condition. -/
theorem moving_box_diagonal (d cap : ℕ → ℕ) (caplim : Tendsto cap atTop atTop)
    (error : ℕ → ℕ → ℝ) (errlim : ∀ w, Tendsto (error w) atTop (𝓝 0))
    (extra : ℕ → ℕ → Prop) (hl : ∀ w, ∀ᶠ n in atTop, extra w n) :
    ∃ w : ℕ → ℕ, Monotone w ∧ Tendsto w atTop atTop ∧
      (∀ᶠ n in atTop, d (w n)+w n≤n ∧ w n≤cap n ∧ extra (w n) n) ∧
      Tendsto (fun n => error (w n) n) atTop (𝓝 0) := by
  let tol (k : ℕ) : ℝ := 1/(k+1:ℝ)
  have e (k : ℕ) : ∀ᶠ n in atTop, |error k n| < tol k := by
    have tt : 0<tol k := by dsimp [tol]; positivity
    have H := (Metric.tendsto_nhds.mp (errlim k)) (tol k) tt
    simpa only [Real.dist_eq,sub_zero] using H
  let good (k n : ℕ) := d k + k≤n ∧ k≤cap n ∧ extra k n ∧ |error k n| < tol k
  have H (k : ℕ) : ∀ᶠ n in atTop, good k n :=
    (eventually_ge_atTop _).and ((tendsto_atTop.mp caplim k).and ((hl k).and (e k)))
  obtain ⟨w,mono,hdiv,hgood⟩ := Part52Diagonal.exists_monotone_slow_cutoff good H
  refine ⟨w,mono,hdiv,hgood.mono (fun n h => ⟨h.1,h.2.1,h.2.2.1⟩),?_⟩
  refine Metric.tendsto_nhds.mpr fun a ha => ?_
  have tol0 : Tendsto tol atTop (𝓝 0) := by
    have V : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
      tendsto_atTop.mpr fun a =>
        ((tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R:=ℝ))) a).mono
          (fun k hk => by linarith)
    simpa only [tol,one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp V
  have E := (Metric.tendsto_nhds.mp (tol0.comp hdiv)) a ha
  filter_upwards [hgood,E] with n hn he
  rw [Real.dist_eq,sub_zero] at he ⊢
  exact hn.2.2.2.trans_le (abs_lt.mp he).2.le

theorem moving_polynomial_boxes {K : Type*} [Field K] (W : ℕ → K[X])
    (cap : ℕ → ℕ) (caplim : Tendsto cap atTop atTop)
    (error : ℕ → ℕ → ℝ) (errlim : ∀ k, Tendsto (error k) atTop (𝓝 0)) :
    ∃ w : ℕ → ℕ, Monotone w ∧ Tendsto w atTop atTop ∧
      (∀ᶠ n in atTop, (W (w n)).natDegree+w n≤n ∧ w n≤cap n) ∧
      Tendsto (fun n => error (w n) n) atTop (𝓝 0) := by
  obtain ⟨w,hm,ht,hf,he⟩ := moving_box_diagonal (fun k => (W k).natDegree)
    cap caplim error errlim (fun _ _ => True) (fun _ => Eventually.of_forall (fun _ => trivial))
  exact ⟨w,hm,ht,hf.mono (fun _ h => ⟨h.1,h.2.1⟩),he⟩

section Tail
variable {K : Type*} [Field K] [Fintype K]

def singularTail (S : Finset K[X]) (h : K[X]) : ℝ :=
  ∏ P ∈ S, singular ((Fintype.card K:ℝ)^P.natDegree) (decide (P ∣ h))

/-- The positive first-order mass is charged only to actual divisors of h. -/
def hitBudget (S : Finset K[X]) (h : K[X]) : ℝ :=
  ∑ P ∈ S, if P ∣ h then 1/((Fintype.card K:ℝ)^P.natDegree-1) else 0

/-- Two-sided finite singular tail bound. The lower error is field-uniform
in h; the upper error retains its necessary first-order divisor budget.
In particular no uniform vanishing over all growing shifts is presumed. -/
theorem singular_tail_budget (S : Finset K[X]) (h : K[X]) {m : ℕ} (m0 : 0<m)
    (hq : 2≤Fintype.card K) (hm : ∀ P ∈ S, P.Monic)
    (hd : ∀ P ∈ S, m≤P.natDegree) :
    let r : ℝ := (Fintype.card K:ℝ)⁻¹
    1 - 4*(r^m/(1-r)) ≤ singularTail S h ∧
      singularTail S h ≤ Real.exp (hitBudget S h) := by
  let q : ℝ := Fintype.card K
  let r := q⁻¹
  have q2 : 2≤q := by dsimp [q]; exact_mod_cast hq
  have q0 : 0<q := by linarith
  let z (P : K[X]) : Bool := decide (P ∣ h)
  let s (P : K[X]) : ℝ := q^P.natDegree
  have s2 (P) (hp : P ∈ S) : 2≤s P := by
    calc
      2 ≤ q := q2
      _ = q^1 := (pow_one _).symm
      _ ≤ s P := pow_le_pow_right₀ (by linarith) (m0.trans_le (hd P hp))
  have s1 (P) (hp : P ∈ S) : 0<s P-1 := by linarith [s2 P hp]
  let b (P : K[X]) : ℝ := if P ∣ h then 1/(s P-1) else 0
  have upper (P) (hp : P ∈ S) : singular (s P) (z P) ≤ Real.exp (b P) := by
    apply le_trans _ (Real.add_one_le_exp (b P))
    by_cases dh : P ∣ h
    · have E : singular (s P) true = 1+1/(s P-1) := by
        unfold singular
        simp only [ite_true]
        field_simp [(s1 P hp).ne']
        ring
      rw [show z P=true by simp [z,dh],E,show b P=1/(s P-1) by simp [b,dh]]
      linarith
    · have E : singular (s P) false = 1-1/(s P-1)^2 := by
        unfold singular
        change s P*(s P-2)/(s P-1)^2=1-1/(s P-1)^2
        field_simp [(s1 P hp).ne']
        ring
      rw [show z P=false by simp [z,dh],E,show b P=0 by simp [b,dh]]
      have H : 0 ≤ 1/(s P-1)^2 := by positivity
      linarith
  have nonneg (P) (hp : P ∈ S) : 0≤singular (s P) (z P) := by
    have sp := s2 P hp
    cases z P
    · change 0≤s P*(s P-2)/(s P-1)^2
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    · change 0≤s P*(s P-1)/(s P-1)^2
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have lowerloss :
      (∑ P ∈ S, if z P then 0 else 1/(s P-1)^2) ≤
        4*(r^m/(1-r)) := by
    have B := monic_geometric_loss S m (by omega) hm hd
    change (∑ P ∈ S,r^(2*P.natDegree)) ≤ r^m/(1-r) at B
    calc
      _ ≤ ∑ P ∈ S,4*r^(2*P.natDegree) := by
        apply sum_le_sum
        intro P hp
        have E : 4*r^(2*P.natDegree)=4/(s P)^2 := by
          dsimp [r,s]
          rw [inv_pow,mul_comm 2,pow_mul]
          ring
        rw [E]
        cases z P
        · change 1/(s P-1)^2 ≤ 4/(s P)^2
          have H₁ : 0<(s P-1)^2 := pow_pos (s1 P hp) _
          have H₂ : 0<(s P)^2 := pow_pos (by linarith [s2 P hp]) _
          apply (div_le_div_iff₀ H₁ H₂).mpr
          nlinarith only [s2 P hp, sq_nonneg (s P-2)]
        · change 0≤4/(s P)^2
          positivity
      _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left B (by norm_num)
  change 1 - 4*(r^m/(1-r))≤∏ P ∈ S,singular (s P) (z P) ∧
    (∏ P ∈ S,singular (s P) (z P))≤Real.exp (∑ P ∈ S,b P)
  exact ⟨(sub_le_sub_left lowerloss _).trans (prod_singular_ge S s z s2),
    (prod_le_prod₀ nonneg upper).trans_eq (Real.exp_sum _ _).symm⟩

end Tail
end
end SuperPolyChar2.Part53MovingBoxes
#print axioms SuperPolyChar2.Part53MovingBoxes.moving_box_diagonal
#print axioms SuperPolyChar2.Part53MovingBoxes.singular_tail_budget

