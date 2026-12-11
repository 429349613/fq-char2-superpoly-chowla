import SuperPolyChar2.Part46j2SmallTypeI
import SuperPolyChar2.Part52SieveDivision
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Elementary Type I on both fixed unmarked divisibility conditions -/
namespace SuperPolyChar2.Part52JointUnmarkedTypeI
open Polynomial Finset Filter Real Char2Chowla.Part27a1
open Part46a Part46f Part46j2 Part52SieveDivision
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K]

omit [Fintype K] in
theorem coprime_of_compatible {d c h F : K[X]} (ch : IsCoprime c h)
    (H : d∣F-h ∧ c∣F) : IsCoprime d c := by
  apply isRelPrime_iff_isCoprime.mp
  intro p pd pc
  have e := dvd_sub (pc.trans H.2) (pd.trans H.1)
  rw [sub_sub_cancel] at e
  exact (isRelPrime_iff_isCoprime.mpr ch) pc e

noncomputable def jointRow (f : K[X]→ℤ) (n : ℕ) (d c h : K[X]) : ℤ :=
  ∑ F∈monics K n, if d∣F-h ∧ c∣F then f F else 0

/-- For each fixed divisor pair, including the empty intersection
case, the joint row has the same elementary exponential saving. -/
theorem unmarked_two_divisors {f : K[X]→ℤ} (ap : ElementaryAP f) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n : ℕ in atTop, ∀ d c h : K[X],
      d.Monic → c.Monic → IsCoprime c h →
      |(jointRow f n d c h:ℝ)| ≤ (qK K:ℝ)^n*(qK K:ℝ)^(-δ*n) := by
  obtain ⟨δ,dp,H⟩ := ap
  refine ⟨δ,dp,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n hn np
  intro d c h dm cm ch
  by_cases cop : IsCoprime c d
  · obtain ⟨a,ha,_,_⟩ := inverse_residue (h := h) cop
    have eq : jointRow f n d c h=classSum f n (c*d) (c*a) 0 := by
      unfold jointRow classSum
      apply sum_congr rfl
      intro F _
      have eq := crt_class (F:=F) cop ha
      by_cases hh : d∣F-h ∧ c∣F
      · simp [hh,eq.mp hh]
      · have e : ¬ c*d∣F-c*a := fun hx => hh (eq.mpr hx)
        simp [hh,e]
    rw [eq]
    exact hn _ _ _ (cm.mul dm) (by simp; omega)
  · have eq : jointRow f n d c h=0 := by
      unfold jointRow
      apply sum_eq_zero
      intro F _
      have e : ¬(d∣F-h ∧ c∣F) := fun t => cop (coprime_of_compatible ch t).symm
      simp [e]
    rw [eq,Int.cast_zero,abs_zero]
    positivity

/-- A finite pair expansion with bounded coefficients spends only its
support size, not a further residue-class or character count. -/
theorem unmarked_weighted_pairs {f : K[X]→ℤ} (ap : ElementaryAP f) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (S : Finset (K[X]×K[X])) (h : K[X]) (w : K[X]×K[X]→ℝ),
      (∀ i∈S, i.1.Monic ∧ i.2.Monic ∧ IsCoprime i.2 h ∧ |w i|≤1) →
      |∑ i∈S,w i*(jointRow f n i.1 i.2 h:ℝ)| ≤
        (S.card:ℝ)*((qK K:ℝ)^n*(qK K:ℝ)^(-δ*n)) := by
  obtain ⟨δ,dp,H⟩ := unmarked_two_divisors ap
  refine ⟨δ,dp,?_⟩
  filter_upwards [H] with n hn
  intro S h w hw
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _i∈S,((qK K:ℝ)^n*(qK K:ℝ)^(-δ*n)) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨dm,cm,cop,w1⟩ := hw i hi
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) w1).trans (hn i.1 i.2 h dm cm cop)
    _ = _ := by simp [nsmul_eq_mul]

/-- A sublinear degree budget may grow with n. The unmarked weighted
row still beats every inverse polynomial on the monic scale. -/
theorem unmarked_rapid {f : K[X]→ℤ} (ap : ElementaryAP f)
    (A : ℕ) (S : ℕ→Finset (K[X]×K[X])) (l : ℕ→ℕ) (h : K[X])
    (w : ℕ→K[X]×K[X]→ℝ)
    (sub : Tendsto (fun n : ℕ => (l n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    (card : ∀ᶠ n in atTop, (S n).card≤(qK K)^(l n))
    (hw : ∀ᶠ n in atTop, ∀ i∈S n,
      i.1.Monic ∧ i.2.Monic ∧ IsCoprime i.2 h ∧ |w n i|≤1) :
    Tendsto (fun n => |∑ i∈S n,w n i*(jointRow f n i.1 i.2 h:ℝ)|/
      (qK K:ℝ)^n*(n:ℝ)^A) atTop (𝓝 0) := by
  obtain ⟨δ,dp,H⟩ := unmarked_weighted_pairs ap
  let q : ℝ := qK K
  have q1 : 1<q := by dsimp [q]; exact_mod_cast (Fintype.one_lt_card (α:=K))
  have qp : 0<q := by linarith
  let a := δ*Real.log q/2
  have ap' : 0<a := by dsimp [a]; exact div_pos (mul_pos dp (Real.log_pos q1)) (by norm_num)
  have L : Tendsto (fun n : ℕ => (n:ℝ)^A*Real.exp (-a*(n:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_natCast] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A:ℝ) a ap').comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ L
  have s := (tendsto_order.mp sub).2 (δ/2) (by positivity)
  filter_upwards [H,card,hw,s,eventually_gt_atTop (0:ℕ)] with n hN hc hwN subN np
  have nn : (0:ℝ)<n := by exact_mod_cast np
  have pN : (l n:ℝ)≤(δ/2)*(n:ℝ) := (div_lt_iff₀ nn).mp subN |>.le
  have cc : ((S n).card:ℝ)≤q^(l n) := by dsimp [q]; exact_mod_cast hc
  have B := (hN (S n) h (w n) hwN).trans
    (mul_le_mul_of_nonneg_right cc (by positivity))
  have bd : q^(l n)*q^(-δ*(n:ℝ)) ≤ Real.exp (-a*(n:ℝ)) := by
    rw [←Real.rpow_natCast,←Real.rpow_add qp,Real.rpow_def_of_pos qp]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left pN (Real.log_pos q1).le
    dsimp [a]
    nlinarith only [hh]
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right B (by positivity))
    (by positivity)).trans
  have e : q^(l n)*(q^n*q^(-δ*(n:ℝ)))/q^n*(n:ℝ)^A =
      (q^(l n)*q^(-δ*(n:ℝ)))*(n:ℝ)^A := by field_simp [qp.ne']
  rw [e,mul_comm (q^(l n)*q^(-δ*(n:ℝ)))]
  exact mul_le_mul_of_nonneg_left bd (by positivity)

end SuperPolyChar2.Part52JointUnmarkedTypeI
#print axioms SuperPolyChar2.Part52JointUnmarkedTypeI.unmarked_weighted_pairs

#print axioms SuperPolyChar2.Part52JointUnmarkedTypeI.unmarked_rapid
