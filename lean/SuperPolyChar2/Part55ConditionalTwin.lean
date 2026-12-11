import SuperPolyChar2.Part55FourTerm
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The quarter-rough conditional numerical Twin budget -/
namespace SuperPolyChar2.Part55ConditionalTwin
open Filter

/-- The normalized unordered squarefree triple mass at the quarter cutoff
must be estimated separately from the one-prime lower sieve. -/
noncomputable def critical (triple : ℝ) : ℝ := (1+Real.exp (2*triple))/4

theorem critical_iff {theta triple : ℝ} (ht : 0<4*theta-1) :
    critical triple < theta ↔ 2*triple < Real.log (4*theta-1) := by
  have E : 2*triple < Real.log (4*theta-1) ↔ Real.exp (2*triple)<4*theta-1 := by
    rw [←Real.exp_lt_exp (x:=2*triple) (y:=Real.log (4*theta-1)),Real.exp_log ht]
  rw [E,critical]
  constructor <;> intro h <;> linarith only [h]

/-- Positive lower-sieve surplus after the switched upper-sieve constant.
The arithmetic hypotheses are explicit: theta alone does not attest
to the switched triple bound, nor to Möbius cancellation. -/
theorem eventual_twin_of_surplus (T S Q N : ℕ → ℕ) (mu : ℕ → ℤ)
    (scale : ℕ → ℝ) {theta triple err : ℝ}
    (small : 4*err < (2*Real.log (4*theta-1)-4*triple)/theta)
    (id : ∀ᶠ n in atTop, 2*(T n:ℤ)=(S n:ℤ)-(Q n:ℤ)-2*(N n:ℤ)-mu n)
    (sp : ∀ᶠ n in atTop, 0<scale n)
    (lower : ∀ᶠ n in atTop,
      (2*Real.log (4*theta-1)/theta-err)*scale n≤(S n:ℝ))
    (triples : ∀ᶠ n in atTop, (N n:ℝ)≤(2*triple/theta+err)*scale n)
    (loss : ∀ᶠ n in atTop, (Q n:ℝ)+(mu n:ℝ)≤err*scale n) :
    ∀ᶠ n in atTop, 0<T n := by
  filter_upwards [id,sp,lower,triples,loss] with n hid hn lo hi bad
  have hsurplus : 0 < 2*Real.log (4*theta-1)/theta -
      2*(2*triple/theta)-4*err := by
    have H : 4*triple/theta = 2*(2*triple/theta) := by ring
    rw [sub_div,H] at small
    linarith only [small]
  have direct : 2*(T n:ℝ)=(S n:ℝ)-(Q n:ℝ)-2*(N n:ℝ)-(mu n:ℝ) := by exact_mod_cast hid
  have good := mul_pos hsurplus hn
  have TP : 0<(T n:ℝ) := by linarith only [good,direct,lo,hi,bad]
  exact_mod_cast TP

/-- Shared-level interface: arbitrarily small sieve errors and a signed
upper error (not an absolute cancellation requirement) suffice. -/
theorem eventual_twin_above_critical (T S Q N : ℕ → ℕ) (mu : ℕ → ℤ)
    (scale : ℕ → ℝ) {theta triple : ℝ} (threshold : critical triple<theta)
    (id : ∀ᶠ n in atTop, 2*(T n:ℤ)=(S n:ℤ)-(Q n:ℤ)-2*(N n:ℤ)-mu n)
    (sp : ∀ᶠ n in atTop, 0<scale n)
    (lower : ∀ err>0, ∀ᶠ n in atTop,
      (2*Real.log (4*theta-1)/theta-err)*scale n≤(S n:ℝ))
    (triples : ∀ err>0, ∀ᶠ n in atTop, (N n:ℝ)≤(2*triple/theta+err)*scale n)
    (loss : ∀ err>0, ∀ᶠ n in atTop, (Q n:ℝ)+(mu n:ℝ)≤err*scale n) :
    ∀ᶠ n in atTop, 0<T n := by
  have ep := Real.exp_pos (2*triple)
  have th := threshold
  unfold critical at th
  have thetaP : 0<theta := by linarith
  have inside : 0<4*theta-1 := by linarith
  have surplus0 := (critical_iff inside).mp threshold
  let gap := (2*Real.log (4*theta-1)-4*triple)/theta
  have gp : 0<gap := div_pos (by linarith only [surplus0]) thetaP
  let err := gap/8
  have errP : 0<err := by dsimp [err]; positivity
  have errSmall : 4*err<gap := by dsimp only [err]; linarith only [gp]
  exact eventual_twin_of_surplus T S Q N mu scale errSmall id sp (lower err errP)
    (triples err errP) (loss err errP)

theorem signed_loss_of_relative (S Q : ℕ → ℕ) (mu : ℕ → ℤ) (scale : ℕ → ℝ)
    {C : ℝ} (c0 : 0≤C)
    (sp : ∀ᶠ n in atTop, 0<scale n)
    (upper : ∀ᶠ n in atTop, (S n:ℝ)≤C*scale n)
    (square : ∀ err>0, ∀ᶠ n in atTop, (Q n:ℝ)≤err*scale n)
    (signed : ∀ err>0, ∀ᶠ n in atTop, (mu n:ℝ)≤err*(S n:ℝ)) :
    ∀ err>0, ∀ᶠ n in atTop, (Q n:ℝ)+(mu n:ℝ)≤err*scale n := by
  intro eps ep
  let eta := eps/(2*(C+1))
  have etaP : 0<eta := by dsimp [eta]; positivity
  have etac : eta*C≤eps/2 := by
    change eps/(2*(C+1))*C≤eps/2
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0<2*(C+1))).mpr
    nlinarith only [ep]
  filter_upwards [sp,upper,square (eps/2) (by positivity),signed eta etaP] with n hn up sq muB
  have B := muB.trans (mul_le_mul_of_nonneg_left up etaP.le)
  have B' : eta*(C*scale n) ≤ (eps/2)*scale n := by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right etac hn.le
  linarith only [sq,B.trans B']

section Polynomials
open Polynomial Finset UniqueFactorizationMonoid Char2Chowla.Part27a1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

def twinLayer (h : K[X]) (n : ℕ) : Finset K[X] :=
  (monicIrredFinsetK K n).filter fun P => Irreducible (P+h)

def quarterLayer (h : K[X]) (n : ℕ) : Finset K[X] :=
  (monicIrredFinsetK K n).filter fun P => ∀ Q ∈ smoothPrimesK K (n/4), ¬ Q ∣ P+h

def quarterSq (h : K[X]) (n : ℕ) : Finset K[X] :=
  (quarterLayer h n).filter fun P => ¬ Squarefree (P+h)

def quarterN3 (h : K[X]) (n : ℕ) : Finset K[X] :=
  (quarterLayer h n).filter fun P =>
    Squarefree (P+h) ∧ (normalizedFactors (P+h)).card=3

def quarterMu (h : K[X]) (n : ℕ) : ℤ :=
  ∑ P ∈ quarterLayer h n,muK (P+h)

/-- Conditional twin theorem for a single fixed polynomial shift.
Polynomial arithmetic supplies the identity; the two analytic sieve
bounds must be furnished for this shift, as must the signed upper error. -/
theorem fixed_shift_twin_above_critical (h : K[X]) (scale : ℕ → ℝ) {theta triple : ℝ}
    (threshold : critical triple<theta)
    (sp : ∀ᶠ n in atTop, 0<scale n)
    (lower : ∀ err>0, ∀ᶠ n in atTop,
      (2*Real.log (4*theta-1)/theta-err)*scale n≤((quarterLayer h n).card:ℝ))
    (triples : ∀ err>0, ∀ᶠ n in atTop, ((quarterN3 h n).card:ℝ)≤(2*triple/theta+err)*scale n)
    (loss : ∀ err>0, ∀ᶠ n in atTop, ((quarterSq h n).card:ℝ)+(quarterMu h n:ℝ)≤err*scale n) :
    ∀ᶠ n in atTop, (twinLayer h n).Nonempty := by
  have identifier : ∀ᶠ n in atTop,
      2*((twinLayer h n).card:ℤ)=((quarterLayer h n).card:ℤ)-
        ((quarterSq h n).card:ℤ)-2*((quarterN3 h n).card:ℤ)-quarterMu h n := by
    filter_upwards [eventually_gt_atTop h.natDegree] with n hn
    exact FrobObstruction.chen_mobius_four_term_quarter
      (by omega) (by omega) le_rfl (Or.inr hn)
  filter_upwards [eventual_twin_above_critical (fun n => (twinLayer h n).card)
    (fun n => (quarterLayer h n).card) (fun n => (quarterSq h n).card)
    (fun n => (quarterN3 h n).card) (quarterMu h) scale threshold identifier sp lower triples loss] with n hn
  exact card_pos.mp hn

end
end Polynomials

end SuperPolyChar2.Part55ConditionalTwin
#print axioms SuperPolyChar2.Part55ConditionalTwin.critical_iff
#print axioms SuperPolyChar2.Part55ConditionalTwin.eventual_twin_of_surplus
#print axioms SuperPolyChar2.Part55ConditionalTwin.eventual_twin_above_critical
#print axioms SuperPolyChar2.Part55ConditionalTwin.fixed_shift_twin_above_critical
#print axioms SuperPolyChar2.Part55ConditionalTwin.signed_loss_of_relative
