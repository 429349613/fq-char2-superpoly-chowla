import SuperPolyChar2.Part52TwistedPrimeAggregate
import SuperPolyChar2.Part52PrimeBudget

/-! # The fixed twist does not change the asymptotic error scale -/
namespace SuperPolyChar2.Part52TwistBudgetLimit
open Polynomial Finset Filter Char2Chowla.Part27a1
open Part47c Part52PrimeAverage Part52PrimeBudget Part52PrimeSieveError
open Part52TwistedPrimeAggregate
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
theorem budget_compare (g : K[X]) {R D n : ℕ}
    (gd : g.natDegree<D) (dn : D≤n) :
    Real.exp 3*((R:ℝ)+1)^2*fixedBudget g R (D-g.natDegree) n ≤
      (qK K:ℝ)^g.natDegree*scaledBudget K R D n := by
  let G := g.natDegree
  let q : ℝ := qK K
  have q1 : 1≤q := by dsimp [q]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card K)
  have qg : 1≤q^G := one_le_pow₀ q1
  have gD : G≤D := gd.le
  have id : D-G+G=D := Nat.sub_add_cancel gD
  have en : n-(D-G)=G+(n-D) := by omega
  have D1 : (1:ℝ)≤D := by exact_mod_cast (show 1≤D by omega)
  have rate0 : 0≤rate K D := by
    unfold rate
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr
      (by linarith)))
  unfold fixedBudget scaledBudget
  change Real.exp 3*((R:ℝ)+1)^2*
    (q^(D-G)*((D-G+G:ℕ):ℝ)*(rate K (D-G+G))^n+
      ((n:ℝ)+1)^4*q^(n-(D-G))+q^R*sqrtCost K n) ≤
    q^G*(Real.exp 3*((R:ℝ)+1)^2*
      (q^D*(D:ℝ)*(rate K D)^n+((n:ℝ)+1)^4*q^(n-D)+q^R*sqrtCost K n))
  rw [id,en,pow_add,mul_left_comm (q^G)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add,mul_add]
  have lo : q^(D-G)*(D:ℝ)*(rate K D)^n ≤ q^G*(q^D*(D:ℝ)*(rate K D)^n) := by
    have t := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q1 (Nat.sub_le D G))
      (show 0≤(D:ℝ)*(rate K D)^n from mul_nonneg (by positivity) (pow_nonneg rate0 _))
    rw [←mul_assoc,←mul_assoc] at t
    exact t.trans (le_mul_of_one_le_left (mul_nonneg (by positivity) (pow_nonneg rate0 _)) qg)
  have hi : ((n:ℝ)+1)^4*(q^G*q^(n-D)) = q^G*(((n:ℝ)+1)^4*q^(n-D)) := by ring
  have pw : q^R*sqrtCost K n≤q^G*(q^R*sqrtCost K n) :=
    le_mul_of_one_le_left (by unfold sqrtCost; positivity) qg
  linarith only [lo,hi,pw]

theorem twisted_mass_tendsto {g : K[X]} (gm : g.Monic) (ψ : PolynomialCharacter g)
    (A : ℕ) (R : ℕ→ℕ) (rp : ∀ᶠ n in atTop, 0<R n)
    (room : ∀ᶠ n in atTop, 6*(R n+g.natDegree)≤n) :
    Tendsto (fun n => (∑ k : Fin (R n+1),errorMass g ψ k.val n) /
      (qK K:ℝ)^n*(n:ℝ)^A) atTop (𝓝 0) := by
  have hr : ∀ᶠ n in atTop, 6*R n≤n := room.mono fun _ h => by omega
  have L := (budget_vanishes (K:=K) A R hr).const_mul ((qK K:ℝ)^g.natDegree)
  have lim : Tendsto (fun n => (qK K:ℝ)^g.natDegree*
      (scaledBudget K (R n) (cubeCut n) n/(qK K:ℝ)^n*(n:ℝ)^A)) atTop (𝓝 0) :=
    by simpa only [mul_zero] using L
  apply squeeze_zero' (Eventually.of_forall fun n => by unfold errorMass; positivity) _ lim
  have T : Tendsto cubeCut atTop atTop := by
    unfold cubeCut
    exact (tendsto_nat_floor_atTop (α:=ℝ)).comp
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [T.eventually_ge_atTop (g.natDegree+1),rp,room] with n cut rpos lev
  let E := ∑ k : Fin (R n+1),errorMass g ψ k.val n
  have one : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have E0 : 0≤E := by unfold E errorMass; positivity
  have dn : cubeCut n≤n := by
    have h := (cubeCut_cubes n).1
    exact (Nat.le_pow (by decide : 0<3)).trans h
  have H := total_twisted_mass gm ψ rpos (show 0<cubeCut n-g.natDegree by omega) lev
  have B := budget_compare g (R:=R n) (show g.natDegree<cubeCut n by omega) dn
  have e : E≤(qK K:ℝ)^g.natDegree*scaledBudget K (R n) (cubeCut n) n := by
    apply le_trans _ (H.trans B)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right one E0
  change E / (qK K:ℝ)^n * (n:ℝ)^A ≤ _
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right e (by positivity)) (by positivity)
    _ = _ := by ring

end SuperPolyChar2.Part52TwistBudgetLimit
#print axioms SuperPolyChar2.Part52TwistBudgetLimit.twisted_mass_tendsto
