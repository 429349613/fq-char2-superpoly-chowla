import SuperPolyChar2.Part52MixedPrimeCount
import SuperPolyChar2.Part52TwistBudgetLimit
import SuperPolyChar2.Part52PureFixedTwist
import SuperPolyChar2.Part48eTotientCofactors

/-! # Actual prime discrepancy with a fixed auxiliary modulus -/
namespace SuperPolyChar2.Part52MixedPrimeBV
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46l4 Part46l5 Part47e Part48b Part52MixedPrimeCount Part52TwistedPrimeAggregate
open Part52TwistBudgetLimit Part52PureFixedTwist
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK
variable {g : K[X]} [Fintype (AdjoinRoot g)] [Fintype (MulChar (AdjoinRoot g) ℂ)]

omit [Fintype K] [CharP K 2] in
private theorem lift_value {m : K[X]} [Fintype (AdjoinRoot m)]
    (ψ : MulChar (AdjoinRoot m) ℂ) (P : K[X]) :
    (liftCharacter m ψ).value P = ψ (AdjoinRoot.mk m P) := rfl

noncomputable def pureMass (g : K[X]) [Fintype (AdjoinRoot g)] [Fintype (MulChar (AdjoinRoot g) ℂ)]
    (n : ℕ) : ℝ :=
  ∑ ψ∈(univ : Finset (MulChar (AdjoinRoot g) ℂ)).erase 1,
    ‖∑ P∈monicIrredFinsetK K n,ψ (AdjoinRoot.mk g P)‖

noncomputable def mixedError (n : ℕ) (g c a b : K[X]) : ℝ :=
  ‖(mixedCount n g c a b:ℂ)-
    (Iq K n:ℂ)/((residueUnitCount g:ℂ)*(residueUnitCount c:ℂ))‖

private theorem totient_cap (g : K[X]) (j : ℕ) :
    (∑ m∈(univ : Finset (SquarefreeModuli K j)).filter (fun m => IsCoprime g m.1.1),
      (residueUnitCount m.1.1:ℝ)⁻¹) ≤ Real.exp 3 := by
  let S := (univ : Finset (SquarefreeModuli K j)).filter (fun m => IsCoprime g m.1.1)
  let T := S.image Subtype.val
  have inj : Set.InjOn (Subtype.val : SquarefreeModuli K j→MonicDegK K j) S :=
    Subtype.val_injective.injOn
  have e : (∑ m∈T,(residueUnitCount m.1:ℝ)⁻¹) =
      ∑ m∈S,(residueUnitCount m.1.1:ℝ)⁻¹ := sum_image inj
  rw [←e]
  exact Part48e.restricted_totient_layer j T

set_option maxHeartbeats 1500000 in
theorem mixed_degree_budget (gm : g.Monic) {a : K[X]} (ha : IsCoprime a g)
    {j n : ℕ} (jn : j<n) (gn : g.natDegree<n)
    (b : SquarefreeModuli K j→K[X]) (hb : ∀ m, IsCoprime (b m) m.1.1) :
    (∑ m∈(univ : Finset (SquarefreeModuli K j)).filter (fun m => IsCoprime g m.1.1),
      mixedError n g m.1.1 a (b m)) ≤
    (residueUnitCount g:ℝ)⁻¹*
      ((∑ ψ : MulChar (AdjoinRoot g) ℂ,errorMass g (liftCharacter g ψ) j n)+
        Real.exp 3*pureMass g n) := by
  let S := (univ : Finset (SquarefreeModuli K j)).filter (fun m => IsCoprime g m.1.1)
  let W (m : SquarefreeModuli K j) := (residueUnitCount m.1.1:ℝ)⁻¹
  let E (m : SquarefreeModuli K j) (ψ : MulChar (AdjoinRoot g) ℂ) :=
    ∑ χ∈(univ : Finset (MulChar (AdjoinRoot m.1.1) ℂ)).erase 1,
      ‖∑ P∈monicIrredFinsetK K n,χ (AdjoinRoot.mk m.1.1 P)*ψ (AdjoinRoot.mk g P)‖
  have one (m : SquarefreeModuli K j) :
      mixedError n g m.1.1 a (b m) ≤
        (residueUnitCount g:ℝ)⁻¹*W m*((∑ ψ,E m ψ)+pureMass g n) := by
    have cm := m.1.2.1
    have cmn : m.1.1.natDegree<n := by rw [m.1.2.2]; exact jn
    have H := mixedCount_error ha (hb m) gm cm gn cmn
    rw [←residue_unit_count_eq_card_units gm,←residue_unit_count_eq_card_units cm] at H
    exact H
  calc
    _ ≤ ∑ m∈S,(residueUnitCount g:ℝ)⁻¹*W m*((∑ ψ,E m ψ)+pureMass g n) :=
      sum_le_sum fun m _ => one m
    _ = (residueUnitCount g:ℝ)⁻¹*
        ((∑ ψ : MulChar (AdjoinRoot g) ℂ,errorMass g (liftCharacter g ψ) j n)+
          (∑ m∈S,W m)*pureMass g n) := by
      have M :
          (∑ m∈S,W m*(∑ ψ : MulChar (AdjoinRoot g) ℂ,E m ψ)) =
            ∑ ψ : MulChar (AdjoinRoot g) ℂ,errorMass g (liftCharacter g ψ) j n := by
        calc
          _ = ∑ m∈S, ∑ ψ : MulChar (AdjoinRoot g) ℂ,W m*E m ψ := by
            simp only [mul_sum]
          _ = ∑ ψ : MulChar (AdjoinRoot g) ℂ, ∑ m∈S,W m*E m ψ := sum_comm
          _ = _ := by
            apply sum_congr rfl
            intro ψ _
            unfold errorMass
            apply sum_congr rfl
            intro m _
            apply congrArg (fun x : ℝ => W m*x)
            unfold E
            simp_rw [lift_value]
            exact sum_subtype ((univ : Finset (MulChar (AdjoinRoot m.1.1) ℂ)).erase 1)
              (p:=fun χ => χ≠1) (by intro χ; simp)
              (fun χ => ‖∑ P∈monicIrredFinsetK K n,
                χ (AdjoinRoot.mk m.1.1 P)*ψ (AdjoinRoot.mk g P)‖)
      calc
        _ = (residueUnitCount g:ℝ)⁻¹*
            ((∑ m∈S,W m*(∑ ψ : MulChar (AdjoinRoot g) ℂ,E m ψ))+
              (∑ m∈S,W m)*pureMass g n) := by
          simp only [mul_add,mul_sum,sum_add_distrib,sum_mul,mul_assoc]
        _ = _ := by rw [M]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_right (totient_cap g j) (by unfold pureMass; positivity)

set_option maxHeartbeats 1500000 in
/-- Mixed discrepancy is uniformly negligible to every inverse
polynomial scale. The fixed-modulus cost has already been summed. -/
theorem mixed_bv (A : ℕ) (gm : g.Monic) {a : K[X]} (ha : IsCoprime a g)
    (R : ℕ→ℕ)
    (rp : ∀ᶠ n in atTop, 0<R n)
    (room : ∀ᶠ n in atTop, 6*(R n+g.natDegree)≤n)
    (b : ∀ n, ∀ j : Fin (R n+1), SquarefreeModuli K j.val→K[X])
    (hb : ∀ n j m, IsCoprime (b n j m) m.1.1) :
    Tendsto (fun n =>
      (∑ j : Fin (R n+1), ∑ m∈(univ : Finset (SquarefreeModuli K j.val)).filter
        (fun m => IsCoprime g m.1.1), mixedError n g m.1.1 a (b n j m)) /
        (qK K:ℝ)^n*(n:ℝ)^A) atTop (𝓝 0) := by
  let W := (residueUnitCount g:ℝ)⁻¹
  let q : ℝ := qK K
  let Y (n : ℕ) (ψ : MulChar (AdjoinRoot g) ℂ) := ∑ j : Fin (R n+1),
    errorMass g (liftCharacter g ψ) j.val n
  let G (n : ℕ) := W*((∑ ψ : MulChar (AdjoinRoot g) ℂ,Y n ψ/q^n*(n:ℝ)^A) +
    (2*Real.exp 3)*(pureMass g n/q^n*(n:ℝ)^(A+1)))
  have yp (ψ : MulChar (AdjoinRoot g) ℂ) :
      Tendsto (fun n => Y n ψ/q^n*(n:ℝ)^A) atTop (𝓝 0) :=
    twisted_mass_tendsto gm (liftCharacter g ψ) A R rp room
  have yp' : Tendsto (fun n => ∑ ψ,Y n ψ/q^n*(n:ℝ)^A) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum univ (fun ψ _ => yp ψ)
  have pp : Tendsto (fun n => pureMass g n/q^n*(n:ℝ)^(A+1)) atTop (𝓝 0) := by
    unfold pureMass
    simp_rw [sum_div,sum_mul]
    have H (ψ : MulChar (AdjoinRoot g) ℂ) (hψ : ψ∈univ.erase 1) :
        Tendsto (fun n => ‖∑ P∈monicIrredFinsetK K n,ψ (AdjoinRoot.mk g P)‖ /
          q^n*(n:ℝ)^(A+1)) atTop (𝓝 0) :=
      fixed_twist_rapid (A+1) gm (liftCharacter g ψ) (lifted_nonprincipal (mem_erase.mp hψ).1)
    simpa only [sum_const_zero] using tendsto_finsetSum (univ.erase 1) H
  have L : Tendsto G atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (yp'.add (pp.const_mul (2*Real.exp 3))).const_mul W
  apply squeeze_zero' (Eventually.of_forall fun n => by unfold mixedError; positivity) _ L
  filter_upwards [rp,room] with n rn ro
  have gn : g.natDegree<n := by omega
  have rn' : (R n+1:ℕ)≤2*n := by omega
  have rc : ((R n+1:ℕ):ℝ)≤2*(n:ℝ) := by exact_mod_cast rn'
  have step : (∑ j : Fin (R n+1), ∑ m∈(univ : Finset (SquarefreeModuli K j.val)).filter
        (fun m => IsCoprime g m.1.1), mixedError n g m.1.1 a (b n j m)) ≤
      W*((∑ ψ,Y n ψ)+(2*Real.exp 3)*(n:ℝ)*pureMass g n) := by
    have H := sum_le_sum (s:=(univ : Finset (Fin (R n+1)))) fun j _ =>
      mixed_degree_budget gm ha (show j.val<n by omega) gn (b n j) (hb n j)
    apply H.trans
    simp only [←mul_sum,W,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · rw [sum_comm]
    · have T := mul_le_mul_of_nonneg_right rc
        (show 0≤Real.exp 3*pureMass g n by unfold pureMass; positivity)
      push_cast at T ⊢
      linarith only [T]
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right step (by positivity))
    (by positivity)).trans_eq
  unfold G
  rw [mul_div_assoc, mul_assoc]
  congr 1
  simp only [add_div,add_mul,sum_div,sum_mul,pow_succ]
  ring

end SuperPolyChar2.Part52MixedPrimeBV
#print axioms SuperPolyChar2.Part52MixedPrimeBV.mixed_degree_budget

#print axioms SuperPolyChar2.Part52MixedPrimeBV.mixed_bv
