import SuperPolyChar2.Part53GeneralRoughWindow
import SuperPolyChar2.Part53GeneralBoxNormalization

/-! # Actual generalized binary ray-to-Walsh mixed mode estimates -/
namespace SuperPolyChar2.Part53GeneralMixedModes
open Polynomial Finset Filter Char2Chowla.Part27a1
open Part53MixedActualAssembly Part53HayesBinary Part53ArithmeticBoxes Part53ActualRayPhase
open Part53GeneralRoughRay Part53GeneralRoughWindow Part53RaySeries Part53ActualBandResidual
open Part53MixedBandBridge Part53U3BandVariance Part53FixedRoughBinPrime
open Part53GeneralPooledLimit (strictCut strictCut_factor_cap)
open Part53GeneralBoxNormalization (strictProfile)
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 950000
abbrev F := ZMod 2

theorem transform_strict_rough {n k : ℕ} {M : F[X]} (hm : M.Monic) (kn : k≤n)
    {u : ℝ} (d : M.natDegree<strictCut u n)
    (a : F[X]) (b : Digits k) (gamma : Digits n) (s : Population)
    (expansion : ∀ i : Fin n, gamma i=Part53ActualFrequencyBridge.ratBit M a i.val+
      Part53ActualFrequencyBridge.upperBit b i) :
    |Part53BoxParseval.transform (strictProfile u s n) gamma| =
      ‖weightedMode (binaryPhase (AdjoinRoot.mk M a) b) (roughWeightAt s n (strictCut u n))‖ := by
  let v : MonicDegK F n→ℝ := fun P =>
    if Rough (strictCut u n) P.val then profileSign s P.val else 0
  have h := transform_weightedMode hm kn a b gamma expansion v (fun P hn => by
    apply rough_finite_unit hm P.property.1 d
    by_contra hh
    exact hn (ite_eq_right hh))
  have eq : (fun P => ((2:ℂ)^n)⁻¹*(v P:ℂ)) = roughWeightAt s n (strictCut u n) := by
    funext P
    by_cases hd : Rough (strictCut u n) P.val <;> simp [v,roughWeightAt,hd,profileSign_cast]
  have vp : (fun x => v (monicOf x)) = strictProfile u s n := by
    funext x
    simp only [strictProfile,v,←profileSign_cast,Complex.ofReal_re]
  rw [eq,vp] at h
  simpa [norm_mul,leading_sign_norm] using congrArg norm h

private theorem ray_card_real {M : F[X]} (hm : M.Monic) {k D : ℕ}
    [Fintype (MulChar (Ray M k) ℂ)] (w : M.natDegree+k≤D) :
    (Fintype.card (MulChar (Ray M k) ℂ):ℝ)≤(2:ℝ)^D := by
  exact_mod_cast (Part53ActualBandResidual.ray_character_card hm k).trans (Nat.pow_le_pow_right (by decide) w)

/-- No analytic input beyond the uniform actual amplitude of the
rough ray. Prime amplitude retains its old unconditional bound. -/
theorem selected_general_mode_bound {u : ℝ} (hu : 1<u) {n D : ℕ} {gamma : Digits n}
    (m : Mode n gamma) [Fintype (MulChar (Ray m.M m.k) ℂ)]
    (D1 : 1≤D) (n1 : 0<n) (kn : m.k≤n) (window : m.M.natDegree+m.k≤D)
    (dm : m.M.natDegree<strictCut u n) (s : Population) {C : ℝ} (C2 : 2≤C)
    (roughAmp : ∀ chi : Ray m.M m.k→*ℂ,
      ‖weightedMode chi (roughWeightAt s n (strictCut u n))‖≤C/(n:ℝ)) :
    let cap := (C/(n:ℝ))*m.principal+(C/(n:ℝ))*m.exceptional D+strictWindowError u D n
    |Part53BoxParseval.transform (primeProfile n) gamma|≤cap ∧
    |Part53BoxParseval.transform (strictProfile u s n) gamma|≤cap := by
  let W := roughWeightAt s n (strictCut u n)
  let U : ℝ := C/(n:ℝ)
  let a := AdjoinRoot.mk m.M m.a
  let b := m.b
  let z := strictCut u n
  let P := factorError D z n/(n:ℝ)
  let R := generalRoughBudget ⌈u⌉₊ n z (factorError D z n)
  have zle : z≤n := strictCut_le_degree hu n1
  have dn : m.M.natDegree<n := dm.trans_le zle
  have P0 : 0≤P := div_nonneg (factorError_nonneg _ _ _) (by positivity)
  have R0 : 0≤R := generalRoughBudget_nonneg (factorError_nonneg _ _ _)
  have e0 : 0≤P+R := add_nonneg P0 R0
  have pc (χ : MulChar (Ray m.M m.k) ℂ) :
      ‖weightedMode (fun g => χ g) (primeWeight n)‖≤U :=
    (prime_amplitude m.monic n1 χ.toMonoidHom).trans
      (div_le_div_of_nonneg_right (by linarith : (1:ℝ)≤C) (by positivity))
  have rc (χ : MulChar (Ray m.M m.k) ℂ) :
      ‖weightedMode (fun g => χ g) W‖≤U := roughAmp χ.toMonoidHom
  have card := ray_card_real m.monic window
  have res {χ : MulChar (Ray m.M m.k) ℂ} (h : SmallRoots D χ.toMonoidHom) :
      ‖weightedMode (fun g => χ g) W‖≤R :=
    strict_real_nonexceptional_cap m.monic hu D1 n1 χ.toMonoidHom h s
  by_cases ex : ∃ e : MulChar (Ray m.M m.k) ℂ, e≠1 ∧ ExceptionalRoot D e.toMonoidHom
  · let e := Classical.choose ex
    obtain ⟨en,he⟩ := Classical.choose_spec ex
    have off := nonexceptional_rows_small m.monic D1 window e en he
    have ph := prime_rough_two_atom m.monic D1 zle n1 a b W e en.symm R0
      (pc 1) (pc e) (rc 1) (rc e) off (fun χ h₁ h₂ => res (off χ h₁ h₂))
    have size := add_le_add (le_refl (U*‖selectedCoefficient m.monic 1 a b‖+
        U*‖selectedCoefficient m.monic e a b‖)) (mul_le_mul_of_nonneg_right card e0)
    dsimp
    rw [transform_prime m.monic kn dn m.a m.b gamma m.expand,
      transform_strict_rough m.monic kn dm m.a m.b gamma s m.expand]
    simpa only [Mode.principal,Mode.exceptional,Mode.exception,dite_eq_left ex,Option.elim_some,
      U,a,b,W,P,R,z,e,strictWindowError]
      using And.intro (ph.1.trans size) (ph.2.trans size)
  · have nonprincipal (χ : MulChar (Ray m.M m.k) ℂ) (h : χ≠1) : ∃ g, χ.toMonoidHom g≠1 := by
      by_contra! z
      apply h
      apply MulChar.ext
      intro g
      exact (z g).trans (MulChar.one_apply g.isUnit).symm
    have small (χ : MulChar (Ray m.M m.k) ℂ) (h : χ≠1) : SmallRoots D χ.toMonoidHom := by
      rcases small_or_exceptional m.monic window χ.toMonoidHom (nonprincipal χ h) with hs|he
      · exact hs
      · exact (ex ⟨χ,h,he⟩).elim
    have hA := binary_one_atom m.monic a b (primeWeight n) e0 (pc 1) (fun χ h =>
      (normalized_prime_residual m.monic D1 zle n1 χ.toMonoidHom
        (small χ h)).trans (le_add_of_nonneg_right R0))
    have hB := binary_one_atom m.monic a b W e0 (rc 1) (fun χ h =>
      (res (small χ h)).trans (le_add_of_nonneg_left P0))
    have size := add_le_add (le_refl (U*‖selectedCoefficient m.monic 1 a b‖))
      (mul_le_mul_of_nonneg_right card e0)
    dsimp
    rw [transform_prime m.monic kn dn m.a m.b gamma m.expand,
      transform_strict_rough m.monic kn dm m.a m.b gamma s m.expand]
    simpa only [Mode.principal,Mode.exceptional,Mode.exception,dite_eq_right ex,Option.elim_none,
      mul_zero,add_zero,U,a,b,W,P,R,z,strictWindowError] using And.intro (hA.trans size) (hB.trans size)

end
end SuperPolyChar2.Part53GeneralMixedModes
#print axioms SuperPolyChar2.Part53GeneralMixedModes.transform_strict_rough
#print axioms SuperPolyChar2.Part53GeneralMixedModes.selected_general_mode_bound
