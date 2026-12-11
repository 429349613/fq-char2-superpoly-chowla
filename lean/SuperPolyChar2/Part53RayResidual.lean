import SuperPolyChar2.Part53RayInversion
import SuperPolyChar2.Part53ProductEnergy

/-! # Isolating principal and exceptional components in the actual ray inversion -/
namespace SuperPolyChar2.Part53RayResidual
open Finset Polynomial Char2Chowla.Part27a1 Part53RaySeries Part53RayInversion
open scoped Classical
noncomputable section

/-- Pure finite split of the principal, one exceptional term, and
all remaining character contributions. -/
theorem two_atom_error {I : Type*} [Fintype I] (P E : I) (hne : P ≠ E)
    (a c : I→ℂ) {s eps : ℝ} (hd : 0   ≤   eps)
    (pB : ‖a P‖  ≤  s) (eB : ‖a E‖  ≤  s)
    (small : ∀ i, i ≠ P → i ≠ E → ‖a i‖  ≤  eps)
    (coeff : ∀ i, ‖c i‖  ≤  1) :
    ‖∑ i,c i*a i‖  ≤  s*‖c P‖+s*‖c E‖+(Fintype.card I:ℝ)*eps := by
  let S : Finset I := (univ.erase P).erase E
  let f := fun i => c i*a i
  have eP : P ∈ (univ : Finset I) := mem_univ _
  have eE : E ∈ (univ : Finset I).erase P := mem_erase.mpr ⟨hne.symm,mem_univ _⟩
  have aP := sum_erase_add univ f eP
  have aE := sum_erase_add (univ.erase P) f eE
  have H : (∑ i,f i)=(∑ i∈S,f i)+f E+f P := by
    rw [←aP,←aE]
  have rem : ‖∑ i∈S,f i‖  ≤  (Fintype.card I:ℝ)*eps := by
    calc
      _   ≤   ∑ i∈S,‖f i‖ := norm_sum_le _ _
      _   ≤   ∑ _i∈S,eps := sum_le_sum (fun i hi => by
        have hn := (mem_erase.mp hi).1
        have hm := (mem_erase.mp (mem_erase.mp hi).2).1
        rw [show f i=c i*a i from rfl,norm_mul]
        simpa only [one_mul] using mul_le_mul (coeff i) (small i hm hn) (norm_nonneg _) (by norm_num : (0:ℝ)  ≤  1))
      _   ≤   _ := by
        simp only [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ S) hd
  change ‖∑ i,f i‖   ≤   _
  rw [H]
  have BP : ‖f P‖  ≤  s*‖c P‖ := by
    rw [show f P=c P*a P from rfl,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right pB (norm_nonneg _)
  have BE : ‖f E‖  ≤  s*‖c E‖ := by
    rw [show f E=c E*a E from rfl,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right eB (norm_nonneg _)
  have split := (norm_add_le _ (f P)).trans
    (add_le_add (norm_add_le (∑ i∈S,f i) (f E)) (le_refl ‖f P‖))
  linarith only [split,rem,BP,BE]

theorem rayCoefficient_norm_le {G : Type*} [CommGroup G] [Fintype G]
    (phase : G→ℂ) (h : ∀ g,‖phase g‖  ≤  1) (chi : MulChar G ℂ) :
    ‖rayCoefficient phase chi‖  ≤  1 := by
  have pos : (0:ℝ)<(Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  have N (g : G) : ‖chi g‖=1 := by
    have e : (chi g)^(Fintype.card G)=1 := by
      rw [←map_pow,pow_card_eq_one,map_one]
    exact Complex.norm_eq_one_of_pow_eq_one e Fintype.card_ne_zero
  unfold rayCoefficient
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ pos,one_mul]
  apply (norm_sum_le _ _).trans
  calc
    _   ≤   ∑ _g : G,(1:ℝ) := sum_le_sum (fun g _ => by rw [norm_mul,N,mul_one]; exact h g)
    _ = _ := by simp

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

theorem actual_monic_two_atom {M : K[X]} {k n : ℕ} [Fintype (Ray M k)]
    [Fintype (MulChar (Ray M k) ℂ)] (phase : Ray M k→ℂ)
    (unit : ∀ g, ‖phase g‖  ≤  1) (W : MonicDegK K n→ℂ)
    (E : MulChar (Ray M k) ℂ) (hE : 1 ≠ E) {s eps : ℝ} (hd : 0   ≤   eps)
    (h₁ : ‖∑ P,W P*((point M k n P).elim 0 (1 : MulChar (Ray M k) ℂ))‖  ≤  s)
    (h₂ : ‖∑ P,W P*((point M k n P).elim 0 E)‖  ≤  s)
    (hn : ∀ chi : MulChar (Ray M k) ℂ, chi ≠ 1 → chi ≠ E →
      ‖∑ P,W P*((point M k n P).elim 0 chi)‖  ≤  eps) :
    ‖∑ P,W P*((point M k n P).elim 0 phase)‖   ≤  
      s*‖rayCoefficient phase 1‖+s*‖rayCoefficient phase E‖+
        (Fintype.card (MulChar (Ray M k) ℂ):ℝ)*eps := by
  rw [monic_ray_inversion]
  exact two_atom_error 1 E hE _ _ hd h₁ h₂ hn
    (rayCoefficient_norm_le phase unit)

/-- A product estimate in the form used by the additive Parseval
off-box variance, with a uniform nonexceptional character error. -/
theorem two_atom_product_energy {I : Type*} (T : Finset I) (a b : I→ℂ)
    (p e : I→ℝ) {s r : ℝ} (hs : 0 ≤ s) (hr : 0  ≤  r)
    (pos : ∀ i∈T, 0  ≤  p i ∧ 0  ≤  e i)
    (ap : ∀ i∈T, ‖a i‖ ≤ s*p i+s*e i+r ∧ ‖b i‖ ≤ s*p i+s*e i+r) :
    (∑ i∈T,‖a i*b i‖^2)  ≤ 
      27*(s^4*((∑ i∈T,(p i)^4)+(∑ i∈T,(e i)^4))+(T.card:ℝ)*r^4) := by
  have H := Part53ProductEnergy.sum_bound T p e (fun _=>r) (fun i=>‖a i‖) (fun i=>‖b i‖) hs
    (fun i hi=>⟨(pos i hi).1,(pos i hi).2,hr⟩)
    (fun i hi=>by simpa only [abs_of_nonneg (norm_nonneg (a i)), abs_of_nonneg (norm_nonneg (b i))] using ap i hi)
  simpa only [norm_mul,sum_const,nsmul_eq_mul] using H

end
end SuperPolyChar2.Part53RayResidual
#print axioms SuperPolyChar2.Part53RayResidual.actual_monic_two_atom
#print axioms SuperPolyChar2.Part53RayResidual.two_atom_product_energy

