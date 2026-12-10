import SuperPolyChar2.Part47kCharacterTypeI
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.NumberTheory.GaussSum

/-! # Complete boxes for primitive polynomial characters

Primitivity is expressed by the usual kernel test on every proper divisor
of the modulus. The two moduli in a Gram entry need not be coprime.
-/
namespace SuperPolyChar2.Part48b

open Polynomial Finset Char2Chowla.Part27a1 Part47c Part47e Part32a
open scoped Classical ComplexConjugate

variable {K : Type*} [Field K]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

/-- A character is nontrivial on the kernel of reduction to every proper
divisor. This definition includes the conductor one. -/
def Primitive {m : K[X]} (χ : PolynomialCharacter m) : Prop :=
  ∀ d : K[X], d ∣ m → ¬ m ∣ d → ∃ a : K[X], IsCoprime a m ∧ d ∣ a-1 ∧ χ.value a ≠ 1

/-- Distinct primitive moduli of the same degree are separated by a unit
on which one character is nontrivial and the other is one. -/
theorem primitive_separation {m n : K[X]} (hm : m.Monic) (hn : n.Monic)
    (hd : m.natDegree=n.natDegree) (hne : m≠n) (χ : PolynomialCharacter m)
    (prim : Primitive χ) (ψ : PolynomialCharacter n) :
    ∃ w : K[X], IsCoprime w (m*n) ∧ χ.value w ≠ 1 ∧ ψ.value w = 1 := by
  have nd : ¬m∣gcd m n := fun h => hne
    (eq_of_monic_of_dvd_of_natDegree_le hm hn (h.trans (gcd_dvd_right ..)) hd.ge).symm
  obtain ⟨a,ha,ht,hv⟩ := prim (gcd m n) (gcd_dvd_left ..) nd
  obtain ⟨s,v,bez⟩ := (gcd_dvd_iff_exists m n).mp ht
  let w := 1+n*v
  have wm : m ∣ w-a := ⟨-s, by dsimp [w]; linear_combination -bez⟩
  have wn : n ∣ w-1 := ⟨v,by dsimp [w];ring⟩
  have cm := χ.periodic w a wm
  have cn := ψ.periodic w 1 wn
  rw [map_one] at cn
  have nz {D : K[X]} (c : PolynomialCharacter D) {x} (h : c.value x≠0) : IsCoprime x D := by
    by_contra h'
    have z := c.norm_eq x
    rw [ite_eq_right h',norm_eq_zero] at z
    exact h z
  have anum : χ.value a≠0 := norm_ne_zero_iff.mp (by rw [χ.norm_eq,ite_eq_left ha];norm_num)
  exact ⟨w,IsCoprime.mul_right_iff.mpr ⟨nz χ (cm ▸ anum), nz ψ (cn ▸ one_ne_zero)⟩,cm ▸ hv,cn⟩

variable [Fintype K]

/-- Exact distribution modulo an arbitrary monic polynomial in a translated
complete monic layer; the test function takes values in any additive monoid. -/
theorem complete_sum {V : Type*} [AddCommMonoid V] {m : K[X]} (hm : m.Monic)
    (g : K[X]→V) (periodic : ∀ u v, m∣u-v → g u=g v)
    {N : ℕ} (hd : m.natDegree≤N) {a : K[X]} (cop : IsCoprime m a) (b : K[X]) :
    (∑ F : MonicDegK K N, g (a*F.1+b)) =
      (qK K^(N-m.natDegree)) • ∑ x : degreeLT K m.natDegree, g x.1 := by
  classical
  let res (F : MonicDegK K N) : degreeLT K m.natDegree :=
    ⟨(a*F.1+b)%ₘm,modByMonic_mem_degreeLTK hm _⟩
  rw [←sum_fiberwise_of_maps_to (t:=univ) (g:=res) (fun _ _=>mem_univ _),Finset.smul_sum]
  apply sum_congr rfl
  intro x _
  have equiv (F : MonicDegK K N) : res F=x ↔ m∣(a*F.1+b)-x.1 := by
    rw [←modByMonic_eq_zero_iff_dvd hm,sub_modByMonic,modByMonic_eq_self_of_mem_degreeLTK hm x.2,sub_eq_zero]
    exact Subtype.ext_iff
  have mult : (univ.filter (fun F => res F=x)).card=qK K^(N-m.natDegree) := by
    convert Part34.card_monicDegK_ap_dvd_eq (w':=b-x.1) hm cop hd using 2
    ext F
    simp only [mem_filter,mem_univ,true_and,equiv,add_sub_assoc]
  rw [←mult,←sum_const]
  apply sum_congr rfl
  intro F hF
  exact periodic _ _ ((equiv F).mp (mem_filter.mp hF).2)

private theorem mixed_sum_zero {m n : K[X]} (hm : m.Monic) (hn : n.Monic)
    (χ : PolynomialCharacter m) (ψ : PolynomialCharacter n) {w : K[X]}
    (cop : IsCoprime w (m*n)) (neq : χ.value w*conj (ψ.value w) ≠ 1)
    {N : ℕ} (hN : m.natDegree+n.natDegree≤N) (b : K[X]) :
    ∑ F : MonicDegK K N, χ.value (F.1+b)*conj (ψ.value (F.1+b)) = 0 := by
  let g (f : K[X]) := χ.value f*conj (ψ.value f)
  have per (u v : K[X]) (h : m*n∣u-v) : g u=g v := by
    dsimp only [g];rw [χ.periodic u v ((dvd_mul_right ..).trans h),
      ψ.periodic u v ((dvd_mul_left ..).trans h)]
  have deg : (m*n).natDegree≤N := by rwa [hm.natDegree_mul hn]
  have e := (complete_sum (hm.mul hn) g per deg cop.symm (w*b)).trans
    (complete_sum (hm.mul hn) g per deg isCoprime_one_right b).symm
  simp only [one_mul,←mul_add,map_mul,g] at e
  have z : (χ.value w * conj (ψ.value w)) *
      (∑ F : MonicDegK K N, χ.value (F.1+b)*conj (ψ.value (F.1+b))) =
      ∑ F : MonicDegK K N, χ.value (F.1+b)*conj (ψ.value (F.1+b)) := by
    rw [mul_sum]
    exact (sum_congr rfl fun _ _=>by ring).trans e
  exact (mul_eq_zero.mp (show (χ.value w*conj (ψ.value w)-1)*_ = 0 by linear_combination z)).resolve_left
    (sub_ne_zero.mpr neq)

theorem distinct_moduli_orthogonal {m n : K[X]} (hm : m.Monic) (hn : n.Monic)
    (hd : m.natDegree=n.natDegree) (hne : m≠n) (χ : PolynomialCharacter m)
    (prim : Primitive χ) (ψ : PolynomialCharacter n)
    {N : ℕ} (hN : 2*m.natDegree≤N) (b : K[X]) :
    ∑ F : MonicDegK K N, χ.value (F.1+b)*conj (ψ.value (F.1+b)) = 0 := by
  obtain ⟨w,hw,hχ,hψ⟩ := primitive_separation hm hn hd hne χ prim ψ
  apply mixed_sum_zero hm hn χ ψ hw _ (by omega) b
  simpa only [hψ,map_one,mul_one] using hχ

theorem same_modulus_orthogonal {m : K[X]} (hm : m.Monic)
    (χ ψ : PolynomialCharacter m) (hne : χ≠ψ)
    {N : ℕ} (hN : 2*m.natDegree≤N) (b : K[X]) :
    ∑ F : MonicDegK K N, χ.value (F.1+b)*conj (ψ.value (F.1+b)) = 0 := by
  obtain ⟨w,hw⟩ : ∃ w,χ.value w ≠ ψ.value w := by
    by_contra! eq
    apply hne
    cases χ;cases ψ; congr 1; exact MonoidHom.ext eq
  have cop : IsCoprime w m := by
    by_contra h
    have a := χ.norm_eq w
    have c := ψ.norm_eq w
    simp only [ite_eq_right h,norm_eq_zero] at a c
    exact hw (a.trans c.symm)
  have unitNorm : ‖ψ.value w‖=1 := by rw [ψ.norm_eq,ite_eq_left cop]
  apply mixed_sum_zero hm hm χ ψ (IsCoprime.mul_right_iff.mpr ⟨cop,cop⟩) _ (by omega) b
  intro eq
  apply hw
  have mul : conj (ψ.value w)*ψ.value w = 1 := by rw [Complex.conj_mul',unitNorm];norm_num
  calc _ = χ.value w * (conj (ψ.value w)*ψ.value w) := by rw [mul,mul_one]
       _ = _ := by rw [←mul_assoc,eq,one_mul]

end SuperPolyChar2.Part48b
