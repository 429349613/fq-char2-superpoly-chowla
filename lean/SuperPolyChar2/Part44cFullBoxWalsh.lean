import SuperPolyChar2.Part43dFullHeightBox
import SuperPolyChar2.Part41m2ConcreteWalsh

/-! # Walsh coefficients of the binary Möbius function on an entire polynomial box -/
namespace SuperPolyChar2.Part44c
open Filter Finset Polynomial Char2Chowla.Part25d1 Char2Chowla.Part27a1 Char2Chowla.Part30a
open SuperPolyChar2.Part35
open scoped Classical Topology
abbrev F := ZMod 2
noncomputable local instance (d : ℕ) : Fintype (MonicDegK F d) := fintypeMonicDegK F d
noncomputable local instance (d : ℕ) : Fintype (degreeLT F d) := fintypeDegreeLTK F d

private theorem sign_eq (x : ZMod 2) : walshSign x=(Char2Chowla.Part1.signZ2 x:ℝ) := by
  unfold walshSign Char2Chowla.Part1.signZ2;split_ifs <;>norm_num

private theorem monic_sum_rate :
    ∃ C : ℝ, 0<C ∧ ∀ j : ℕ, ∀ χ : F[X]→+ZMod 2,
      |∑ z : MonicDegK F j, walshSign (χ z.1)*(muK z.1:ℝ)| ≤ C*(2:ℝ)^((79/80:ℝ)*j) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Part41m.moving_walsh_one (K:=F))
  let C := (2:ℝ)^(N+1)
  have hC : 1≤C := one_le_pow₀ (by norm_num)
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  intro j χ
  by_cases hj : N+1≤j
  · have h := hN j (by omega) (fun _ : Fin 1 => (0:F[X])) (fun _ _ _ => Subsingleton.elim ..)
      (fun _ => by rw [natDegree_zero];omega) χ
    have ident : fullSpaceWalshCorrK F (fun _ : Fin 1 => (0:F[X])) j χ =
        (∑ z : MonicDegK F j,walshSign (χ z.1)*(muK z.1:ℝ))/(2:ℝ)^j := by
      simp only [fullSpaceWalshCorrK,fullSpacePhaseCorrK,Fin.prod_univ_one,add_zero,Int.cast_sum,
        Int.cast_mul,sign_eq,one_div_mul_eq_div,show qK F=2 by decide,Nat.cast_ofNat]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)
    rw [ident,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^j)] at h
    rw [show qK F=2 by decide,Nat.cast_ofNat] at h
    refine ((div_le_iff₀ (by positivity)).mp h).trans ?_
    have he : (2:ℝ)^(-(1/80:ℝ)*j)*(2:ℝ)^j=(2:ℝ)^((79/80:ℝ)*j) := by
      rw [←Real.rpow_natCast (2:ℝ) j,←Real.rpow_add (by norm_num : 0<(2:ℝ))]
      congr 1;ring
    rw [he]
    exact le_mul_of_one_le_left (by positivity) hC
  · have trivial : |∑ z : MonicDegK F j,walshSign (χ z.1)*(muK z.1:ℝ)|≤(2:ℝ)^j := by
      apply (Finset.abs_sum_le_sum_abs ..).trans
      calc _ ≤ ∑ _z : MonicDegK F j,(1:ℝ) := Finset.sum_le_sum (fun z _ => by
             rw [abs_mul,show |walshSign (χ z.1)|=1 by unfold walshSign;split <;> norm_num,one_mul]
             exact_mod_cast abs_muK_le_one z.1)
           _ = _ := by simp [card_monicDegK,show qK F=2 by decide]
    apply trivial.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega : j≤N+1)).trans ?_)
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (by norm_num) (by positivity))

/-- On the entire coefficient box, including zero and all leading degrees,
the largest normalized Walsh coefficient has the monic exponent up to the
factor D. This is uniform in every additive character of the box. -/
theorem full_box_walsh :
    ∃ C : ℝ,0<C ∧ ∀ D : ℕ, ∀ γ : degreeLT F D→+ZMod 2,
      |walshHat (fun x : degreeLT F D => (muK x.1:ℝ)) γ|≤C*D*(2:ℝ)^(-(1/80:ℝ)*D) := by
  obtain ⟨C,hC,H⟩ := monic_sum_rate
  refine ⟨C,hC,?_⟩
  intro D γ
  let χ := extendCharFromDegreeLTK D γ
  have ev (x : degreeLT F D) : χ x.1=γ x := by
    apply congrArg γ
    apply Subtype.ext
    exact (modByMonic_eq_self_iff (monic_X_pow D)).mpr (by rw [degree_X_pow];exact mem_degreeLT.mp x.2)
  have hc : (Fintype.card (degreeLT F D):ℝ)=(2:ℝ)^D := by
    rw [card_degreeLTK,show qK F=2 by decide,Nat.cast_pow,Nat.cast_ofNat]
  rw [walshHat,one_div_mul_eq_div,hc,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^D),
    div_le_iff₀ (by positivity)]
  simp_rw [←ev]
  rw [Part43d.sum_mu_box_by_degree D (fun z => walshSign (χ z))]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have term (i : Fin D) := (H i χ).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt.le : (i:ℝ)≤D) (by norm_num : 0≤(79/80:ℝ)))) hC.le)
  apply (Finset.sum_le_sum (fun i _ => term i)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←Real.rpow_natCast (2:ℝ) D, mul_assoc (C*D),←Real.rpow_add (by norm_num : 0<(2:ℝ))]
  rw [show -(1/80:ℝ)*D+D=(79/80:ℝ)*D by ring]
  ring

end SuperPolyChar2.Part44c
