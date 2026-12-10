import SuperPolyChar2.Part41n7LiouvilleReduction
import SuperPolyChar2.Part41pUniformity

/-! # Liouville uniformity norms and the Walsh spectrum at moving shifts -/
namespace SuperPolyChar2.Part41p

open Polynomial Finset Filter Char2Chowla.Part25b1 Char2Chowla.Part25d1
open Char2Chowla.Part27a1 SuperPolyChar2.Part32d SuperPolyChar2.Part34
open SuperPolyChar2.Part35 SuperPolyChar2.Part39a
open scoped Classical Topology
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The Liouville product on the lower coefficients of a monic polynomial. -/
noncomputable def prodLiouvilleOnVnK {k : ℕ} (h : Fin k → K[X]) (n : ℕ)
    (x : degreeLT K n) : ℝ := ∏ i, (lamK ((monicOfDegLT n x).1+h i):ℝ)

omit [Fintype K] in
private theorem lambda_cube_row {k s n : ℕ} (h : Fin k → K[X])
    (H : Fin s → degreeLT K n) (x : degreeLT K n) :
    iterDelta H (prodLiouvilleOnVnK h n) x =
      ∏ i, (lamK ((monicOfDegLT n x).1+flatShiftsK h H i):ℝ) := by
  classical
  let e₁ : Fin k × Fin (2^s) ≃ Fin (k*2^s) := finProdFinEquiv
  let e₂ : Fin (2^s) ≃ (Fin s → Bool) :=
    ((Fintype.equivFin (Fin s → Bool)).trans (finCongr (by simp))).symm
  unfold iterDelta prodLiouvilleOnVnK
  rw [← Equiv.prod_comp e₁,Fintype.prod_prod_type,Finset.prod_comm]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [←Equiv.prod_comp e₂]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  apply congrArg (fun t : K[X] => (lamK t:ℝ))
  have hadd : (x+∑ a : Fin s, if e₂ j a then H a else 0).1 =
      x.1 + ∑ a : Fin s, if e₂ j a then (H a).1 else 0 := by
    rw [AddSubmonoid.coe_add]
    congr 1
    change (degreeLT K n).subtype (∑ a : Fin s, if e₂ j a then H a else 0)=_
    rw [map_sum]
    exact sum_congr rfl (fun a _ => by split_ifs <;> rfl)
  change X^n+(x+∑ a : Fin s, if e₂ j a then H a else 0).1+h i =
    X^n+x.1+flatShiftsK h H (e₁ (i,j))
  rw [hadd]
  simp only [flatShiftsK,e₁,Equiv.symm_apply_apply]
  change X^n+(x.1+∑ a : Fin s, if e₂ j a then (H a).1 else 0)+h i =
    X^n+x.1+(h i+∑ a : Fin s, if e₂ j a then (H a).1 else 0)
  ring

/-- Averaging over the base first gives the ordinary Liouville correlation
at the flattened cube of shifts, including colliding cubes. -/
theorem liouville_gowers_cube_identity {s k n : ℕ} (h : Fin k → K[X]) :
    gowersNormPow s (prodLiouvilleOnVnK h n) =
      wAvg (fun H : Fin s → degreeLT K n => liouvilleFullSpaceCorrK K (flatShiftsK h H) n) := by
  classical
  have row (H : Fin s → degreeLT K n) :
      (∑ x : degreeLT K n, iterDelta H (prodLiouvilleOnVnK h n) x)/(qK K:ℝ)^n =
        liouvilleFullSpaceCorrK K (flatShiftsK h H) n := by
    unfold liouvilleFullSpaceCorrK
    rw [Int.cast_sum,one_div_mul_eq_div]
    simp_rw [lambda_cube_row,Int.cast_prod]
    exact congrArg (·/(qK K:ℝ)^n) ((monicOfDegLT n).sum_comp
      (fun a : MonicDegK K n => ∏ i, (lamK (a.1+flatShiftsK h H i):ℝ)))
  unfold gowersNormPow wAvg
  simp_rw [←row]
  change (1/((Fintype.card (degreeLT K n):ℝ)^(s+1)))*
    ∑ x : degreeLT K n,∑ H : Fin s → degreeLT K n,iterDelta H (prodLiouvilleOnVnK h n) x = _
  rw [Finset.sum_comm,←Finset.sum_div,Fintype.card_fun,Fintype.card_fin,card_degreeLTK]
  push_cast
  rw [one_div_mul_eq_div,div_div,pow_succ,mul_comm ((qK K:ℝ)^n)]

/-- Each injective cube uses the supplied bound at order k·2^s.
The other cubes cost only their density. -/
theorem liouville_gowers_power_le {s k n : ℕ} (hn : 1≤n) (h : Fin k → K[X])
    (hi : Function.Injective h) (hd : ∀ i, (h i).natDegree<n) {E : ℝ} (hE : 0≤E)
    (H : ∀ z : Fin (k*2^s) → K[X], Function.Injective z → (∀ i, (z i).natDegree<n) →
      |liouvilleFullSpaceCorrK K z n|≤E) :
    gowersNormPow s (prodLiouvilleOnVnK h n) ≤ ((k*k*2^s:ℕ):ℝ)/(qK K:ℝ)^n + E := by
  classical
  let Bad (z : Fin s → degreeLT K n) := ¬Function.Injective (flatShiftsK h z)
  let C (z : Fin s → degreeLT K n) := liouvilleFullSpaceCorrK K (flatShiftsK h z) n
  have hp (z : Fin s → degreeLT K n) : C z ≤ (if Bad z then 1 else 0)+E := by
    by_cases hz : Bad z
    · rw [ite_eq_left hz]
      exact (le_abs_self _).trans ((abs_liouvilleFullSpaceCorrK_le_one _ n).trans (le_add_of_nonneg_right hE))
    · rw [ite_eq_right hz,zero_add]
      exact (le_abs_self _).trans (H _ (Classical.not_not.mp hz) (flatShiftsK_natDegree_lt hn hd z))
  rw [liouville_gowers_cube_identity]
  apply (Part41a.mean_mono hp).trans
  have den : 0< ((qK K:ℝ)^n)^s := pow_pos (pow_pos (by exact_mod_cast qK_pos (K:=K)) _) _
  simp only [wAvg,sum_add_distrib,add_div,sum_boole,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,
    Fintype.card_fin,card_degreeLTK,Nat.cast_pow,mul_div_cancel_left₀ _ den.ne']
  exact add_le_add (bad_shift_tuple_density_le_K (r:=s) (n:=n) hi) le_rfl

/-- Exponential decay of every positive Gowers norm for products of
Liouville values at distinct moving shifts. -/
theorem moving_liouville_gowers_exponential (s k : ℕ) (hs : 1 ≤ s) (hk : 1≤k) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ h : Fin k → K[X],
      Function.Injective h → (∀ i, (h i).natDegree<n) →
      (gowersNormPow s (prodLiouvilleOnVnK h n))^((1:ℝ)/(2:ℝ)^s) ≤
        C*(qK K:ℝ)^(-c*n) := by
  let l := k*2^s
  have hl : 1≤l := Nat.mul_pos hk (by positivity)
  let δ := Part41n.lambdaRate l (Part41n6.rate l/2)
  have hδ : 0<δ := Part41n.lambdaRate_pos hl (half_pos (Part41n6.rate_pos _))
  let a := min 1 δ
  have ha : 0<a := lt_min one_pos hδ
  let M : ℝ := (k*k*2^s:ℕ)
  have hM : 0≤M := Nat.cast_nonneg _
  obtain ⟨C,hC,H⟩ := Part41n.liouvilleFullSpaceCorrK_exponential (K:=K) l hl
  let q : ℝ := qK K
  have hq : 0<q := by dsimp only [q];exact_mod_cast qK_pos (K:=K)
  have hq1 : 1≤q := by dsimp only [q];exact_mod_cast (show 1≤qK K by have := qK_pos (K:=K);omega)
  refine ⟨a/(2:ℝ)^s,(M+C)^((1:ℝ)/(2:ℝ)^s),div_pos ha (by positivity),
    Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos hM hC) _,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n hn hn1 h hi hd
  have b := liouville_gowers_power_le hn1 h hi hd (mul_nonneg hC.le (Real.rpow_nonneg hq.le _)) hn
  have hA : 1/q^n≤q^(-a*n) := by
    rw [Part41k.inv_nat_pow q hq]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by
      have h := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) δ) (Nat.cast_nonneg (α:=ℝ) n)
      dsimp only [a];linarith)
  have hD : q^(-δ*n)≤q^(-a*n) := Real.rpow_le_rpow_of_exponent_le hq1
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..)) (Nat.cast_nonneg _))
  have hh : gowersNormPow s (prodLiouvilleOnVnK h n) ≤ (M+C)*q^(-a*n) := by
    apply b.trans
    change M/q^n+C*q^(-δ*n)≤_
    rw [div_eq_mul_one_div M,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hA hM) (mul_le_mul_of_nonneg_left hD hC.le)
  have hh' := Real.rpow_le_rpow (Char2Chowla.Part25d3.gowersNormPow_nonneg s hs _) hh
    (by positivity : 0≤(1:ℝ)/(2:ℝ)^s)
  rw [Real.mul_rpow (add_nonneg hM hC.le) (Real.rpow_nonneg hq.le _),←Real.rpow_mul hq.le] at hh'
  apply hh'.trans_eq
  change (M+C)^_ *q^_= (M+C)^_*q^_
  congr 2
  ring

/-- Walsh coefficients on the freely varying lower coefficients of the monic
layer, uniformly in the character and the distinct moving shifts. -/
theorem moving_liouville_walsh_spectrum (k : ℕ) (hk : 1≤k) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ h : Fin k → K[X],
      Function.Injective h → (∀ i, (h i).natDegree<n) → ∀ χ : degreeLT K n →+ ZMod 2,
      |walshHat (prodLiouvilleOnVnK h n) χ| ≤ C*(qK K:ℝ)^(-c*n) := by
  obtain ⟨c,C,hc,hC,H⟩ := moving_liouville_gowers_exponential (K:=K) 2 k (by decide) hk
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [H] with n hn h hi hd χ
  let f := prodLiouvilleOnVnK h n
  have h4 : |walshHat f χ|^4 ≤ gowersNormPow 2 f := by
    rw [gowers_u2_eq_sum_walshHat_pow_four (degreeLT_add_self_K n)]
    rw [show |walshHat f χ|^4 = walshHat f χ^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]]
    exact Finset.single_le_sum (fun j _ => by positivity : ∀ j ∈ (univ : Finset (degreeLT K n →+ ZMod 2)),0≤walshHat f j^4) (mem_univ χ)
  have he := hn h hi hd
  rw [show (1:ℝ)/(2:ℝ)^2 = (4:ℝ)⁻¹ by norm_num] at he
  apply le_trans _ he
  apply (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) (Char2Chowla.Part25d3.gowersNormPow_nonneg 2 (by decide) _) (by norm_num : (0:ℝ)<4)).mpr
  simpa only [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] using h4

/-- The absolute Walsh coefficient for any additive polynomial character
on the monic layer. Translation by the leading monomial gives a constant sign. -/
theorem moving_liouville_walsh_exponential (k : ℕ) (hk : 1≤k) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ h : Fin k → K[X],
      Function.Injective h → (∀ i, (h i).natDegree<n) → ∀ χ : K[X] →+ ZMod 2,
      |(∑ a : MonicDegK K n, walshSign (χ a.1)*(∏ i, (lamK (a.1+h i):ℝ)))/(qK K:ℝ)^n|
        ≤ C*(qK K:ℝ)^(-c*n) := by
  obtain ⟨c,C,hc,hC,H⟩ := moving_liouville_walsh_spectrum (K:=K) k hk
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [H] with n hn h hi hd χ
  let η := χ.comp (degreeLT K n).subtype.toAddMonoidHom
  have hs : |walshSign (χ ((X:K[X])^n))|=1 := by unfold walshSign;split <;> norm_num
  have e := (monicOfDegLT (K:=K) n).sum_comp
    (fun a : MonicDegK K n => walshSign (χ a.1)*∏ i, (lamK (a.1+h i):ℝ))
  have eq (x : degreeLT K n) : walshSign (χ (monicOfDegLT n x).1) =
      walshSign (χ ((X:K[X])^n))*walshSign (η x) := by
    change walshSign (χ (X^n+x.1))=walshSign (χ (X^n))*walshSign (χ x.1)
    rw [map_add,walshSign_add]
  rw [←e]
  change |(∑ x : degreeLT K n, walshSign (χ (monicOfDegLT n x).1)*prodLiouvilleOnVnK h n x)/(qK K:ℝ)^n| ≤ _
  simp_rw [eq,mul_assoc]
  rw [←Finset.mul_sum,mul_div_assoc,abs_mul,hs,one_mul]
  have ht := hn h hi hd η
  rw [walshHat,card_degreeLTK,Nat.cast_pow,one_div_mul_eq_div] at ht
  exact ht

end SuperPolyChar2.Part41p
