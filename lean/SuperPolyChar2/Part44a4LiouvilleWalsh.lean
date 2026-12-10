import SuperPolyChar2.Part44aWalshScheduleOptima

/-! # Preservation of an exponential Walsh rate under the full square-divisor sum -/
namespace SuperPolyChar2.Part44a
open Filter Finset Polynomial Char2Chowla.Part27a1
open Part32d Part34 Part41j
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Each degree-d square divisor has mean weight q^(-2d), and there are
q^d such divisors. Their geometric sum preserves every rate below one half. -/
theorem liouville_from_walsh_profile {u C : ℝ} (hu : u<1/2) (hC : 0≤C)
    (H : ∀ m : ℕ, ∀ χ : K[X]→+ZMod 2, |singleMuWalshCorrK K m χ|≤C*(qK K:ℝ)^(-u*m))
    (n : ℕ) (χ : K[X]→+ZMod 2) :
    |liouvilleWalshCorrK K n χ| ≤ (C/(1-(qK K:ℝ)^(2*u-1)))*(qK K:ℝ)^(-u*n) := by
  let q := (qK K:ℝ)
  let R := q^(2*u-1)
  have hq : 1<q := by dsimp [q]; exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  have hq0 := zero_lt_one.trans hq
  have hR : R<1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have hR0 : 0≤R := Real.rpow_nonneg hq0.le _
  have hinge (d : ℕ) (hd : d≤n/2) :
      (1/q)^d*(C*q^(-u*((n-2*d:ℕ):ℝ)))=C*q^(-u*n)*R^d := by
    have hcast : ((n-2*d:ℕ):ℝ)=n-2*(d:ℝ) := by
      rw [Nat.cast_sub (by omega : 2*d≤n),Nat.cast_mul,Nat.cast_ofNat]
    rw [hcast,one_div_pow,Part41k.inv_nat_pow q hq0]
    change _ = C*q^(-u*n)*(q^(2*u-1))^d
    rw [←Real.rpow_natCast (q^(2*u-1)) d,←Real.rpow_mul hq0.le,
      mul_left_comm,mul_assoc,←Real.rpow_add hq0,←Real.rpow_add hq0]
    congr 2;ring
  have hgeom : (∑ d ∈ range (n/2+1),R^d)≤1/(1-R) := by
    apply (le_div_iff₀ (sub_pos.mpr hR)).mpr
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hR0 _)
  apply (abs_liouvilleWalshCorrK_le_degree_profile n (fun d => C*q^(-u*((n-2*d:ℕ):ℝ)))
    (fun d _ η => H (n-2*d) η) χ).trans
  calc _ = ∑ d ∈ range (n/2+1), (C*q^(-u*n))*R^d :=
        sum_congr rfl (fun d hd => hinge d (by have := mem_range.mp hd;omega))
       _ = (C*q^(-u*n))*(∑ d ∈ range (n/2+1),R^d) := (mul_sum ..).symm
       _ ≤ (C*q^(-u*n))*(1/(1-R)) := mul_le_mul_of_nonneg_left hgeom
          (mul_nonneg hC (Real.rpow_nonneg hq0.le _))
       _ = _ := by change _ = C/(1-R)*q^(-u*n); ring

/-- The optimized one-point Möbius exponent also holds for the ordinary
single Liouville Walsh coefficient over every finite characteristic-two field. -/
theorem one_point_liouville_walsh {δ : ℝ} (hδ : 0<δ) (hs : δ<1/74) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, ∀ χ : K[X]→+ZMod 2, |liouvilleWalshCorrK K n χ|≤C*(qK K:ℝ)^(-δ*n) := by
  let q := (qK K:ℝ)
  have hq : 1<q := by dsimp [q]; exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  have hq0 := zero_lt_one.trans hq
  obtain ⟨N,hN⟩ := eventually_atTop.mp (one_point_walsh (K:=K) hs)
  let C := q^(δ*((N+1:ℕ):ℝ))
  have hC : 1≤C := Real.one_le_rpow hq.le (by positivity)
  have ht : 0<1-q^(2*δ-1) := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith))
  refine ⟨C/(1-q^(2*δ-1)),div_pos (zero_lt_one.trans_le hC) ht,?_⟩
  have H (m : ℕ) (η : K[X]→+ZMod 2) : |singleMuWalshCorrK K m η| ≤ C*q^(-δ*m) := by
    by_cases hbig : N+1 ≤ m
    · have w := hN m (by omega) (fun _ : Fin 1 => (0:K[X]))
        (fun _ _ _ => Subsingleton.elim _ _) (fun _ => by simp; omega) η
      rw [singleMu_eq]
      exact w.trans (le_mul_of_one_le_left (Real.rpow_nonneg hq0.le _) hC)
    · apply (abs_singleMuWalshCorrK_le_one η m).trans
      dsimp only [C]
      rw [←Real.rpow_add hq0]
      have hm : (m:ℝ)≤((N+1:ℕ):ℝ) := by exact_mod_cast (by omega : m≤N+1)
      apply Real.one_le_rpow hq.le
      linarith only [mul_le_mul_of_nonneg_left hm hδ.le]
  exact liouville_from_walsh_profile (by linarith : δ<1/2) (zero_le_one.trans hC) H

end SuperPolyChar2.Part44a
