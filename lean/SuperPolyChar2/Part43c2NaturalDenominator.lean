import SuperPolyChar2.Part43cNaturalAlmostPrimes

/-! # Lower bound for a natural layer and upper bound for restricted completions -/

namespace SuperPolyChar2.Part43c

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A SuperPolyChar2.Part32c
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]

noncomputable def primeMass (S : Finset K[X]) : ℝ :=
  ∑ P ∈ S, (1:ℝ)/(qK K:ℝ)^P.natDegree

theorem primeMass_range (D : Finset ℕ) :
    primeMass (primeRange K D) = ∑ d ∈ D, (Iq K d:ℝ)/(qK K:ℝ)^d := by
  classical
  unfold primeMass primeRange
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro d _
    calc _ = ∑ _P ∈ monicIrredFinsetK K d, (1:ℝ)/(qK K:ℝ)^d := by
            apply sum_congr rfl
            intro P hP
            rw [(mem_monicIrredFinsetK_iff.mp hP).2.2]
      _ = _ := by simp [Iq,nsmul_eq_mul,div_eq_mul_inv]
  · intro a _ b _ hab
    apply disjoint_left.mpr
    intro P hPa hPb
    exact hab ((mem_monicIrredFinsetK_iff.mp hPa).2.2.symm.trans (mem_monicIrredFinsetK_iff.mp hPb).2.2)

theorem prefix_mass (s : ℕ) (S : Finset K[X]) :
    ∑ p ∈ prefixes s S, (1:ℝ)/(qK K:ℝ)^(prefixDegree p) = (primeMass S)^s := by
  classical
  calc _ = ∑ p ∈ prefixes s S, ∏ i, (1:ℝ)/(qK K:ℝ)^(p i).natDegree := by
          apply sum_congr rfl
          intro p _
          simp only [one_div,prod_inv_distrib,prod_pow_eq_pow_sum,prefixDegree]
    _ = ∏ _i : Fin s, primeMass S := (Finset.prod_univ_sum (fun _ : Fin s => S)
        (fun _ (P : K[X]) => (1:ℝ)/(qK K:ℝ)^P.natDegree)).symm
    _ = _ := by simp

/-- Fill a prefix of monic primes with a final prime of the complementary degree.
The factorial permits repeated primes and forgets their order. -/
theorem layer_lower_finite [CharP K 2] {s n M : ℕ} (hfit : s*M<n) :
    (qK K:ℝ)^n * (primeMass (primeRange K (Icc 1 M)))^s ≤
      (2*(n:ℝ))*((layer K n (s+1)).card:ℝ)*((s+1).factorial:ℝ) := by
  classical
  let S := primeRange K (Icc 1 M)
  let P := prefixes s S
  have hq : 0 < (qK K:ℝ) := qK_cast_pos (K:=K)
  have hbound (p : Fin s → K[X]) (hp : p ∈ P) : prefixDegree p < n := by
    have hpi := Fintype.mem_piFinset.mp hp
    have hz : prefixDegree p ≤ ∑ _i : Fin s, M := Finset.sum_le_sum
      (fun i _ => (mem_Icc.mp (mem_primeRange.mp (hpi i)).2.2).2)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hz.trans_lt (by simpa using hfit)
  have hlast (p : Fin s → K[X]) (hp : p ∈ P) : n-prefixDegree p ∈ Icc 1 n := by
    have := hbound p hp
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hcount : (completions s n S (Icc 1 n)).card = ∑ p ∈ P, Iq K (n-prefixDegree p) := by
    rw [completions,card_sigma]
    apply sum_congr rfl
    intro p hp
    simp [hlast p hp,Iq]
  have below := completions_le_layer (last:=Icc 1 n) (s:=s)
    (fun _ hz => ⟨(mem_primeRange.mp hz).1,(mem_primeRange.mp hz).2.1⟩)
    (fun p hp => (hbound p hp).le)
  rw [hcount] at below
  have hbelow : ∑ p ∈ P, (Iq K (n-prefixDegree p):ℝ) ≤
      ((layer K n (s+1)).card:ℝ)*((s+1).factorial:ℝ) := by exact_mod_cast below
  calc _ = ∑ p ∈ P, (qK K:ℝ)^n * (1/(qK K:ℝ)^(prefixDegree p)) := by
            rw [← Finset.mul_sum,prefix_mass]
    _ ≤ ∑ p ∈ P, (2*(n:ℝ))*(Iq K (n-prefixDegree p):ℝ) := by
        apply sum_le_sum
        intro p hp
        have hx := hbound p hp
        let d := n-prefixDegree p
        have hd : 1 ≤ d := by dsimp [d]; omega
        have he : d+prefixDegree p=n := by dsimp [d]; omega
        have hI : (qK K:ℝ)^d ≤ 2*((d:ℝ)*(Iq K d:ℝ)) := by exact_mod_cast Iq_lower_bound (K:=K) hd
        have hdn : (d:ℝ) ≤ n := by exact_mod_cast (Nat.sub_le n (prefixDegree p))
        calc (qK K:ℝ)^n * (1/(qK K:ℝ)^(prefixDegree p)) = (qK K:ℝ)^d := by
               conv_lhs => rw [← he,pow_add]
               field_simp
          _ ≤ _ := hI.trans (by nlinarith only [mul_le_mul_of_nonneg_right hdn (Nat.cast_nonneg (α:=ℝ) (Iq K d))])
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        linarith only [mul_le_mul_of_nonneg_left hbelow (show (0:ℝ)≤2*n by positivity)]

open Filter

/-- Uniform lower estimate for the natural denominator, with an explicit
constant depending only on the number of factors. -/
theorem layer_lower_eventually [CharP K 2] (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, (qK K:ℝ)^n*(Real.log n)^s ≤
      (2*(s+1).factorial:ℝ)*2^s*(n:ℝ)*((layer K n (s+1)).card:ℝ) := by
  let T := 2*(s+1)
  have hT : 0<T := by dsimp [T]; omega
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    (2*(Real.log T+4))
  filter_upwards [hlog,eventually_ge_atTop T] with n hnlog hn
  let M := n/T
  have hM : 1≤M := (Nat.le_div_iff_mul_le hT).mpr (by simpa only [one_mul] using hn)
  have hfit : s*M<n := by
    have hmul : s*M<T*M := Nat.mul_lt_mul_of_pos_right (by dsimp [T]; omega) hM
    exact hmul.trans_le (by simpa only [Nat.mul_comm] using Nat.div_mul_le_self n T)
  have hln : Real.log (n:ℝ) ≤ Real.log (M+1:ℝ)+Real.log T := by
    have hnat : n ≤ (M+1)*T := by
      have hmod := Nat.mod_lt n hT
      have hdiv := Nat.mod_add_div n T
      dsimp only [M]
      rw [Nat.add_mul,one_mul,Nat.mul_comm (n/T) T]
      omega
    have hnpos : 0<(n:ℝ) := by exact_mod_cast (hT.trans_le hn)
    have hTr : 0<(T:ℝ) := by exact_mod_cast hT
    rw [← Real.log_mul (by positivity) hTr.ne']
    apply Real.log_le_log hnpos
    exact_mod_cast hnat
  have hmass := sum_Iq_div_qpow_ge (K:=K) (jMin:=1) (z:=M) (by decide) hM
  simp only [Nat.cast_one,div_one,Nat.cast_add] at hmass
  rw [← primeMass_range] at hmass
  change 2*(Real.log T+4) ≤ Real.log (n:ℝ) at hnlog
  have hlog2 : Real.log (n:ℝ) ≤ 2*primeMass (primeRange K (Icc 1 M)) := by
    linarith only [hmass,hln,hnlog]
  have hl0 := Real.log_nonneg (by exact_mod_cast hT.trans_le hn : 1≤(n:ℝ))
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hlog2 s)
    (show (0:ℝ)≤(qK K:ℝ)^n by positivity)
  rw [mul_pow] at hp
  have hfin := mul_le_mul_of_nonneg_left (layer_lower_finite (K:=K) hfit)
    (show (0:ℝ)≤2^s by positivity)
  linarith only [hp,hfin]

end SuperPolyChar2.Part43c
