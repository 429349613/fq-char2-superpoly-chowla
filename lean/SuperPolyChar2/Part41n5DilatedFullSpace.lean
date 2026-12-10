import SuperPolyChar2.Part41n4DilatedAxisErrors

/-! # Full-space cancellation with unequal small polynomial square slopes -/

namespace SuperPolyChar2.Part41n

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2D
open SuperPolyChar2.Part32a SuperPolyChar2.Part32c SuperPolyChar2.Part32d SuperPolyChar2.Part34
open SuperPolyChar2.Part37f SuperPolyChar2.Part39a SuperPolyChar2.Part39b SuperPolyChar2.Part39f
open SuperPolyChar2.Part39j SuperPolyChar2.Part39m
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

/-- No local estimate or exceptional density remains as an input. Only degree
budgets and the distinctness of the rational intercepts are required. -/
theorem dilated_full_finite_walsh {k n r d m B H J : ℕ} {i₀ : Fin k} {t : Fin k → ℕ}
    (b : DilatedSchedule k n r d m B H J i₀ t) (c z : Fin k → K[X]) (γ : K[X] →+ ZMod 2)
    (hc : ∀ i, (c i).Monic) (hB : ∀ i, (c i).natDegree ≤ B)
    (hz : ∀ i, (z i).natDegree < n+2*(c i).natDegree)
    (hcore : ∀ i j, i≠j → rowCore c z i j≠0) (haxes : 1<Iq K r-k.choose 2) :
    |wAvg (dilWalsh c z n γ)| ≤ ((d+B:ℕ):ℝ)^k*(2*(n:ℝ))^k *
      (dilatedRate K k (t i₀) J +
       (k:ℝ)*(12*(qK K:ℝ)^(-(H:ℝ)/2)+12*(B:ℝ)*(qK K:ℝ)^(-((d-B:ℕ):ℝ)/2)+((qK K:ℝ)^J)⁻¹) +
       (k:ℝ)^2*((r+n+4*B:ℕ):ℝ)*((qK K:ℝ)^J)⁻¹ + 1/Real.sqrt ((Iq K r-k.choose 2:ℕ):ℝ)) := by
  classical
  let Ax := ↥(coreAxes r (rowCore c z))
  have hcard : Iq K r-k.choose 2 ≤ Fintype.card Ax := by
    rw [Fintype.card_coe]
    exact card_coreAxes_ge _ (fun i j => add_comm ..) hcore
  let _ : Nontrivial Ax := Fintype.one_lt_card_iff_nontrivial.mp (haxes.trans_le hcard)
  let u := ((primeTuples K t).card : ℝ)/(qK K:ℝ)^(∑ i,t i)
  let M := ((d+B:ℕ):ℝ)^k
  have hM : 0≤M := by dsimp [M]; positivity
  let E := dilatedRate K k (t i₀) J + (k:ℝ)*(12*(qK K:ℝ)^(-(H:ℝ)/2)+
      12*(B:ℝ)*(qK K:ℝ)^(-((d-B:ℕ):ℝ)/2)+((qK K:ℝ)^J)⁻¹) +
      (k:ℝ)^2*((r+n+4*B:ℕ):ℝ)*((qK K:ℝ)^J)⁻¹
  let Y (j : Ax) (x : degreeLT K n) := conductorWeight t (rows j.1 c z (monicOfDegLT n x).1)
  have hm (j : Ax) := mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp j.2).1
  have hdeg (j : Ax) : j.1.natDegree+2*m ≤ n+1 := by
    rw [(hm j).2.2];have := b.odd; have := b.split;omega
  have hu (p) (hp : p∈primeTuples K t) (i) : IsCoprime (p i) (c i) := by
    obtain ⟨_,hi,hd⟩ := primeTuple_spec hp i
    apply hi.coprime_iff_not_dvd.mpr
    intro he
    have := Polynomial.natDegree_le_of_dvd he (hc i).ne_zero
    have := b.separate i;have := b.B_le;have := b.J_lt;have := hB i;omega
  have hr (j : Ax) : j.1∈monicIrredFinsetK K r := (Finset.mem_filter.mp j.2).1
  have hdet (j l : Ax) (hne : j≠l) (P) (hP : P∈primeTuples K t) :=
    primeTuple_axis_unit b.separate hP (hr j) (hr l) (fun he => hne (Subtype.ext he))
  have hmean (j : Ax) : wAvg (Y j)=u := by
    obtain ⟨l,hl⟩ := exists_ne j
    exact dilated_weight_mean t j.1 l.1 c z b.distinct hu (hdet j l hl.symm) b.capacity (hdeg l)
  have hmix (j l : Ax) (hn : j≠l) : wAvg (fun x => Y j x*Y l x)=u^2 :=
    dilated_weight_mixed_mean t j.1 l.1 c z b.distinct hu (hdet l j hn.symm) b.capacity (hdeg j) (hdeg l)
  have hdiag (j : Ax) : wAvg (fun x => Y j x^2) ≤ M^2 := by
    have hw (x : degreeLT K n) : |Y j x| ≤ M := by
      have hd (i) := Part39x.odd_leading_shape (hm j).1 (hm j).2.2 b.odd (hc i) (hz i) (monicOfDegLT n x)
      exact abs_conductorWeight_le (d:=d+B) (fun i => (hd i).1)
        (fun i => (hd i).2.1.le.trans (Nat.add_le_add_left (hB i) d))
    have hN : (0:ℝ)<Fintype.card (degreeLT K n) := by exact_mod_cast Fintype.card_pos
    rw [wAvg,div_le_iff₀ hN]
    calc _ ≤ ∑ _x : degreeLT K n, M^2 := Finset.sum_le_sum fun x _ => by
           simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (Y j x)) (hw x) 2
         _ = _ := by simp [nsmul_eq_mul,mul_comm]
  have hlow := primeTuple_density_lb (K:=K) (t:=t) (n:=n) (fun i => (b.mark_pos i).le) b.mark_le
  have hp : 0<(primeTuples K t).card := by
    by_contra! he
    rw [Nat.le_zero.mp he,Nat.mul_zero] at hlow
    exact (Nat.not_le_of_gt (Nat.pow_pos qK_pos)) hlow
  have hpr : 0<((primeTuples K t).card:ℝ) := by exact_mod_cast hp
  have hupos : 0<u := div_pos hpr (pow_pos (qK_cast_pos (K:=K)) _)
  have hx := abs_mean_le_of_witness_moments Y (dilWalsh c z n γ) hupos hmean hmix hdiag
    (abs_dilWalsh c z n γ) (B:=M*E)
    (fun j => weighted_dilated_exponential_walsh b c z γ hc hB hz j.1 j.2)
  rw [Real.sqrt_div (sq_nonneg M),Real.sqrt_sq hM,Real.sqrt_mul (by positivity),Real.sqrt_sq hupos.le] at hx
  have hinv : M/u ≤ M*(2*(n:ℝ))^k := by
    dsimp only [u]
    rw [div_div_eq_mul_div,div_le_iff₀ hpr,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlow) hM
  have hax : 1/Real.sqrt (Fintype.card Ax:ℝ) ≤ 1/Real.sqrt ((Iq K r-k.choose 2:ℕ):ℝ) := by
    apply one_div_le_one_div_of_le
    · apply Real.sqrt_pos.mpr;exact_mod_cast (by omega : 0<Iq K r-k.choose 2)
    · apply Real.sqrt_le_sqrt;exact_mod_cast hcard
  have hE : 0 ≤ E := by
    dsimp only [E,dilatedRate]
    have : 0 ≤ (2:ℝ)^(3*(k+1))-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    positivity
  apply hx.trans
  calc M*E/u+M/(Real.sqrt (Fintype.card Ax:ℝ)*u) = M/u*(E+1/Real.sqrt (Fintype.card Ax:ℝ)) := by ring
       _ ≤ _ := mul_le_mul hinv (by linarith only [hax]) (by positivity) (by positivity)


theorem dilated_full_finite {k n r d m B H J : ℕ} {i₀ : Fin k} {t : Fin k → ℕ}
    (b : DilatedSchedule k n r d m B H J i₀ t) (c z : Fin k → K[X])
    (hc : ∀ i, (c i).Monic) (hB : ∀ i, (c i).natDegree ≤ B)
    (hz : ∀ i, (z i).natDegree < n+2*(c i).natDegree)
    (hcore : ∀ i j, i≠j → rowCore c z i j≠0) (haxes : 1<Iq K r-k.choose 2) :
    |wAvg (dilCorrIntegrandK c z n)| ≤ ((d+B:ℕ):ℝ)^k*(2*(n:ℝ))^k *
      (dilatedRate K k (t i₀) J +
       (k:ℝ)*(12*(qK K:ℝ)^(-(H:ℝ)/2)+12*(B:ℝ)*(qK K:ℝ)^(-((d-B:ℕ):ℝ)/2)+((qK K:ℝ)^J)⁻¹) +
       (k:ℝ)^2*((r+n+4*B:ℕ):ℝ)*((qK K:ℝ)^J)⁻¹ + 1/Real.sqrt ((Iq K r-k.choose 2:ℕ):ℝ)) := by
  simpa only [dilWalsh_zero] using dilated_full_finite_walsh b c z 0 hc hB hz hcore haxes

end SuperPolyChar2.Part41n
