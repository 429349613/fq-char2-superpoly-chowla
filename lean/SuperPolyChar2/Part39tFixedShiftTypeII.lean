import SuperPolyChar2.Part39sAffinePair
import SuperPolyChar2.Part39sComplexWeights
import SuperPolyChar2.Part39oBilinearTransfer

/-! # Positive linear bandwidth for each fixed nonzero shift and complex weights -/

namespace SuperPolyChar2.Part39t

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2D
open SuperPolyChar2.Part37b SuperPolyChar2.Part39a SuperPolyChar2.Part39d
open SuperPolyChar2.Part32d SuperPolyChar2.Part39o SuperPolyChar2.Part39s
open scoped Classical Topology

/-- An off-diagonal bound for a real kernel suffices for all complex weights. -/
theorem complex_kernel_sq_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (K : X → Y → ℝ) (hK : ∀ x y, |K x y| ≤ 1)
    (bad : Y → Prop) {E : ℝ} (hE : 0 ≤ E)
    (hoff : ∀ i j, i ≠ j → ¬bad i → ¬bad j → |wAvg (fun x => K x i*K x j)| ≤ E)
    (α : X → ℂ) (β : Y → ℂ) (hα : ∀ x, ‖α x‖ ≤ 1) (hβ : ∀ x, ‖β x‖ ≤ 1) :
    ‖(∑ x, ∑ y, α x*β y*(K x y:ℂ))/((Fintype.card X:ℂ)*(Fintype.card Y:ℂ))‖^2 ≤
      16*(E + 1/(Fintype.card Y:ℝ) + 2*((univ.filter bad).card:ℝ)/Fintype.card Y) := by
  let T := E + 1/(Fintype.card Y:ℝ) + 2*((univ.filter bad).card:ℝ)/Fintype.card Y
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hb (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) (g : Y → ℝ) (hg : ∀ y, |g y| ≤ 1) :
      |wAvg (fun x => f x*wAvg (fun y => g y*K x y))| ≤ Real.sqrt T :=
    Real.le_sqrt_of_sq_le (bilinear_sq_le K f g hK hf hg bad hE hoff)
  have h := complex_bilinear_le_four K hb α β hα hβ
  rw [complex_bilinear_eq_sum] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hT]; ring)

private abbrev F := ZMod 2
noncomputable local instance part39tFixedShiftTypeIIInst1 (n : ℕ) : Fintype (MonicDegK F n) := fintypeMonicDegK F n

/-- A kernel on two full monic spaces, excluding large square divisors in the short variable. -/
theorem complex_monic_square_tail_le {A B J : ℕ} (K : MonicDegK F A → MonicDegK F B → ℝ)
    (hK : ∀ x y, |K x y| ≤ 1) {E : ℝ} (hE : 0 ≤ E)
    (hoff : ∀ i j : MonicDegK F B, i ≠ j →
      (¬∃ z : F[X], z.Monic ∧ J ≤ z.natDegree ∧ z^2 ∣ i.1) →
      (¬∃ z : F[X], z.Monic ∧ J ≤ z.natDegree ∧ z^2 ∣ j.1) →
      |wAvg (fun x => K x i*K x j)| ≤ E)
    (α : MonicDegK F A → ℂ) (β : MonicDegK F B → ℂ)
    (hα : ∀ x, ‖α x‖ ≤ 1) (hβ : ∀ x, ‖β x‖ ≤ 1) :
    ‖(∑ x, ∑ y, α x*β y*(K x y:ℂ))/((2:ℂ)^A*(2:ℂ)^B)‖^2 ≤
      16*(E+(1/2:ℝ)^B+4*(1/2:ℝ)^J) := by
  let bad (i : MonicDegK F B) := ∃ z : F[X], z.Monic ∧ J ≤ z.natDegree ∧ z^2 ∣ i.1
  let _ : Nonempty (MonicDegK F A) := ⟨(monicOfDegLT A) 0⟩
  let _ : Nonempty (MonicDegK F B) := ⟨(monicOfDegLT B) 0⟩
  have h := complex_kernel_sq_le K hK bad hE hoff α β hα hβ
  have hd := density_large_square_divisor_le (K:=F) B J
  have hq : qK F = 2 := by decide
  simp only [card_monicDegK,hq,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [hq] at hd
  have hbad : ((univ.filter bad).card:ℝ)/(2:ℝ)^B ≤ 2*(1/2:ℝ)^J := by
    norm_num at hd ⊢
    linarith only [hd]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [show 1/(2:ℝ)^B = (1/2:ℝ)^B by rw [div_pow,one_pow],mul_div_assoc]
  linarith only [hbad]

/-- The normalized Möbius bilinear form with a fixed polynomial shift. -/
noncomputable def complexBilinearMu (h : F[X]) (A B : ℕ) (α β : F[X] → ℂ) : ℂ :=
  (∑ x : MonicDegK F A, ∑ y : MonicDegK F B, α x.1 * β y.1 * (muK (x.1*y.1+h):ℂ))/
    ((2:ℂ)^A*(2:ℂ)^B)

/-- Subtracting the fixed residue degree switches from the ambient long degree
to the quotient degree used by the affine-pair estimate. -/
theorem complexBilinearMu_fixed_bound (h : F[X]) (hh : h ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ A : ℕ in atTop, ∀ B ≤ A/2000,
      ∀ α β : F[X] → ℂ, (∀ x, ‖α x‖ ≤ 1) → (∀ x, ‖β x‖ ≤ 1) →
      let n := A-(h^2).natDegree
      ‖complexBilinearMu h A B α β‖^2 ≤
        16*(Real.exp (-c*Real.sqrt n)+(1/2:ℝ)^B+4*(1/2:ℝ)^(4*witnessRadius 2 n+1)) := by
  obtain ⟨c,hc,hmain⟩ := fixed_shift_retained_pair_F2 h hh
  let D := (h^2).natDegree
  have ht : Tendsto (fun A : ℕ => A-D) atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop (j+D)] with n hn
    omega
  refine ⟨c,hc,?_⟩
  filter_upwards [ht.eventually hmain,eventually_ge_atTop (4000*(h.natDegree+D+1))] with A ha hA
  intro B hB α β hα hβ
  let n := A-D
  have hdeg : n+D=A := by dsimp [n]; omega
  have hband : B+h.natDegree ≤ n/1000 := by dsimp [n]; omega
  let K (x : MonicDegK F A) (y : MonicDegK F B) : ℝ := muK (x.1*y.1+h)
  let J := 4*witnessRadius 2 n+1
  have hpair (i j : MonicDegK F B) (hne : i ≠ j)
      (hi : ¬∃ z : F[X], z.Monic ∧ J ≤ z.natDegree ∧ z^2 ∣ i.1)
      (hj : ¬∃ z : F[X], z.Monic ∧ J ≤ z.natDegree ∧ z^2 ∣ j.1) :
      |wAvg (fun x => K x i*K x j)| ≤ Real.exp (-c*Real.sqrt n) := by
    let b : Fin 2 → F[X] := ![i.1,j.1]
    have hb : ∀ t, (b t).Monic := by intro t; fin_cases t <;> first | exact i.2.1 | exact j.2.1
    have hbd : ∀ t, (b t).natDegree ≤ B := by intro t; fin_cases t <;> first | exact i.2.2.le | exact j.2.2.le
    have hretain : ∀ t, ¬∃ z : F[X], z.Monic ∧ 4*witnessRadius 2 n < z.natDegree ∧ z^2 ∣ b t := by
      intro t; fin_cases t <;> first | exact hi | exact hj
    have h' := ha B hband b hb hbd (fun eq => hne (Subtype.ext eq)) hretain
    change |wAvg (fun x : MonicDegK F (n+D) => ((∏ t, muK (b t*x.1+h):ℤ):ℝ))| ≤ _ at h'
    rw [hdeg] at h'
    simpa [K,b,Fin.prod_univ_two,mul_comm] using h'
  have hk (x : MonicDegK F A) (y : MonicDegK F B) : |K x y| ≤ 1 := by dsimp [K]; exact_mod_cast abs_muK_le_one _
  have hbound := complex_monic_square_tail_le K hk (Real.exp_nonneg _) hpair
    (fun x => α x.1) (fun y => β y.1) (fun x => hα _) (fun y => hβ _)
  simpa only [complexBilinearMu,K,Complex.ofReal_intCast] using hbound

end SuperPolyChar2.Part39t

namespace SuperPolyChar2.Part39t

open Polynomial Filter
open SuperPolyChar2.Part39d
open scoped Topology Classical

/-- Quantitative full-space Type II bound, expressed using the original long
degree and an explicit term for the diagonal in the short variable. -/
theorem complexBilinearMu_fixed_linear_bound (h : (ZMod 2)[X]) (hh : h ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ A : ℕ in atTop, ∀ B ≤ A/2000,
      ∀ α β : (ZMod 2)[X] → ℂ, (∀ x, ‖α x‖ ≤ 1) → (∀ x, ‖β x‖ ≤ 1) →
      ‖complexBilinearMu h A B α β‖^2 ≤ 80*Real.exp (-c*Real.sqrt A)+16*(1/2:ℝ)^B := by
  obtain ⟨c₀,hc₀,hb⟩ := complexBilinearMu_fixed_bound h hh
  let D := (h^2).natDegree
  have ht : Tendsto (fun A : ℕ => A-D) atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop (j+D)] with A hA
    omega
  let c := min (c₀/2) (Real.log 2/12000)
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c,hc,?_⟩
  filter_upwards [hb,ht.eventually (witnessRadius_eventually 2 0),eventually_ge_atTop (2*D)]
    with A hA hr hD B hB α β hα hβ
  let n := A-D
  let r := witnessRadius 2 n
  have hn : A ≤ 2*n := by dsimp [n]; omega
  have hs : Real.sqrt A ≤ 2*Real.sqrt n := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have h' : (A:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hn
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
  have hr' : Real.sqrt n ≤ 6000*r := by have := hr.2.2; norm_num at this; exact this
  have hl1 : c*Real.sqrt A ≤ c₀*Real.sqrt n := by
    have t := mul_le_mul (show c ≤ c₀/2 from min_le_left ..) hs (Real.sqrt_nonneg _) (by positivity)
    linarith
  have hl2 : c*Real.sqrt A ≤ ((4*r+1:ℕ):ℝ)*Real.log 2 := by
    have t := mul_le_mul (show c ≤ Real.log 2/12000 from min_le_right ..)
      (show Real.sqrt A ≤ 12000*r by linarith) (Real.sqrt_nonneg _) (by positivity)
    push_cast
    nlinarith only [t,hpos,mul_nonneg (Nat.cast_nonneg r) hpos.le]
  have hexp : Real.exp (-c₀*Real.sqrt n) ≤ Real.exp (-c*Real.sqrt A) :=
    Real.exp_le_exp.mpr (by linarith)
  have htail : (1/2:ℝ)^(4*r+1) ≤ Real.exp (-c*Real.sqrt A) := by
    calc _ = Real.exp (((4*r+1:ℕ):ℝ)*(-Real.log 2)) := by
           rw [Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2),one_div]
         _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hmain := hA B hB α β hα hβ
  change ‖complexBilinearMu h A B α β‖^2 ≤
    16*(Real.exp (-c₀*Real.sqrt n)+(1/2:ℝ)^B+4*(1/2:ℝ)^(4*r+1)) at hmain
  linarith only [hexp,htail,hmain]

/-- Uniform cancellation for every growing short degree in the fixed linear band.
The complex coefficients may vary with both degrees. -/
theorem complexBilinearMu_fixed_linear_F2 (h : (ZMod 2)[X]) (hh : h ≠ 0)
    (B : ℕ → ℕ) (hg : Tendsto B atTop atTop) (hband : ∀ᶠ A : ℕ in atTop, B A ≤ A/2000)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, ∀ α β : (ZMod 2)[X] → ℂ,
      (∀ x, ‖α x‖ ≤ 1) → (∀ x, ‖β x‖ ≤ 1) → ‖complexBilinearMu h A (B A) α β‖ < ε := by
  obtain ⟨c,hc,hmain⟩ := complexBilinearMu_fixed_linear_bound h hh
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ)<1)
  have he : Tendsto (fun A : ℕ => Real.exp (-c*Real.sqrt A)) atTop (𝓝 0) := by
    have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hs.const_mul_atTop hc)
  have htot := (he.const_mul 80).add ((hp.comp hg).const_mul 16)
  simp only [mul_zero,add_zero] at htot
  filter_upwards [hmain,hband,htot.eventually_lt_const (sq_pos_of_pos hε)] with A ha hba heps α β hα hβ
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((ha (B A) hba α β hα hβ).trans_lt heps)

end SuperPolyChar2.Part39t
