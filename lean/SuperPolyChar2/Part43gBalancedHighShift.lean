import SuperPolyChar2.Part43gHighShiftPrime
import SuperPolyChar2.Part34a1SquareDivisorReduction
import SuperPolyChar2.Part35cGowersSarnakGvNBdhSuperPoly

/-! # A uniform lower bound on the high-shift bilinear test -/

namespace SuperPolyChar2.Part43g

open Polynomial Finset Char2Chowla.Part27a1
open SuperPolyChar2.Part32c SuperPolyChar2.Part34 SuperPolyChar2.Part35
open scoped Classical

local notation "𝔽" => ZMod 2
local notation "A" => Polynomial 𝔽
local notation "M" => MonicDegK 𝔽
attribute [local instance] fintypeMonicDegK

noncomputable def monicMean (n : ℕ) (f : A → ℝ) : ℝ :=
  (∑ x : M n, f x.1)/(2:ℝ)^n

private theorem mean_add (n : ℕ) (f g : A → ℝ) :
    monicMean n (fun x => f x + g x) = monicMean n f + monicMean n g := by
  simp [monicMean, Finset.sum_add_distrib, add_div]

private theorem mean_sub (n : ℕ) (f g : A → ℝ) :
    monicMean n (fun x => f x - g x) = monicMean n f - monicMean n g := by
  simp [monicMean, Finset.sum_sub_distrib, sub_div]

private theorem mean_lmul (n : ℕ) (c : ℝ) (f : A → ℝ) :
    monicMean n (fun x => c * f x) = c * monicMean n f := by
  rw [monicMean,← Finset.mul_sum,monicMean,mul_div_assoc]

private theorem mean_rmul (n : ℕ) (f : A → ℝ) (c : ℝ) :
    monicMean n (fun x => f x * c) = monicMean n f * c := by
  simp only [mul_comm _ c,mean_lmul]

private theorem mean_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → A → ℝ) :
    monicMean n (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, monicMean n (f i) := by
  simp only [monicMean]
  rw [Finset.sum_comm,Finset.sum_div]

private theorem mean_mono (n : ℕ) {f g : A → ℝ} (h : ∀ a : M n, f a.1 ≤ g a.1) :
    monicMean n f ≤ monicMean n g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (by positivity)

private noncomputable def indicator (p : Prop) : ℝ := if p then 1 else 0
private noncomputable def sf (a : A) : ℝ := indicator (Squarefree a)
private noncomputable def divides (P a : A) : ℝ := indicator (P ∣ a)
private noncomputable def mark (j : ℕ) (P a : A) : ℝ :=
  indicator (P ∣ a ∧ (2 < j ∨ ¬P^2 ∣ a))

private theorem mean_dvd {n : ℕ} {P : A} (hm : P.Monic) (hd : P.natDegree ≤ n) :
    monicMean n (divides P) = 1/(2:ℝ)^P.natDegree := by
  have hc := card_monicDegK_dvd_add hm hd 0
  simp only [add_zero, qK, ZMod.card] at hc
  have hsum : (∑ a : M n, divides P a.1) = (2:ℝ)^(n-P.natDegree) := by
    simp only [divides,indicator,Finset.sum_boole]
    have heq : ((univ : Finset (M n)).filter (fun a => P ∣ a.1)).card = 2^(n-P.natDegree) := by
      convert! hc using 1
      congr 1
      ext x
      simp
    exact_mod_cast heq
  rw [monicMean,hsum]
  have h := pow_add (2:ℝ) (n-P.natDegree) P.natDegree
  rw [Nat.sub_add_cancel hd] at h
  rw [h]
  field_simp

private theorem mean_sqfree {n : ℕ} (hn : 2 ≤ n) : monicMean n sf = 1/2 := by
  have hc := card_squarefree_monicDegK (K := 𝔽) hn
  simp only [qK,ZMod.card] at hc
  have he : 2^n = 2^(n-1)*2 := by rw [←pow_succ]; congr 1; omega
  have he' : (2:ℝ)^n = 2^(n-1)*2 := by rw [←pow_succ]; congr 1; omega
  rw [he] at hc
  have hq : sqfCountK 𝔽 n = 2^(n-1) := by omega
  have hs : (∑ a : M n, sf a.1) = (2:ℝ)^(n-1) := by
    simp only [sf,indicator,Finset.sum_boole]
    unfold sqfCountK at hq
    have heq : ((univ : Finset (M n)).filter (fun a => Squarefree a.1)).card = 2^(n-1) := by
      convert! hq using 1
      congr 1
      ext x
      simp
    exact_mod_cast heq
  rw [monicMean,hs,he']
  field_simp

private theorem mean_mark {n j : ℕ} {P : A} (hm : P.Monic) (hd : P.natDegree = j)
    (hn : 4 ≤ n) (hj : j ≤ n) :
    monicMean n (mark j P) = if j ≤ 2 then 1/(2:ℝ)^j - 1/2^(2*j) else 1/2^j := by
  by_cases h : j ≤ 2
  · rw [ite_eq_left h]
    have he : mark j P = fun a => divides P a - divides (P^2) a := by
      funext a
      by_cases hs : P^2 ∣ a
      · have hp := (dvd_pow_self P (by decide : 2 ≠ 0)).trans hs
        simp [mark,divides,indicator,h,hs,hp]
      · simp [mark,divides,indicator,hs]
    rw [he,mean_sub,mean_dvd hm (by omega),mean_dvd (hm.pow 2) (by rw [hm.natDegree_pow];omega),
      hm.natDegree_pow,hd]
  · rw [ite_eq_right h]
    have he : mark j P = divides P := by ext a; simp [mark,divides,lt_of_not_ge h]
    rw [he,mean_dvd hm (by omega),hd]

private theorem entry_bound {a b : A} (ha : a.Monic) (hb : b.Monic) :
    sf a * sf b ≤ sf (a*b) +
      ∑ j ∈ Icc 1 (min a.natDegree b.natDegree),
        ∑ P ∈ monicIrredFinsetK 𝔽 j, mark j P a * mark j P b := by
  have hpos (j : ℕ) (P c : A) : 0 ≤ mark j P c := by
    unfold mark indicator; split_ifs <;> norm_num
  have hsum := Finset.sum_nonneg (s := Icc 1 (min a.natDegree b.natDegree)) (fun j _ =>
    Finset.sum_nonneg (s := monicIrredFinsetK 𝔽 j) (fun P _ => mul_nonneg (hpos j P a) (hpos j P b)))
  have hp : 0 ≤ sf (a*b) := by unfold sf indicator; split_ifs <;> norm_num
  by_cases h1 : Squarefree a <;> by_cases h2 : Squarefree b
  all_goals try
    simpa [sf, indicator,h1,h2] using (add_nonneg hp hsum)
  by_cases h3 : Squarefree (a*b)
  · simpa [sf,indicator,h1,h2,h3] using hsum
  have hn : ¬IsRelPrime a b := fun h => h3 (squarefree_mul_iff.mpr ⟨h,h1,h2⟩)
  rw [UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors ha.ne_zero] at hn
  push Not at hn
  obtain ⟨P,hpa,hpb,hP⟩ := hn
  have hPm : P.Monic := by
    have h := leadingCoeff_ne_zero.mpr hP.ne_zero
    change P.leadingCoeff = 1
    generalize he : P.leadingCoeff = v at *
    fin_cases v
    · exact (h rfl).elim
    · rfl
  have hdeg := Irreducible.natDegree_pos hP.irreducible
  have hda := natDegree_le_of_dvd hpa ha.ne_zero
  have hdb := natDegree_le_of_dvd hpb hb.ne_zero
  have hsf1 : ¬P^2 ∣ a := fun h => hP.not_isUnit (h1 P (by simpa [sq] using h))
  have hsf2 : ¬P^2 ∣ b := fun h => hP.not_isUnit (h2 P (by simpa [sq] using h))
  have hpI := mem_monicIrredFinsetK.mpr ⟨hPm,rfl,hP.irreducible⟩
  have hA := Finset.single_le_sum (fun Q (_ : Q ∈ monicIrredFinsetK 𝔽 P.natDegree) =>
    mul_nonneg (hpos P.natDegree Q a) (hpos P.natDegree Q b)) hpI
  have hB := Finset.single_le_sum (fun j (_ : j ∈ Icc 1 (min a.natDegree b.natDegree)) =>
    Finset.sum_nonneg (s := monicIrredFinsetK 𝔽 j) (fun Q _ => mul_nonneg (hpos j Q a) (hpos j Q b)))
    (Finset.mem_Icc.mpr ⟨hdeg,le_min hda hdb⟩)
  simpa [sf, indicator,h1,h2,h3,mark,hpa,hpb,hsf1,hsf2] using hA.trans hB

private theorem mean_entry_bound (u v : ℕ) :
    monicMean u sf * monicMean v sf ≤ monicMean u (fun a => monicMean v (fun b => sf (a*b))) +
      ∑ j ∈ Icc 1 (min u v), ∑ P ∈ monicIrredFinsetK 𝔽 j,
        monicMean u (mark j P) * monicMean v (mark j P) := by
  have h : monicMean u (fun a => monicMean v (fun b => sf a * sf b)) ≤
      monicMean u (fun a => monicMean v (fun b => sf (a*b) +
        ∑ j ∈ Icc 1 (min u v), ∑ P ∈ monicIrredFinsetK 𝔽 j, mark j P a * mark j P b)) := by
    apply mean_mono
    intro a
    apply mean_mono
    intro b
    simpa only [a.2.2,b.2.2] using entry_bound a.2.1 b.2.1
  simpa only [mean_add,mean_sum,mean_lmul,mean_rmul] using h

private noncomputable def primeRate (j : ℕ) : ℝ :=
  if j ≤ 2 then 1/(2:ℝ)^j - 1/2^(2*j) else 1/2^j

private theorem prime_union_bound {u v : ℕ} (hu : 4 ≤ u) (hv : 4 ≤ v) :
    (∑ j ∈ Icc 1 (min u v), ∑ P ∈ monicIrredFinsetK 𝔽 j,
       monicMean u (mark j P)*monicMean v (mark j P)) ≤ 1/8+9/256+1/12 := by
  have he : (∑ j ∈ Icc 1 (min u v), ∑ P ∈ monicIrredFinsetK 𝔽 j,
      monicMean u (mark j P)*monicMean v (mark j P)) =
      ∑ j ∈ Icc 1 (min u v), Iq 𝔽 j * (primeRate j)^2 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := (mem_Icc.mp hj).2
    calc
      _ = ∑ _P ∈ monicIrredFinsetK 𝔽 j, (primeRate j)^2 := by
        apply Finset.sum_congr rfl
        intro P hp
        obtain ⟨hm,hd,_⟩ := mem_monicIrredFinsetK.mp hp
        rw [mean_mark hm hd hu (hj'.trans (min_le_left ..)),
          mean_mark hm hd hv (hj'.trans (min_le_right ..)),sq,primeRate]
      _ = _ := by simp [Iq]
  have hsplit : Icc 1 (min u v) = insert 1 (insert 2 (Icc 3 (min u v))) := by
    ext j
    simp only [mem_Icc,mem_insert]
    omega
  have hI : Iq 𝔽 1 = 2 := by
    have h := sum_divisors_mul_Iq_eq_pow (K := 𝔽) 1 (by decide)
    simpa [qK] using h
  have hII : Iq 𝔽 2 = 1 := by
    have h := sum_divisors_mul_Iq_eq_pow (K := 𝔽) 2 (by decide)
    rw [Nat.Prime.divisors (by decide : Nat.Prime 2)] at h
    norm_num [hI,qK] at h
    omega
  rw [he,hsplit,Finset.sum_insert (by simp),Finset.sum_insert (by simp)]
  have htail : (∑ j ∈ Icc 3 (min u v), Iq 𝔽 j * (primeRate j)^2) ≤ 1/12 := by
    calc
      _ = ∑ j ∈ Icc 3 (min u v), (Iq 𝔽 j:ℝ) / ((2:ℝ)^j)^2 := by
        apply Finset.sum_congr rfl
        intro j hj
        have hh := (mem_Icc.mp hj).1
        simp [primeRate,show ¬j≤2 by omega,div_eq_mul_inv]
      _ ≤ _ := by
        have h := sum_Iq_div_qpow_sq_le (K := 𝔽) (z := min u v) (jMin := 3) (by decide)
        norm_num [qK] at h ⊢
        exact h
  rw [hI,hII]
  norm_num [primeRate] at *
  linarith

/-- In all rectangles with both degrees at least four, the product is squarefree with
probability at least 5/768. -/
theorem squarefree_product_density_lower {u v : ℕ} (hu : 4 ≤ u) (hv : 4 ≤ v) :
    5/768 ≤ monicMean u (fun a => monicMean v (fun b => if Squarefree (a*b) then 1 else 0)) := by
  have h := mean_entry_bound u v
  rw [mean_sqfree (by omega : 2≤u), mean_sqfree (by omega : 2≤v)] at h
  have ht := prime_union_bound hu hv
  change 5/768 ≤ monicMean u (fun a => monicMean v (fun b => sf (a*b)))
  linarith

private theorem mean_congr (n : ℕ) {f g : A → ℝ} (h : ∀ a : M n, f a.1 = g a.1) :
    monicMean n f = monicMean n g := by
  unfold monicMean
  rw [Finset.sum_congr rfl (fun a _ => h a)]

/-- The explicit high shift has a nonvanishing real bilinear correlation on every
odd-degree rectangle with both sides at least four. -/
theorem high_shift_bilinear_lower {u v d : ℕ} (hu : 4 ≤ u) (hv : 4 ≤ v)
    (hn : u+v = 2*d+1) :
    5/768 ≤ |monicMean u (fun a => monicMean v (fun b =>
      (muK a : ℝ) * muK b * muK (a*b+layerLCM d^8)))| := by
  have hd : 1 ≤ d := by omega
  have he : monicMean u (fun a => monicMean v (fun b =>
      (muK a : ℝ) * muK b * muK (a*b+layerLCM d^8))) =
      oddLayerSign (2*d+1) * monicMean u (fun a => monicMean v (fun b => sf (a*b))) := by
    calc
      _ = monicMean u (fun a => monicMean v (fun b =>
        (oddLayerSign (2*d+1):ℝ) * sf (a*b))) := by
        apply mean_congr
        intro a
        apply mean_congr
        intro b
        have h := eighth_power_bilinear_entry hd a.2.1 b.2.1 (by rw [a.2.2,b.2.2,hn])
        by_cases hs : Squarefree (a.1*b.1) <;> simp [sf,indicator,hs] at h ⊢ <;> exact_mod_cast h
      _ = _ := by simp only [mean_lmul]
  have hs : |(oddLayerSign (2*d+1):ℝ)| = 1 := by
    unfold oddLayerSign
    split_ifs <;> norm_num
  rw [he, abs_mul, hs,one_mul]
  exact (squarefree_product_density_lower hu hv).trans (le_abs_self _)

end SuperPolyChar2.Part43g
