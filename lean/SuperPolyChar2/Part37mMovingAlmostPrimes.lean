import SuperPolyChar2.Part37lAlmostPrimeExceptions
import SuperPolyChar2.Part39wMovingLiouvilleClasses
import SuperPolyChar2.Part40aAffineLiouvilleKernel
import SuperPolyChar2.Part40bMovingCompositeMu
import SuperPolyChar2.Part39yStratumAffineKernel

/-! # Almost-prime transfer with uniform moving-shift tails -/

namespace SuperPolyChar2.Part37m

open Polynomial Filter Finset
open Char2Chowla.Part27a1 Char2Chowla.Part29b
open SuperPolyChar2.Part37h SuperPolyChar2.Part37j SuperPolyChar2.Part37l
open SuperPolyChar2.Part39d SuperPolyChar2.Part39f SuperPolyChar2.Part39w
open scoped Classical

attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {s : ℕ}

omit [Field K] [CharP K 2] in
private theorem cut_dominates_fourth_root :
    ∀ᶠ A : ℕ in atTop, A.sqrt.sqrt ≤ classCut K A / 2 := by
  let C : ℕ := 4000*(effectiveRows K 2+1)
  have hc : 0 < C := by dsimp [C]; positivity
  filter_upwards [cut_bounds (K := K),eventually_ge_atTop (((2*C)^2)^2)] with A H hA
  have hT : 2*C ≤ A.sqrt.sqrt := Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr hA)
  have hi : (A.sqrt:ℝ) ≤ Real.sqrt A :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.sqrt_le' A)
  have hs : ((A.sqrt.sqrt:ℕ):ℝ)^2 ≤ Real.sqrt A :=
    (show ((A.sqrt.sqrt:ℕ):ℝ)^2 ≤ (A.sqrt:ℝ) by exact_mod_cast Nat.sqrt_le' A.sqrt).trans hi
  have hprod : C*(2*A.sqrt.sqrt) ≤ C*classCut K A := by
    have hcR : (C:ℝ) = 4000*((effectiveRows K 2:ℝ)+1) := by dsimp [C]; push_cast; ring
    have hT' : 2*(C:ℝ) ≤ A.sqrt.sqrt := by exact_mod_cast hT
    have hg : (C:ℝ)*(2*(A.sqrt.sqrt:ℝ)) ≤ (C:ℝ)*(classCut K A:ℝ) := calc
      _ ≤ (A.sqrt.sqrt:ℝ)^2 := by nlinarith only [mul_le_mul_of_nonneg_right hT' (Nat.cast_nonneg A.sqrt.sqrt)]
      _ ≤ Real.sqrt A := hs
      _ ≤ _ := by rw [hcR]; exact H.2.1
    exact_mod_cast hg
  have := Nat.le_of_mul_le_mul_left hprod hc
  omega

/-- Exponential tail in the long degree for slopes with large gcd against the
shift or a large square divisor. The cutoff and constants are field dependent. -/
theorem moving_slope_tail :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ A : ℕ in atTop, ∀ B ≤ A, ∀ N : K[X], N≠0 →
      N.natDegree ≤ 2*A+2 →
      (((univ : Finset (MonicDegK K B)).filter (fun b =>
        classCut K A/2 < (monicGcdK b.1 N).natDegree ∨
          ∃ z : K[X], z.Monic ∧ classCut K A/2 < z.natDegree ∧ z^2 ∣ b.1)).card:ℝ) /
        (qK K:ℝ)^B ≤ 3*Real.exp (-c*Real.sqrt A) := by
  let D := 12000*((effectiveRows K 2:ℝ)+1)
  let v := Real.log (9/8)/2
  have hD : 0 < D := by dsimp [D]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  refine ⟨v/D,div_pos hv hD,?_⟩
  filter_upwards [cut_dominates_fourth_root (K := K),cut_bounds (K := K),
    Part37k.moving_gcd_tail_eventually (K := K),eventually_ge_atTop (16:ℕ)] with A hc hR hG h16 B _ N hn hdeg
  let J := classCut K A / 2
  let G := fun b : MonicDegK K B => J < (monicGcdK b.1 N).natDegree
  let S := fun b : MonicDegK K B => ∃ z : K[X], z.Monic ∧ J<z.natDegree ∧ z^2∣b.1
  have hbound : Real.sqrt A ≤ D*(J:ℝ) := by
    have h1 : 1^2 ≤ A.sqrt := Nat.le_sqrt'.mpr (by omega)
    have h2 : 1 ≤ A.sqrt.sqrt := Nat.le_sqrt'.mpr h1
    have hcut : classCut K A ≤ 3*J := by dsimp only [J]; omega
    have hh : (classCut K A:ℝ) ≤ 3*(J:ℝ) := by exact_mod_cast hcut
    refine hR.2.1.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_)
    dsimp only [D]; ring
  have hrel : (v/D)*Real.sqrt A ≤ v*(J:ℝ) := calc
    _ ≤ (v/D)*(D*(J:ℝ)) := mul_le_mul_of_nonneg_left hbound (div_pos hv hD).le
    _ = _ := by field_simp
  have hmain : Real.exp (-v*(J:ℝ)) ≤ Real.exp (-(v/D)*Real.sqrt A) :=
    Real.exp_le_exp.mpr (by linarith)
  have hgc := (hG B J hc N hn hdeg).trans hmain
  have hs0 := Part37b.density_large_square_divisor_le (K := K) B (J+1)
  have hq : (2:ℝ) ≤ qK K := qK_cast_ge_two (K := K)
  have hqi : (qK K:ℝ)⁻¹ ≤ (2:ℝ)⁻¹ := inv_anti₀ (by norm_num) hq
  have hden : (1:ℝ)/2 ≤ 1-(qK K:ℝ)⁻¹ := by linarith
  have hsq : (((univ : Finset (MonicDegK K B)).filter S).card:ℝ)/(qK K:ℝ)^B ≤
      2*Real.exp (-(v/D)*Real.sqrt A) := by
    refine hs0.trans ?_
    have hp : ((qK K:ℝ)⁻¹)^(J+1) ≤ (2:ℝ)⁻¹^J := by
      refine (pow_le_pow_left₀ (by positivity) hqi _).trans ?_
      rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by norm_num)
    have hvlog : v ≤ Real.log 2 := by
      have hh := Real.log_le_log (by norm_num : (0:ℝ) < 9/8) (by norm_num : (9/8:ℝ) ≤ 2)
      dsimp [v]; linarith [Real.log_two_gt_d9]
    have hex : (2:ℝ)⁻¹^J ≤ Real.exp (-(v/D)*Real.sqrt A) := by
      rw [inv_pow, ← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_nat_mul, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by nlinarith only [hrel, mul_le_mul_of_nonneg_right hvlog (Nat.cast_nonneg J)])
    calc _ ≤ ((2:ℝ)⁻¹^J) / (1/2) := div_le_div₀ (by positivity) hp (by norm_num) hden
         _ ≤ 2*Real.exp (-(v/D)*Real.sqrt A) := by linarith only [hex]
  have he : univ.filter (fun b => G b ∨ S b) = (univ.filter G) ∪ (univ.filter S) := by ext; simp
  have hcard : ((univ.filter (fun b => G b ∨ S b)).card:ℝ) ≤
      ((univ.filter G).card:ℝ)+((univ.filter S).card:ℝ) := by rw [he]; exact_mod_cast card_union_le ..
  have hh := div_le_div_of_nonneg_right hcard (by positivity : 0≤(qK K:ℝ)^B)
  rw [add_div] at hh
  exact hh.trans ((add_le_add hgc hsq).trans_eq (by ring))

/-- A single retained-pair estimate gives an unconditional almost-prime
estimate after the already bounded exceptional slopes are restored. -/
theorem retained_to_almost (s : ℕ) (g : K[X] → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (K₀ : ℕ) (OK : ℕ → ℕ → K[X] → Prop)
    (hOK : ∀ A B, B ≤ A → ∀ N, OK A B N → N ≠ 0 ∧ N.natDegree ≤ 2*A+2)
    (hpair : ∃ c : ℝ, 0<c ∧ ∀ᶠ A : ℕ in atTop, ∀ B ≤ A/K₀, ∀ N : K[X], OK A B N →
      ∀ b : Fin 2 → K[X], (∀ i,(b i).Monic) → (∀ i,(b i).natDegree=B) → b 0 ≠ b 1 →
      (∀ i,(monicGcdK (b i) N).natDegree ≤ classCut K A/2) →
      (∀ i, ¬∃ z : K[X], z.Monic ∧ classCut K A/2 < z.natDegree ∧ z^2 ∣ b i) →
        |(∑ a : MonicDegK K A, g (b 0*a.1+N)*g (b 1*a.1+N))/(qK K:ℝ)^A| ≤
          Real.exp (-c*Real.sqrt A)) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ A : ℕ in atTop, ∀ t : Fin s → ℕ, (∀ i,1≤t i) →
      (∑ i,t i) ≤ A/K₀ → ∀ N : K[X], OK A (∑ i,t i) N →
      |almostPrimeAvg A t (fun a b => g (b*a+N))| ≤
        Real.sqrt (2*(A:ℝ)*((s.factorial:ℝ)*(∏ i,((2*t i:ℕ):ℝ))/(qK K:ℝ)^(∑ i,t i)+
          Real.exp (-c*Real.sqrt A))) + Real.exp (-c*Real.sqrt A) := by
  classical
  obtain ⟨v,hv,hp⟩ := hpair
  obtain ⟨z,hz,hgcd⟩ := moving_slope_tail (K := K)
  let c := min v (z/2)
  have hc : 0<c := lt_min hv (by positivity)
  let C := (s.factorial:ℝ)*2^s*3
  refine ⟨c,hc,?_⟩
  filter_upwards [hp,hgcd,absorb_polynomial (P := s+1) hz,eventually_ge_atTop (max 1 ⌈C⌉₊)]
    with A hp htail hab hA t ht hb N hNok
  let B := ∑ i,t i
  let bad := fun b : K[X] => classCut K A/2 < (monicGcdK b N).natDegree ∨
    ∃ z : K[X], z.Monic ∧ classCut K A/2 < z.natDegree ∧ z^2∣b
  have hBA : B≤A := hb.trans (Nat.div_le_self ..)
  have hN := htail B hBA N (hOK A B hBA N hNok).1 (hOK A B hBA N hNok).2
  have hrow (p) (hp' : p∈primeTuples K t) (q) (hq' : q∈primeTuples K t)
      (hg1 : ¬bad (∏ i,p i)) (hg2 : ¬bad (∏ i,q i)) (hne : (∏ i,p i) ≠ (∏ i,q i)) :
      |(∑ a : MonicDegK K A, g ((∏ i,p i)*a.1+N)*g ((∏ i,q i)*a.1+N))/(qK K:ℝ)^A| ≤
        Real.exp (-v*Real.sqrt A) := by
    let b : Fin 2 → K[X] := ![∏ i,p i, ∏ i,q i]
    have hm (i : Fin 2) : (b i).Monic := by
      fin_cases i
      · exact (tuple_factors hp').1
      · exact (tuple_factors hq').1
    have hd (i : Fin 2) : (b i).natDegree=B := by
      fin_cases i
      · exact primeTuple_degree hp'
      · exact primeTuple_degree hq'
    have hgood (i : Fin 2) : ¬bad (b i) := by fin_cases i <;> assumption
    exact hp B hb N hNok b hm hd hne (fun i => le_of_not_gt fun h => hgood i (Or.inl h))
      (fun i h => hgood i (Or.inr h))
  let P : ℝ := (s.factorial:ℝ)*(∏ i,((2*t i:ℕ):ℝ))
  have hP : P ≤ ((s.factorial:ℝ)*2^s)*(A:ℝ)^s := by
    have htA (i) : t i ≤ A := (Finset.single_le_sum (fun j _ => Nat.zero_le (t j)) (mem_univ i)).trans hBA
    have h' : (∏ i, 2*t i) ≤ (2*A)^s := (Finset.prod_le_prod (s:=univ)
      (fun i _ => Nat.mul_le_mul_left 2 (htA i))).trans_eq (by simp)
    have hr : (∏ i,((2*t i:ℕ):ℝ)) ≤ (2*(A:ℝ))^s := by exact_mod_cast h'
    dsimp [P]; rw [mul_assoc, ← mul_pow]; exact mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)
  have he₁ : Real.exp (-v*Real.sqrt A) ≤ Real.exp (-c*Real.sqrt A) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (Real.sqrt_nonneg _))
  have he₂ : Real.exp (-(z/2)*Real.sqrt A) ≤ Real.exp (-c*Real.sqrt A) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..)) (Real.sqrt_nonneg _))
  have hraw := almostPrime_exception_transfer (K:=K) (A:=A) ((le_max_left ..).trans hA) t ht bad
    (fun a b => g (b*a+N)) (fun _ _ => hg _) (Real.exp_pos _).le hrow
  have hC : C ≤ A := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right ..).trans hA)
  have htail' : P*(3*Real.exp (-z*Real.sqrt A)) ≤ Real.exp (-c*Real.sqrt A) := by
    refine le_trans (mul_le_mul_of_nonneg_right hP (by positivity)) ?_
    calc _ = (A:ℝ)^s * C * Real.exp (-z*Real.sqrt A) := by dsimp only [C]; ring
         _ ≤ (A:ℝ)^s * A * Real.exp (-z*Real.sqrt A) := by gcongr
         _ ≤ _ := by rw [← pow_succ]; exact hab.trans he₂
  refine hraw.trans (add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add le_rfl he₁) (by positivity))) ?_)
  have hlast := (mul_le_mul_of_nonneg_left hN (by dsimp [P]; positivity : 0≤P)).trans htail'
  convert hlast using 3
  congr 2
  ext x
  simp [bad,B]

/-- The moving-shift statement uses all monic shifts of the prescribed degree
and all positive degree tuples in the indicated linear band. -/
def MovingAlmostPrimeBound (K : Type*) [Field K] [Fintype K] (s : ℕ) (g : K[X] → ℝ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ A : ℕ in atTop, ∀ t : Fin s → ℕ, (∀ i,1≤t i) →
    (∑ i,t i) ≤ A/(40000*(effectiveRows K 2+1)) → ∀ N : MonicDegK K (A+(∑ i,t i)+1),
    |almostPrimeAvg A t (fun a b => g (b*a+N.1))| ≤
      Real.sqrt (2*(A:ℝ)*((s.factorial:ℝ)*(∏ i,((2*t i:ℕ):ℝ))/(qK K:ℝ)^(∑ i,t i)+
        Real.exp (-c*Real.sqrt A))) + Real.exp (-c*Real.sqrt A)

theorem moving_mu_almost (s : ℕ) : MovingAlmostPrimeBound K s (fun x => (muK x:ℝ)) := by
  classical
  let OK := fun A B (N : K[X]) => N.Monic ∧ N.natDegree = A+B+1
  have hk := retained_to_almost (K:=K) s (fun x => (muK x:ℝ)) (fun x => by exact_mod_cast abs_muK_le_one x)
    (40000*(effectiveRows K 2+1)) OK (fun A B hBA N hn => ⟨hn.1.ne_zero,by rw [hn.2];omega⟩)
  obtain ⟨v,hv,hp⟩ := Part40b.moving_composite_mu_retained (K:=K)
  obtain ⟨c,hc,hx⟩ := hk ⟨v,hv,by
    filter_upwards [hp] with A h B hB N hn b hm hd hne hg hs
    simpa only [Fin.prod_univ_two,Int.cast_mul] using h B hB ⟨N,hn⟩ b hm hd hne
      (fun i => (hg i).trans (Nat.div_le_self ..)) (fun i h => hs i (by
        obtain ⟨w,hw,ht,hdv⟩ := h; exact ⟨w,hw,(Nat.div_le_self ..).trans_lt ht,hdv⟩))⟩
  exact ⟨c,hc,hx.mono (fun _ h t ht hb N => h t ht hb N.1 N.2)⟩

/-- Liouville covers both the lower-degree shifts, varying uniformly below
the output degree, and one-higher leading monic shifts. -/
def LiouvilleShift (A B : ℕ) (N : K[X]) : Prop :=
  N ≠ 0 ∧ (N.natDegree < A+B ∨ (N.Monic ∧ N.natDegree=A+B+1))

theorem lambda_almost_of_shape (s : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ A : ℕ in atTop, ∀ t : Fin s → ℕ, (∀ i,1≤t i) →
      (∑ i,t i) ≤ A/(40000*(effectiveRows K 2+1)) → ∀ N : K[X], LiouvilleShift A (∑ i,t i) N →
      |almostPrimeAvg A t (fun a b => (lambdaK (b*a+N):ℝ))| ≤
        Real.sqrt (2*(A:ℝ)*((s.factorial:ℝ)*(∏ i,((2*t i:ℕ):ℝ))/(qK K:ℝ)^(∑ i,t i)+
          Real.exp (-c*Real.sqrt A))) + Real.exp (-c*Real.sqrt A) := by
  classical
  apply retained_to_almost (K:=K) s (fun x => (lambdaK x:ℝ)) (fun x => by
    have h : |lambdaK x| ≤ 1 := by unfold lambdaK; split_ifs <;> simp [abs_pow]
    exact_mod_cast h) (40000*(effectiveRows K 2+1)) LiouvilleShift
  · rintro A B hBA N ⟨hN, hlo|⟨_,hd⟩⟩ <;> exact ⟨hN,by omega⟩
  obtain ⟨c,hc,hp⟩ := Part40a.liouville_pair_of_shape_sqrt (K:=K)
  refine ⟨c,hc,?_⟩
  filter_upwards [hp] with A H B hB N hNok b hm hd hne _ hs
  by_cases hb : B=0
  · have h1 (i : Fin 2) : b i=1 := Polynomial.eq_one_of_monic_natDegree_zero (hm i) ((hd i).trans hb)
    exact (hne ((h1 0).trans (h1 1).symm)).elim
  have hcros : b 1 * N + b 0 * N ≠ 0 := by
    rw [← add_mul]
    exact mul_ne_zero (fun hz => hne (add_eq_zero_iff_eq_polyK.mp hz).symm) hNok.1
  have hshape : Part40a.RowShape A b (fun _ => N) := by
    rcases hNok.2 with h|h
    · exact Or.inl (fun i => by simpa [hd i] using h)
    · exact Or.inr (fun i => ⟨h.1,by rw [hd,h.2]⟩)
  have row := H B (Nat.pos_of_ne_zero hb) hB b (fun _ => N) hm (fun i => (hd i).le) hshape hcros
    (fun i h => hs i (by obtain ⟨w,hw,ht,hdv⟩ := h; exact ⟨w,hw,(Nat.div_le_self ..).trans_lt ht,hdv⟩))
  simpa only [Part39a.wAvg,Fin.prod_univ_two,Int.cast_mul,card_monicDegK,Nat.cast_pow] using row

theorem moving_lambda_almost (s : ℕ) : MovingAlmostPrimeBound K s (fun x => (lambdaK x:ℝ)) := by
  obtain ⟨c,hc,h⟩ := lambda_almost_of_shape (K:=K) s
  exact ⟨c,hc,h.mono (fun _ h t ht hb N => h t ht hb N.1 ⟨N.2.1.ne_zero,Or.inr N.2⟩)⟩

/-- All nonzero shifts strictly below the product degree, uniformly over
every finite field of characteristic two and every positive degree tuple. -/
theorem mu_almost_strict_low (s : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ A : ℕ in atTop, ∀ t : Fin s → ℕ, (∀ i,1≤t i) →
      (∑ i,t i) ≤ A/(40000*(effectiveRows K 2+1)) → ∀ N : K[X], N≠0 → N.natDegree<A+(∑ i,t i) →
      |almostPrimeAvg A t (fun a b => (muK (b*a+N):ℝ))| ≤
        Real.sqrt (2*(A:ℝ)*((s.factorial:ℝ)*(∏ i,((2*t i:ℕ):ℝ))/(qK K:ℝ)^(∑ i,t i)+
          Real.exp (-c*Real.sqrt A))) + Real.exp (-c*Real.sqrt A) := by
  let OK := fun A B (N : K[X]) => N≠0 ∧ N.natDegree<A+B
  have hh := retained_to_almost (K:=K) s (fun x => (muK x:ℝ)) (fun x => by exact_mod_cast abs_muK_le_one x)
    (40000*(effectiveRows K 2+1)) OK (fun A B hBA N hN => ⟨hN.1,by have := hN.2; omega⟩)
  obtain ⟨v,hv,hp⟩ := Part39y.retained_strict_pair_Fq (K:=K)
  obtain ⟨c,hc,h⟩ := hh ⟨v,hv,by
    filter_upwards [hp] with A H B hB N hN b hm hd hne hg hs
    have hx : b 1*N+b 0*N≠0 := by
      rw [← add_mul]
      exact mul_ne_zero (fun he => hne (add_eq_zero_iff_eq_polyK.mp he).symm) hN.1
    have Q := H 0 (Nat.zero_le _) B hB b (fun _ => N) hm (fun i => (hd i).le)
      (fun i => by simpa only [Nat.sub_zero,hd] using hN.2) hx hs
      (fun i z _ hzb hzh => (Polynomial.natDegree_le_of_dvd
        (dvd_monicGcdK (Or.inl (hm i).ne_zero) hzb hzh) (monicGcdK_monic _ _).ne_zero).trans (hg i))
    simpa only [Nat.sub_zero,Part39a.wAvg,Fin.prod_univ_two,Int.cast_mul,card_monicDegK,Nat.cast_pow] using Q⟩
  exact ⟨c,hc,h.mono (fun _ h t ht hb N hn hd => h t ht hb N ⟨hn,hd⟩)⟩

/-- The exact diagonal term in the almost-prime bound decays in the
logarithmic lower band, even when the number of prescribed factors exceeds three. -/
private theorem diagonal_envelope (s : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ t : Fin s → ℕ,
      (s.factorial:ℝ)*(∏ i, ((2*t i:ℕ):ℝ))/(qK K:ℝ)^(∑ i,t i) ≤
        C / Real.sqrt ((qK K:ℝ)^(∑ i,t i)) := by
  let l := Real.log (qK K:ℝ)/2
  have hq : 1 < (qK K:ℝ) := lt_of_lt_of_le (by norm_num) (qK_cast_ge_two (K:=K))
  have hl : 0<l := div_pos (Real.log_pos hq) (by norm_num)
  let C := (s.factorial:ℝ)^2*(2/l)^s
  refine ⟨C,by dsimp only [C]; positivity,fun t => ?_⟩
  let B := ∑ i,t i
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg _
  have hP : (∏ i, ((2*t i:ℕ):ℝ)) ≤ (2*(B:ℝ))^s := by
    exact_mod_cast (show (∏ i,2*t i) ≤ (2*B)^s from (Finset.prod_le_prod (s:=univ)
      (fun i _ => Nat.mul_le_mul_left 2 (Finset.single_le_sum (fun j _ => Nat.zero_le (t j))
        (mem_univ i)))).trans_eq (by simp [B]))
  have he := Real.pow_div_factorial_le_exp (l*B) (mul_nonneg hl.le hB) s
  have hF : (0:ℝ)<s.factorial := by exact_mod_cast Nat.factorial_pos s
  have hex : Real.exp (l*B) = Real.sqrt ((qK K:ℝ)^B) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul (by positivity : (0:ℝ)≤qK K),
      Real.rpow_def_of_pos (by positivity : (0:ℝ)<qK K)]
    congr 1; dsimp only [l]; ring
  have hbig : (s.factorial:ℝ)*(2*(B:ℝ))^s ≤ C*Real.sqrt ((qK K:ℝ)^B) := by
    rw [← hex]
    have hL := mul_le_mul_of_nonneg_left ((div_le_iff₀ hF).mp he)
      (by positivity : (0:ℝ) ≤ (s.factorial:ℝ)*(2/l)^s)
    convert hL using 1
    · rw [mul_assoc,← mul_pow]; field_simp
    · dsimp only [C]; ring
  have hQ : (0:ℝ)<(qK K:ℝ)^B := by positivity
  rw [div_le_div_iff₀ hQ (Real.sqrt_pos.mpr hQ)]
  exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hP hF.le).trans hbig)
    (Real.sqrt_nonneg _)).trans_eq (by rw [mul_assoc,← sq,Real.sq_sqrt hQ.le])

/-- Cancellation in the full logarithmic-to-linear moving almost-prime band. -/
theorem moving_almost_log_to_linear {g : K[X] → ℝ} (s : ℕ) (H : MovingAlmostPrimeBound K s g)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ A : ℕ in atTop, ∀ t : Fin s → ℕ, (∀ i,1≤t i) → A^3 ≤ qK K^(∑ i,t i) →
      (∑ i,t i) ≤ A/(40000*(effectiveRows K 2+1)) → ∀ N : MonicDegK K (A+(∑ i,t i)+1),
      |almostPrimeAvg A t (fun a b => g (b*a+N.1))| < ε := by
  obtain ⟨c,hc,hm⟩ := H
  obtain ⟨C,hC,hdiag⟩ := diagonal_envelope (K:=K) s
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlim : Tendsto (fun A : ℕ => (2*C)/Real.sqrt A) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hs
  have h11 : Tendsto (fun A : ℕ => 2/(A:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hsum : Tendsto (fun A : ℕ => 2*C/Real.sqrt A+2/(A:ℝ)) atTop (nhds 0) :=
    by simpa using hlim.add h11
  have hxp : Tendsto (fun A : ℕ => Real.exp (-c*Real.sqrt A)) atTop (nhds 0) := by
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hs.const_mul_atTop hc)
  have htot : Tendsto (fun A : ℕ => Real.sqrt (2*C/Real.sqrt A+2/(A:ℝ))+
      Real.exp (-c*Real.sqrt A)) atTop (nhds 0) := by simpa using hsum.sqrt.add hxp
  filter_upwards [hm,absorb_polynomial (P := 2) hc,htot.eventually_lt_const hε,
    eventually_ge_atTop (1:ℕ)] with A hsum hab heps hA t ht hlog hb N
  have hp : (0:ℝ)<A := by exact_mod_cast hA
  have hqr : (A:ℝ)^3 ≤ (qK K:ℝ)^(∑ i,t i) := by exact_mod_cast hlog
  have hsr : (A:ℝ)*Real.sqrt A ≤ Real.sqrt ((qK K:ℝ)^(∑ i,t i)) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by
      rw [mul_pow,Real.sq_sqrt hp.le]; nlinarith only [hqr])
  have hterm : 2*(A:ℝ)*(C / Real.sqrt ((qK K:ℝ)^(∑ i,t i))) ≤ 2*C/Real.sqrt A := by
    rw [← mul_div_assoc,div_le_div_iff₀ (Real.sqrt_pos.mpr (pow_pos (qK_cast_pos (K:=K)) _)) (Real.sqrt_pos.mpr hp)]
    nlinarith only [mul_le_mul_of_nonneg_left hsr (by positivity : (0:ℝ)≤2*C)]
  have hE : (A:ℝ)^2*Real.exp (-c*Real.sqrt A) ≤ 1 :=
    hab.trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)))
  have he : 2*(A:ℝ)*Real.exp (-c*Real.sqrt A) ≤ 2/A := (le_div_iff₀ hp).mpr (by nlinarith only [hE])
  refine (hsum t ht hb N).trans_lt (lt_of_le_of_lt (add_le_add ?_ le_rfl) heps)
  apply Real.sqrt_le_sqrt
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_left (hdiag t) (by positivity)).trans hterm) he

end SuperPolyChar2.Part37m
