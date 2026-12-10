import SuperPolyChar2.Part37fAffineHeadCRT
import SuperPolyChar2.Part37fSemiprimeConductors
import SuperPolyChar2.Part34c1LiouvilleChowlaClosure

/-! # Square-divisor classes for semiprime Liouville correlations -/

namespace SuperPolyChar2.Part37i

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b1 Char2Chowla.Part27b2A Char2Chowla.Part27b2D
open SuperPolyChar2.Part32a SuperPolyChar2.Part32d SuperPolyChar2.Part33a
open SuperPolyChar2.Part34 SuperPolyChar2.Part36a SuperPolyChar2.Part37
open SuperPolyChar2.Part37f SuperPolyChar2.Part39a SuperPolyChar2.Part39j
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n
noncomputable local instance (n : ℕ) : Fintype (degreeLT K n) := fintypeDegreeLTK K n

omit [Fintype K] [CharP K 2] in
/-- Division by a square divisor preserves primitivity at the original prime. -/
theorem head_prime_nondvd {Q h d k r : K[X]} (hQh : ¬ Q ∣ h)
    (he : d^2 * k = Q*r + h) : ¬ Q ∣ k := by
  intro hdiv
  have hh : Q ∣ Q*r+h := he ▸ dvd_mul_of_dvd_right hdiv _
  exact hQh ((dvd_add_right (dvd_mul_right Q r)).mp hh)

omit [Fintype K] in
/-- Clearing the class divisors cancels the common residue in characteristic two. -/
theorem frozen_head_cross_identity {Q₁ Q₂ h₁ h₂ d₁ d₂ u₁ u₂ k₁ k₂ D r : K[X]}
    (h₁D : d₁*u₁ = D) (h₂D : d₂*u₂ = D)
    (he₁ : d₁^2*k₁=Q₁*r+h₁) (he₂ : d₂^2*k₂=Q₂*r+h₂) :
    (d₁^2*d₂^2)*((Q₂*u₂)^2*(Q₁*k₁)+(Q₁*u₁)^2*(Q₂*k₂)) =
      D^2*(Q₂^2*(Q₁*h₁)+Q₁^2*(Q₂*h₂)) := by
  calc _ = (d₂*u₂)^2 * Q₂^2 * Q₁ * (d₁^2*k₁) +
           (d₁*u₁)^2 * Q₁^2 * Q₂ * (d₂^2*k₂) := by ring
    _ = (D^2 * Q₁^2 * Q₂^2 * r + D^2 * Q₁^2 * Q₂^2 * r) +
        D^2*(Q₂^2*(Q₁*h₁)+Q₁^2*(Q₂*h₂)) := by rw [h₁D,h₂D,he₁,he₂]; ring
    _ = _ := by rw [add_eq_zero_iff_eq_polyK.mpr (rfl : D^2 * Q₁^2 * Q₂^2 * r = _), zero_add]

/-- Distinct affine slots retain a nonzero determinant after square stripping
in one common residue class, including repeated slopes with distinct shifts. -/
theorem frozen_head_cross_ne {L B : ℕ} (Q h d u k : Fin L → K[X]) {D r : K[X]}
    (hQ : ∀ i, Q i ∈ monicIrredFinsetK K B) (h0 : ∀ i, h i ≠ 0)
    (hdeg : ∀ i, (h i).natDegree < B) (hrow : Function.Injective (fun i => (Q i,h i)))
    (hD : D ≠ 0) (hdu : ∀ i, d i*u i=D) (he : ∀ i, (d i)^2*k i=Q i*r+h i)
    {i j : Fin L} (hne : i ≠ j) :
    (Q j*u j)^2*(Q i*k i)+(Q i*u i)^2*(Q j*k j) ≠ 0 := by
  have hcore := crossCore_ne_zero Q h hQ h0 hdeg hrow hne
  have hprod := mul_ne_zero (pow_ne_zero 2 hD) hcore
  have eqn := frozen_head_cross_identity (hdu i) (hdu j) (he i) (he j)
  intro bad
  rw [bad,mul_zero] at eqn
  exact hprod eqn.symm

/-- Large row primes act by units on the lifted slope. The possible divisors
of its cofactor are excluded by degree, and the prime slope is excluded by
primitivity of the divided affine shift. -/
theorem frozen_head_large_prime {Q u k π P G : K[X]} (hQm : Q.Monic) (hQi : Irreducible Q)
    (hu : u ≠ 0) (hQk : ¬ Q ∣ k) (hπ : π ≠ 0) (hPm : P.Monic) (hPi : Irreducible P)
    (hr : π.natDegree < P.natDegree) (huP : u.natDegree < P.natDegree)
    (hd : P ∣ axisD π ((Q*u)^2*G + Q*k)) : ¬ P ∣ Q*u := by
  have hpr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi
  have hQu : ¬ P ∣ u := fun hp => (not_lt_of_ge (Polynomial.natDegree_le_of_dvd hp hu)) huP
  intro hdiv
  have hPQ := (hpr.dvd_or_dvd hdiv).resolve_right hQu
  have hQpr : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQi
  have he := monic_prime_dvd_prime_eq hPm hQm hpr hQpr hPQ
  subst P
  rw [axisD_dil] at hd
  have hDQ := (dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_right Q u) _)).mp hd
  have hDQ' : Q ∣ axisD Q (π*k) := by simpa only [axisD,mul_left_comm π Q] using hDQ
  have hQpk : Q ∣ π*k := by
    refine ⟨(axisE Q (π*k) /ₘ Q)^2 + X*(axisD Q (π*k) /ₘ Q)^2, ?_⟩
    simpa using axis_case2_factor hQm hQi hDQ' 0
  exact (hQpr.dvd_or_dvd hQpk).elim (fun hp => (not_lt_of_ge (natDegree_le_of_dvd hp hπ)) hr) hQk

private theorem affineMuCorr_as_mean {L n : ℕ} (b h : Fin L → K[X]) :
    affineMuCorrK b h n = wAvg (fun x : degreeLT K n =>
      ((∏ i, muK (b i*(monicOfDegLT n x).1+h i) : ℤ):ℝ)) := by
  unfold affineMuCorrK wAvg
  rw [card_degreeLTK, Nat.cast_pow, one_div_mul_eq_div, Int.cast_sum]
  congr 1
  symm
  exact (monicOfDegLT (K:=K) n).sum_comp (fun a : MonicDegK K n =>
    ((∏ i, muK (b i*a.1+h i) : ℤ):ℝ))

/-- Freeze the prime squarefree cores in all slots at once. The extracted
sign is constant throughout the common affine box. -/
theorem frozen_head_mu_bound {L n : ℕ} (Q u k : Fin L → K[X])
    (hQ : ∀ i, Irreducible (Q i)) (hc : ∀ i, ¬ Q i ∣ k i) :
    |affineMuCorrK (fun i => Q i*(u i)^2) k n| ≤
      |wAvg (dilCorrIntegrandK (fun i => Q i*u i) (fun i => Q i*k i) n)| := by
  let z : ℝ := ((∏ i, muK (Q i) : ℤ):ℝ)
  have hz : |z| ≤ 1 := by
    dsimp only [z]
    rw [Int.cast_prod, Finset.abs_prod]
    calc _ ≤ ∏ _i : Fin L, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
            (fun i _ => by exact_mod_cast abs_muK_le_one (Q i))
      _ = 1 := by simp
  have heq (x : degreeLT K n) :
      ((∏ i, muK (Q i*(u i)^2*(monicOfDegLT n x).1 + k i):ℤ):ℝ) =
      z * dilCorrIntegrandK (fun i => Q i*u i) (fun i => Q i*k i) n x := by
    have hi (i : Fin L) := (mobius_frob_freeze_identity_Fq (b:=Q i*(u i)^2)
      (S_b:=Q i) (R_b:=u i) rfl (hQ i).squarefree ((hQ i).coprime_iff_not_dvd.mpr (hc i))
      (monicOfDegLT n x).1).1
    simp only [z, dilCorrIntegrandK, hi, Finset.prod_mul_distrib, Int.cast_mul]
  rw [affineMuCorr_as_mean]
  simp_rw [heq]
  unfold wAvg
  rw [← Finset.mul_sum, mul_div_assoc, abs_mul]
  exact (mul_le_mul_of_nonneg_right hz (abs_nonneg _)).trans_eq (one_mul _)

/-- The conditions retained by every compatible square-divisor class. -/
structure FrozenHeadShape {L : ℕ} (B δ : ℕ) (c a : Fin L → K[X]) : Prop where
  monic : ∀ i, (c i).Monic
  slopeDegree : ∀ i, (c i).natDegree ≤ B+δ
  shiftDegree : ∀ i, (a i).natDegree ≤ 2*(B+δ)
  core : ∀ i j, i ≠ j → (c j)^2*a i+(c i)^2*a j ≠ 0
  unit : ∀ i (π P G : K[X]), π ≠ 0 → P.Monic → Irreducible P →
    π.natDegree < P.natDegree → δ < P.natDegree →
    P ∣ axisD π ((c i)^2*G+a i) → ¬ P ∣ c i

/-- Convert a bound uniform over frozen, nondegenerate dilated rows to a
bound for the square-divisor class in the truncated Liouville expansion. -/
theorem affineHeadClass_le_of_frozen_head {L n B J : ℕ} (Q h d : Fin L → K[X])
    (hQ : ∀ i, Q i ∈ monicIrredFinsetK K B) (h0 : ∀ i, h i ≠ 0)
    (hh : ∀ i, (h i).natDegree < B) (hrow : Function.Injective (fun i => (Q i,h i)))
    (hd : ∀ i, (d i).Monic) (hJ : ∀ i, (d i).natDegree ≤ J)
    {E : ℝ} (hE : 0 ≤ E)
    (hbound : ∀ δ ≤ L*J, ∀ c a : Fin L → K[X], FrozenHeadShape B δ c a →
      |wAvg (dilCorrIntegrandK c a (n-2*δ))| ≤ E) :
    |affineHeadClass Q h d n| ≤ E := by
  classical
  let D := tupleLcmK d
  have hDm : D.Monic := lcmModK_monic d
  have hδ : D.natDegree ≤ L*J := (natDegree_lcmModK_le_sum hd).trans
    ((Finset.sum_le_sum (fun i _ => hJ i)).trans_eq (by simp))
  unfold affineHeadClass
  split_ifs with hsol
  · let r := hsol.choose %ₘ D^2
    let u (i : Fin L) := D /ₘ d i
    let t (i : Fin L) := (Q i*r+h i) /ₘ (d i)^2
    have hdiv : D^2 ∣ hsol.choose-r :=
      ⟨hsol.choose /ₘ D^2, by dsimp [r]; linear_combination (Polynomial.modByMonic_add_div hsol.choose (D^2)).symm⟩
    have hfit (i : Fin L) : (d i)^2 ∣ Q i*r+h i := by
      rw [show Q i*r+h i = (Q i*hsol.choose+h i)-Q i*(hsol.choose-r) by ring]
      exact dvd_sub (hsol.choose_spec i) (dvd_mul_of_dvd_right
        (dvd_trans (pow_dvd_pow_of_dvd (dvd_lcmModK (hd i)) 2) hdiv) _)
    have hu (i : Fin L) : d i*u i = D := by
      have e := Polynomial.modByMonic_add_div D (d i)
      rwa [(Polynomial.modByMonic_eq_zero_iff_dvd (hd i)).mpr (dvd_lcmModK (hd i)), zero_add] at e
    have he (i : Fin L) : (d i)^2*t i = Q i*r+h i := by
      have e := Polynomial.modByMonic_add_div (Q i*r+h i) ((d i)^2)
      rwa [(Polynomial.modByMonic_eq_zero_iff_dvd ((hd i).pow 2)).mpr (hfit i),zero_add] at e
    have huM (i : Fin L) : (u i).Monic :=
      Polynomial.Monic.of_mul_monic_left (hd i) ((hu i).symm ▸ hDm)
    have hq (i : Fin L) := mem_monicIrredFinsetK_iff.mp (hQ i)
    have hc (i : Fin L) : ¬ Q i ∣ t i := head_prime_nondvd
      (fun hp => (not_lt_of_ge (Polynomial.natDegree_le_of_dvd hp (h0 i))) ((hq i).2.2 ▸ hh i)) (he i)
    have huD (i : Fin L) : (u i).natDegree ≤ D.natDegree :=
      Polynomial.natDegree_le_of_dvd (dvd_of_mul_left_dvd (by rw [hu i])) hDm.ne_zero
    have hrD : r.natDegree ≤ 2*D.natDegree := by
      by_cases hz : r = 0
      · simp [hz]
      · have hl : r.degree < (D^2).degree := Polynomial.degree_modByMonic_lt hsol.choose (hDm.pow 2)
        rw [Polynomial.degree_eq_natDegree hz,Polynomial.degree_eq_natDegree (hDm.pow 2).ne_zero] at hl
        have hlt : r.natDegree < (D^2).natDegree := WithBot.coe_lt_coe.mp hl
        rw [hDm.natDegree_pow] at hlt
        omega
    change |affineMuCorrK (fun i => Q i*(u i)^2) t (n-2*D.natDegree)| ≤ E
    refine (frozen_head_mu_bound Q u t (fun i => (hq i).2.1) hc).trans
      (hbound D.natDegree hδ _ _ ⟨fun i => (hq i).1.mul (huM i), ?_, ?_, ?_, ?_⟩)
    · intro i
      exact (Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add ((hq i).2.2.le) (huD i))
    · intro i
      have hm : (Q i*r).natDegree ≤ (Q i).natDegree+r.natDegree := Polynomial.natDegree_mul_le
      have ha := Polynomial.natDegree_add_le (Q i*r) (h i)
      have hqdeg := (hq i).2.2
      have hd' := hh i
      have ht : (t i).natDegree ≤ (Q i*r+h i).natDegree := by
        dsimp only [t]
        rw [Polynomial.natDegree_divByMonic _ ((hd i).pow 2)]
        omega
      have hfinal : (Q i*t i).natDegree ≤ (Q i).natDegree+(t i).natDegree := Polynomial.natDegree_mul_le
      omega
    · exact fun i j hne => frozen_head_cross_ne Q h d u t hQ h0 hh hrow hDm.ne_zero hu he hne
    · exact fun i π P G hp hm hi hr hg hdiv' =>
        frozen_head_large_prime (hq i).1 (hq i).2.1 (huM i).ne_zero (hc i) hp hm hi hr ((huD i).trans_lt hg) hdiv'
  · simpa only [abs_zero] using hE

open Filter SuperPolyChar2.Part39d
open scoped Topology

/-- Square-divisor cutoff with at least four powers of the long degree in its tail. -/
def headCut (n : ℕ) := 4*(Nat.log 2 n+1)

private theorem cut_pow (A : ℕ) : A^4 ≤ 2^(headCut A) := by
  have h := le_of_lt (Nat.lt_pow_succ_log_self (b:=2) (by decide) A)
  simpa only [headCut,pow_mul,Nat.mul_comm 4 (Nat.log 2 A+1),Nat.succ_eq_add_one] using Nat.pow_le_pow_left h 4

open SuperPolyChar2.Part36b2b SuperPolyChar2.Part36b1b

/-- Uniformly bounded compatible square classes contribute only a constant
times their bound. Both discarded square tails are controlled by the same cutoff. -/
theorem lambda_mean_of_head_bound_at_cut (L : ℕ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A B J : ℕ} (b h : Fin L → K[X]) {E : ℝ}, 0 ≤ E →
      4 ≤ A → 2*B+2 ≤ A → (∀ i, (b i).Monic) → (∀ i, (b i).natDegree ≤ B) →
      (∀ i, IsCoprime (b i) (h i)) → (∀ i, (h i).natDegree ≤ A+B+1) →
      2*(L*J) ≤ A → (A+B+1)/2+J ≤ A →
      (∀ d ∈ Fintype.piFinset (fun _ : Fin L => monicDegLeFinsetK K (J)),
        |affineHeadClass b h d A| ≤ E) →
      |(∑ F : MonicDegK K A, ((∏ i, lambdaK (b i*F.1+h i):ℤ):ℝ)) / (qK K:ℝ)^A| ≤
        E*C + 8*(L:ℝ)*((qK K:ℝ)^J)⁻¹ := by
  obtain ⟨C,hC,happly⟩ := affine_liouville_mass_transfer (K:=K) L 0 hL
  refine ⟨C,hC,?_⟩
  intro A B J b h E hE hA hB hb hdeg hc hh hsum htail hclass
  have hx := happly b h E hE hA hB hb hdeg hc hh hsum (fun d hd => by simpa only [pow_zero,mul_one] using hclass d hd)
  have hq : (0:ℝ) < qK K := qK_cast_pos (K:=K)
  have htail' : (qK K:ℝ)^(((A+B+1)/2:ℕ):ℝ)/(qK K:ℝ)^A ≤ ((qK K:ℝ)^(J))⁻¹ := by
    rw [Real.rpow_natCast,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ qK K from (two_le_qK (K:=K)).trans' (by decide))) htail
  simp only [mul_div_assoc] at hx
  apply hx.trans
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail' (by norm_num : (0:ℝ)≤2))
    (show (0:ℝ)≤2*L by positivity)
  linarith only [h]

/-- Uniformly bounded compatible square classes contribute only a constant
times their bound. Both discarded square tails save four powers of the degree. -/
theorem lambda_mean_of_head_bound (L : ℕ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A B : ℕ} (b h : Fin L → K[X]) {E : ℝ}, 0 ≤ E →
      4 ≤ A → 2*B+2 ≤ A → (∀ i, (b i).Monic) → (∀ i, (b i).natDegree ≤ B) →
      (∀ i, IsCoprime (b i) (h i)) → (∀ i, (h i).natDegree ≤ A+B+1) →
      2*(L*headCut A) ≤ A → (A+B+1)/2+headCut A ≤ A →
      (∀ d ∈ Fintype.piFinset (fun _ : Fin L => monicDegLeFinsetK K (headCut A)),
        |affineHeadClass b h d A| ≤ E) →
      |(∑ F : MonicDegK K A, ((∏ i, lambdaK (b i*F.1+h i):ℤ):ℝ)) / (qK K:ℝ)^A| ≤
        E*C + 8*(L:ℝ)/(A:ℝ)^4 := by
  obtain ⟨C,hC,happly⟩ := lambda_mean_of_head_bound_at_cut (K:=K) L hL
  refine ⟨C,hC,?_⟩
  intro A B b h E hE hA hB hb hdeg hc hh hsum htail hclass
  have hx := happly b h hE hA hB hb hdeg hc hh hsum htail hclass
  have hq : (0:ℝ) < qK K := qK_cast_pos (K:=K)
  have hA' : 0 < (A:ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hp : (A:ℝ)^4 ≤ (qK K:ℝ)^(headCut A) := by
    exact_mod_cast (cut_pow A).trans (Nat.pow_le_pow_left (two_le_qK (K:=K)) _)
  have hinv : ((qK K:ℝ)^(headCut A))⁻¹ ≤ 1/(A:ℝ)^4 := by
    rw [← one_div]; exact one_div_le_one_div_of_le (by positivity) hp
  calc _ ≤ E*C + 8*(L:ℝ)*((qK K:ℝ)^(headCut A))⁻¹ := hx
    _ ≤ E*C + 8*(L:ℝ)*(1/(A:ℝ)^4) := by gcongr
    _ = _ := by ring

private def rootHeadCut (L σ A : ℕ) := witnessRadius σ (A/2)/(2*(L+1))

private theorem sqrt_le_twice {A m : ℕ} (h : A ≤ 4*m) :
    Real.sqrt A ≤ 2*Real.sqrt m := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have h' : (A:ℝ) ≤ 4*m := by exact_mod_cast h
  nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) m),h']

private theorem root_head_geometry (L σ T N : ℕ) (hT : 1 ≤ T) :
    ∀ᶠ A : ℕ in atTop,
    let J := rootHeadCut L σ A
    Real.sqrt A ≤ (16000*((σ:ℝ)+1)*((L:ℝ)+1))*J ∧
    ∀ δ ≤ L*J, ∀ B ≤ A/(4*T),
      let n := A-2*δ
      N ≤ n ∧ A ≤ 2*n ∧ δ ≤ witnessRadius σ n ∧ B+δ ≤ n/T ∧ 4*δ ≤ A := by
  let G := 2*(L+1)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (witnessRadius_eventually σ (max (4*T) G))
  filter_upwards [eventually_ge_atTop (2*M+2*N+2)] with A hA
  let m := A/2
  let r := witnessRadius σ m
  let J := rootHeadCut L σ A
  have hAm : A ≤ 4*m := by dsimp only [m]; omega
  have hmA : m ≤ A := Nat.div_le_self .. 
  obtain ⟨hR,hs,hroot⟩ := hM m (by dsimp only [m]; omega)
  have h4T : 4*T ≤ r := (le_max_left _ _).trans hR
  have hG : G ≤ r := (le_max_right _ _).trans hR
  have hGpos : 0 < G := by dsimp only [G]; omega
  have hJ1 : 1 ≤ J := (Nat.le_div_iff_mul_le hGpos).mpr (by simpa only [one_mul] using hG)
  have hJG : J*G ≤ r := Nat.div_mul_le_self .. 
  have hGJ : r < (J+1)*G := by
    have hz := Nat.mod_lt r hGpos
    have heq := Nat.mod_add_div r G
    change r < (r/G+1)*G
    rw [Nat.add_mul,one_mul,Nat.mul_comm (r/G) G]
    omega
  have hR' : (r:ℝ) ≤ 4*((L:ℝ)+1)*(J:ℝ) := by
    have hg' : r ≤ 4*(L+1)*J := calc
      _ ≤ (J+1)*G := hGJ.le
      _ ≤ (2*J)*G := Nat.mul_le_mul_right _ (by omega)
      _ = 4*(L+1)*J := by dsimp [G]; ring
    exact_mod_cast hg'
  constructor
  · have hh := mul_le_mul_of_nonneg_left hR' (show 0 ≤ 2000*((σ:ℝ)+1) by positivity)
    change Real.sqrt A ≤ (16000*((σ:ℝ)+1)*((L:ℝ)+1))*J
    nlinarith only [sqrt_le_twice hAm,hroot,hh]
  · intro δ hδ B hB
    let n := A-2*δ
    have hδ' : 2*δ ≤ r := by
      have hx : 2*δ ≤ 2*(L*J) := Nat.mul_le_mul_left _ hδ
      have hg : 2*(L*J) ≤ J*G := by dsimp [G]; nlinarith only [Nat.zero_le J]
      exact hx.trans (hg.trans hJG)
    have hr2 : r^2 ≤ m :=
      (Nat.le_mul_of_pos_left _ (by positivity : 0<10000*(σ+1))).trans hs
    have h4 : 4*T*δ ≤ A := calc
      _ ≤ r*r := Nat.mul_le_mul h4T (by omega)
      _ ≤ A := (by simpa [pow_two] using hr2.trans hmA)
    have hδ4 : 4*δ ≤ A := (Nat.mul_le_mul_right δ (show 4 ≤ 4*T by omega)).trans h4
    have hAn : A ≤ 2*n := by dsimp only [n]; omega
    have hmn : m ≤ n := by dsimp only [m,n]; omega
    have hrad : δ ≤ witnessRadius σ n := by
      have hx : m.sqrt/(2000*(σ+1)) ≤ n.sqrt/(2000*(σ+1)) := Nat.div_le_div_right (Nat.sqrt_le_sqrt hmn)
      dsimp only [r,witnessRadius] at hδ' ⊢
      omega
    have hb' := (Nat.le_div_iff_mul_le (show 0 < 4*T by omega)).mp hB
    have hsum : (B+δ)*T ≤ n := by
      have heq : 4*((B+δ)*T) = B*(4*T) + 4*T*δ := by ring
      omega
    exact ⟨by omega,hAn,hrad,(Nat.le_div_iff_mul_le hT).mpr hsum,hδ4⟩

/-- Prime affine Liouville rows, allowing a given prime in several slots but
requiring distinct (prime, shift) pairs. The constant is uniform in the shifts. -/
theorem prime_liouville_rows_sqrt_Fq (L : ℕ) (hL : 0 < L) :
    ∃ z : ℝ, 0 < z ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B →
      B ≤ A/(4*(10000*(Part37h.effectiveRows K L+1))) → ∀ Q h : Fin L → K[X],
      (∀ i, Q i ∈ monicIrredFinsetK K B) → (∀ i, h i ≠ 0) → (∀ i, (h i).natDegree < B) →
      Function.Injective (fun i => (Q i,h i)) →
      |(∑ F : MonicDegK K A, ((∏ i, lambdaK (Q i*F.1+h i):ℤ):ℝ)) / (qK K:ℝ)^A| ≤
        Real.exp (-z*Real.sqrt A) := by
  classical
  let σ := Part37h.effectiveRows K L
  let T := 10000*(σ+1)
  have hT : 1 ≤ T := by dsimp [T]; omega
  obtain ⟨v,hv,H⟩ := dilated_rows_linear_Fq (K:=K) L hL
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  let D := 16000*((σ:ℝ)+1)*((L:ℝ)+1)
  have hD : 0 < D := by dsimp [D]; positivity
  let u := min (v/2) (Real.log 2/D)
  have hu : 0 < u := lt_min (by positivity) (by positivity)
  obtain ⟨C,hC,htr⟩ := lambda_mean_of_head_bound_at_cut (K:=K) L hL
  obtain ⟨M,hM⟩ := exists_nat_gt (C+8*(L:ℝ))
  refine ⟨u/2,by positivity,?_⟩
  filter_upwards [root_head_geometry L σ T N hT, eventually_ge_atTop 8,
    eventually_ge_atTop M,absorb_polynomial (P:=1) hu] with A hgeom hA hMA habs
  let J := rootHeadCut L σ A
  obtain ⟨hJ,hgeo⟩ := hgeom
  intro B hB hband Q h hQ h0 hh hrow
  have hAP : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A by omega)
  have h4B : 4*B ≤ A := by
    have hs := (Nat.le_div_iff_mul_le (show 0<4*T by omega)).mp hband
    dsimp only [T] at hs
    calc 4*B ≤ B*(4*T) := by
          rw [Nat.mul_comm 4 B]
          exact Nat.mul_le_mul_left B (by omega)
      _ ≤ A := hs
  have hgeo' := hgeo (L*J) le_rfl B hband
  dsimp only at hgeo'
  have hcs : J ≤ L*J := Nat.le_mul_of_pos_left _ hL
  have hpair : 4*(L*J) ≤ A := by omega
  have hq (i : Fin L) := mem_monicIrredFinsetK_iff.mp (hQ i)
  have hc (i : Fin L) : IsCoprime (Q i) (h i) :=
    (hq i).2.1.coprime_iff_not_dvd.mpr (fun hp =>
      (not_lt_of_ge (Polynomial.natDegree_le_of_dvd hp (h0 i))) ((hq i).2.2 ▸ hh i))
  have hclass (d : Fin L → K[X]) (hd : d ∈ Fintype.piFinset (fun _ : Fin L => monicDegLeFinsetK K (J))) :
      |affineHeadClass Q h d A| ≤ Real.exp (-u*Real.sqrt A) := by
    have hdm (i) := mem_monicDegLeFinsetK.mp (Fintype.mem_piFinset.mp hd i)
    apply affineHeadClass_le_of_frozen_head Q h d hQ h0 hh hrow (fun i => (hdm i).1)
      (fun i => (hdm i).2) (by positivity)
    intro δ hδ c a shape
    let n := A-2*δ
    obtain ⟨hNn,hAn,hr,hsize,_⟩ := hgeo δ hδ B hband
    have hw := hN n hNn (B+δ) (by omega) hsize c a
      shape.monic shape.slopeDegree shape.shiftDegree shape.core
      (fun π hπ i f P hm hi hdeg hdrow => by
        have Hπ := mem_monicIrredFinsetK_iff.mp hπ
        change 4*witnessRadius σ n<P.natDegree at hdeg
        have hδr : δ ≤ witnessRadius σ n := hr
        have hπdeg : π.natDegree = witnessRadius σ n := Hπ.2.2
        exact shape.unit i π P f.1 Hπ.1.ne_zero hm hi (by rw [hπdeg]; omega)
          (hδr.trans_lt (by omega)) hdrow)
    have hsn := sqrt_le_twice (A:=A) (m:=n) (by dsimp only [n] at *; omega)
    have hsmall : u ≤ v/2 := min_le_left _ _
    have hscale := mul_le_mul_of_nonneg_left hsn hu.le
    have hvc := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 2*Real.sqrt n by positivity)
    exact hw.trans (Real.exp_le_exp.mpr (by linarith only [hscale,hvc]))
  have ht := htr Q h (Real.exp_pos (-u*Real.sqrt A)).le (by omega) (by omega)
    (fun i => (hq i).1) (fun i => (hq i).2.2.le) hc (fun i => by have := hh i; omega)
    (by omega) (by omega) hclass
  have hq' := qK_cast_pos (K:=K)
  have huD : u*D ≤ Real.log 2 := (le_div_iff₀ hD).mp (min_le_right _ _)
  have htq : ((qK K:ℝ)^J)⁻¹ ≤ Real.exp (-u*Real.sqrt A) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq', ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hq2 := Real.log_le_log (by norm_num : (0:ℝ) < 2) (qK_cast_ge_two (K:=K))
    have hj' : Real.sqrt A ≤ D*J := hJ
    nlinarith only [mul_le_mul_of_nonneg_left hj' hu.le,
      mul_le_mul_of_nonneg_right (huD.trans hq2) (Nat.cast_nonneg (α:=ℝ) J)]
  have hconst : C+8*(L:ℝ) ≤ A := hM.le.trans (by exact_mod_cast hMA)
  calc _ ≤ Real.exp (-u*Real.sqrt A)*C+8*(L:ℝ)*((qK K:ℝ)^J)⁻¹ := ht
    _ ≤ (C+8*(L:ℝ))*Real.exp (-u*Real.sqrt A) := by
        linarith only [mul_le_mul_of_nonneg_left htq (show (0:ℝ)≤8*L by positivity)]
    _ ≤ (A:ℝ)*Real.exp (-u*Real.sqrt A) := mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le
    _ ≤ _ := by simpa only [pow_one] using habs

theorem prime_liouville_rows_linear_Fq (L : ℕ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B →
      B ≤ A/(4*(10000*(Part37h.effectiveRows K L+1))) → ∀ Q h : Fin L → K[X],
      (∀ i, Q i ∈ monicIrredFinsetK K B) → (∀ i, h i ≠ 0) → (∀ i, (h i).natDegree < B) →
      Function.Injective (fun i => (Q i,h i)) →
      |(∑ F : MonicDegK K A, ((∏ i, lambdaK (Q i*F.1+h i):ℤ):ℝ)) / (qK K:ℝ)^A| ≤
        C/(A:ℝ)^4 := by
  obtain ⟨z,hz,H⟩ := prime_liouville_rows_sqrt_Fq (K:=K) L hL
  refine ⟨1,one_pos,?_⟩
  filter_upwards [H,absorb_polynomial (P:=4) hz,eventually_ge_atTop 1] with A ha hp hA B hB hband Q h hQ h0 hh hrow
  apply (ha B hB hband Q h hQ h0 hh hrow).trans
  apply (le_div_iff₀ (by positivity : 0 < (A:ℝ)^4)).mpr
  have hh' := hp.trans (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hz.le (Real.sqrt_nonneg (A:ℝ))]))
  linarith only [hh']

/-- Uniform multi-shift Liouville cancellation for two prime factors, with
the short-prime diagonal retained in the bound. -/
theorem shifted_semiprime_liouville_sqrt_Fq (k : ℕ) (hk : 0 < k) :
    ∃ z : ℝ, 0 < z ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B →
      B ≤ A/(40000*(Part37h.effectiveRows K (2*k)+1)) → ∀ h : Fin k → K[X],
      Function.Injective h → (∀ i, h i ≠ 0) → (∀ i, (h i).natDegree < B) →
      |(∑ p ∈ monicIrredFinsetK K A, ∑ q ∈ monicIrredFinsetK K B,
        ∏ i, (lambdaK (p*q+h i):ℝ)) / ((Iq K A:ℝ)*(Iq K B:ℝ))| ≤
        Real.sqrt (2*(A:ℝ)*(2*(B:ℝ)/(qK K:ℝ)^B+Real.exp (-z*Real.sqrt A))) := by
  classical
  obtain ⟨z,hz,H⟩ := prime_liouville_rows_sqrt_Fq (K:=K) (2*k) (by omega)
  refine ⟨z,hz,?_⟩
  filter_upwards [H,eventually_ge_atTop 1] with A ha hA B hB hband h hinj h0 hd
  have habsLam (z : K[X]) : |lambdaK z| ≤ 1 := by
    unfold lambdaK; split_ifs <;> simp
  apply Part37d.semiprime_shift_product_transfer hA hB _ (by rfl) h lambdaK habsLam (by positivity)
  intro q hq v hv hne
  obtain ⟨c,s,hc,hs,hin,hprod⟩ := semiprime_pair_products (n:=A) lambdaK q v h hne
  have hpr (i) : c i ∈ monicIrredFinsetK K B :=
    (hc i).elim (fun e => e ▸ hq) (fun e => e ▸ hv)
  have hs0 (i) : s i ≠ 0 := by obtain ⟨j,e⟩ := hs i; rw [e]; exact h0 j
  have hsdeg (i) : (s i).natDegree < B := by obtain ⟨j,e⟩ := hs i; rw [e]; exact hd j
  have hband' : B ≤ A/(4*(10000*(Part37h.effectiveRows K (2*k)+1))) := by
    rw [← Nat.mul_assoc]
    exact hband
  have hx := ha B hB hband' c s hpr hs0 hsdeg (hin hinj)
  simpa only [hprod,Int.cast_prod] using hx

theorem shifted_semiprime_liouville_linear_Fq (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B →
      B ≤ A/(40000*(Part37h.effectiveRows K (2*k)+1)) → ∀ h : Fin k → K[X],
      Function.Injective h → (∀ i, h i ≠ 0) → (∀ i, (h i).natDegree < B) →
      |(∑ p ∈ monicIrredFinsetK K A, ∑ q ∈ monicIrredFinsetK K B,
        ∏ i, (lambdaK (p*q+h i):ℝ)) / ((Iq K A:ℝ)*(Iq K B:ℝ))| ≤
        Real.sqrt (2*(A:ℝ)*(2*(B:ℝ)/(qK K:ℝ)^B+C/(A:ℝ)^4)) := by
  obtain ⟨z,hz,H⟩ := shifted_semiprime_liouville_sqrt_Fq (K:=K) k hk
  refine ⟨1,one_pos,?_⟩
  filter_upwards [H,absorb_polynomial (P:=4) hz,eventually_ge_atTop 1] with A ha hp hA B hB hband h hinj h0 hd
  apply (ha B hB hband h hinj h0 hd).trans
  apply Real.sqrt_le_sqrt
  have h' := hp.trans (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hz.le (Real.sqrt_nonneg (A:ℝ))]))
  have he : Real.exp (-z*Real.sqrt A) ≤ 1/(A:ℝ)^4 := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<(A:ℝ)^4)).mpr
    linarith only [h']
  gcongr

/-- Identities of full affine slots allow the shifts to move with the degrees.
Throughout the band from the three-logarithm threshold to a fixed positive
linear fraction the normalized Liouville correlation is at most `sqrt(C / A)`. -/
theorem shifted_semiprime_liouville_decay_Fq (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → A^3 ≤ (qK K)^B →
      B ≤ A/(40000*(Part37h.effectiveRows K (2*k)+1)) → ∀ h : Fin k → K[X],
      Function.Injective h → (∀ i, h i ≠ 0) → (∀ i, (h i).natDegree < B) →
      |(∑ p ∈ monicIrredFinsetK K A, ∑ q ∈ monicIrredFinsetK K B,
        ∏ i, (lambdaK (p*q+h i):ℝ)) / ((Iq K A:ℝ)*(Iq K B:ℝ))| ≤
        Real.sqrt (C/(A:ℝ)) := by
  obtain ⟨C,hC,H⟩ := shifted_semiprime_liouville_linear_Fq (K:=K) k hk
  refine ⟨4+2*C,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop 1] with A ha hA B hB hq hband h hinj h0 hd
  have hAr : 1 ≤ (A:ℝ) := by exact_mod_cast hA
  have hAP : 0 < (A:ℝ) := by linarith
  have hQ := qK_cast_pos (K:=K)
  have hp : (A:ℝ)^3 ≤ (qK K:ℝ)^B := by exact_mod_cast hq
  have hb : (B:ℝ) ≤ A := by exact_mod_cast hband.trans (Nat.div_le_self ..)
  have hshort : 2*(B:ℝ)/(qK K:ℝ)^B ≤ 2/(A:ℝ)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (A:ℝ)),hp]
  apply (ha B hB hband h hinj h0 hd).trans
  apply Real.sqrt_le_sqrt
  calc 2*(A:ℝ)*(2*(B:ℝ)/(qK K:ℝ)^B+C/(A:ℝ)^4) ≤
        2*(A:ℝ)*(2/(A:ℝ)^2+C/(A:ℝ)^4) := by gcongr
    _ ≤ (4+2*C)/(A:ℝ) := by
      field_simp
      nlinarith only [mul_nonneg hC.le
        (show 0 ≤ (A:ℝ)^2-1 by nlinarith only [hAr,sq_nonneg ((A:ℝ)-1)])]

end SuperPolyChar2.Part37i
