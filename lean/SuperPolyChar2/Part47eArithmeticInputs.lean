import SuperPolyChar2.Part47aProgressionReduction
import SuperPolyChar2.Part47cDirichletInput
import SuperPolyChar2.Part46fSignedReduction
import SuperPolyChar2.Part36b1bRarePairsAndDivisors

/-! # Single-progression analytic inputs and their finite sieve consequences

The fallback interface consists of an unweighted progression bound on one
monic degree layer and the ordinary prime polynomial theorem in one reduced
residue class. The deduction of the former from character estimates is not
assumed to have been formalized. Only the first input is used for the signed
divisor sums in this module; neither input is a sifted or shifted-prime sum.
-/

namespace SuperPolyChar2.Part47e

open Polynomial Finset Filter Char2Chowla.Part27a1
open Part36b1b Part46f Part47a
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

noncomputable def typeIRowCap (K : Type*) [Fintype K] (C : ℝ) (n : ℕ) : ℝ :=
  (qK K : ℝ) ^ ((n:ℝ)/2 + C*n*Real.log (Real.log n)/Real.log n)

/-- A bound for each single progression, for a fixed nonzero shift. Constants
may depend on the base field and the shift. Nonunit residues are included. -/
def SingleProgressionTypeI (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ h : K[X], h ≠ 0 → ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ m : K[X], m.Monic → 2*m.natDegree ≤ n →
    ∀ f : K[X] → ℤ, (f = muK ∨ f = lambdaK) →
      |(progressionSum n m h f : ℝ)| ≤ typeIRowCap K C n

/-- Number of units in the residue ring, counted using canonical representatives. -/
noncomputable def residueUnitCount (m : K[X]) : ℕ :=
  ((univ : Finset (degreeLT K m.natDegree)).filter (fun a => IsCoprime a.val m)).card

/-- An ordinary prime counting estimate for one reduced residue class. -/
def PrimePolynomialAP (K : Type*) [Field K] [Fintype K] : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 0<n → ∀ m a : K[X], m.Monic → m.natDegree ≤ n →
    IsCoprime a m →
      |(((monicIrredFinsetK K n).filter (fun p => m ∣ p-a)).card : ℝ) -
        (Iq K n : ℝ) / residueUnitCount m| ≤
          C*(m.natDegree+1)*(qK K : ℝ)^((n:ℝ)/2)/n

/-- Analytic consequences supplied explicitly when their derivations from
the spectral input remain external. Neither field asserts cancellation on
prime shifts. -/
structure Weil1948TypeIAndAP (K : Type*) [Field K] [Fintype K] : Prop where
  typeI : SingleProgressionTypeI K
  primeAP : PrimePolynomialAP K

private noncomputable def shiftLayer {n : ℕ} (h : K[X]) (hh : h.natDegree < n) :
    MonicDegK K n ≃ MonicDegK K n where
  toFun F := ⟨F.1+h, by
    have lt : h.degree < F.1.degree := degree_lt_degree (by rw [F.2.2]; exact hh)
    exact ⟨F.2.1.add_of_left lt,(natDegree_add_eq_left_of_degree_lt lt).trans F.2.2⟩⟩
  invFun F := ⟨F.1+ -h, by
    have lt : (-h).degree < F.1.degree := by
      rw [degree_neg]; exact degree_lt_degree (by rw [F.2.2]; exact hh)
    exact ⟨F.2.1.add_of_left lt,(natDegree_add_eq_left_of_degree_lt lt).trans F.2.2⟩⟩
  left_inv F := Subtype.ext (by change F.1+h+ -h=F.1; ring)
  right_inv F := Subtype.ext (by change F.1+ -h+h=F.1; ring)

/-- A divisibility row of the signed sieve is exactly an ordinary progression
of the translated argument. The average still ranges over *all* monic inputs. -/
theorem shifted_divisor_row (f : K[X] → ℤ) (m h : K[X]) {n : ℕ} (hh : h.natDegree < n) :
    (∑ F ∈ monics K n, if m ∣ F then f (F+h) else 0) = progressionSum n m h f := by
  classical
  let v (F : MonicDegK K n) := if m ∣ F.1-h then f F.1 else 0
  have e := (shiftLayer h hh).sum_comp v
  calc
    _ = ∑ F : MonicDegK K n, v ((shiftLayer h hh) F) := by
      rw [monics,Finset.sum_image (fun _ _ _ _ he => Subtype.ext he)]
      simp [v,shiftLayer]
    _ = ∑ F : MonicDegK K n, v F := e
    _ = _ := by
      unfold v progressionSum
      rw [←Finset.sum_filter]
      exact Finset.sum_subtype _ (p := fun F : MonicDegK K n => m ∣ F.1-h)
        (fun _ => by simp) (fun F : MonicDegK K n => f F.1)

/-- Number of monic moduli of degrees at most `D`, including the unit. -/
theorem small_moduli_count (D : ℕ) : ((monicDegLeFinsetK K D).card : ℝ) ≤ 2*(qK K:ℝ)^D := by
  have h : (monicDegLeFinsetK K D).card ≤ ∑ k ∈ range (D+1), qK K^k := by
    unfold monicDegLeFinsetK
    apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro k _
    rw [Finset.card_image_of_injective _ Subtype.val_injective,card_univ,card_monicDegK]
  have hq : 2 ≤ (qK K:ℝ) := by exact_mod_cast (Fintype.one_lt_card : 2 ≤ Fintype.card K)
  calc _ ≤ ∑ k ∈ range (D+1), (qK K:ℝ)^k := by exact_mod_cast h
       _ = ((qK K:ℝ)^(D+1)-1)/((qK K:ℝ)-1) := geom_sum_eq (by linarith) _
       _ ≤ _ := by
         apply (div_le_iff₀ (by linarith)).mpr
         rw [pow_succ]
         nlinarith [mul_nonneg (sub_nonneg.mpr hq) (pow_nonneg (by linarith : 0≤(qK K:ℝ)) D)]

omit [Fintype K] in
/-- `P*d ∣ F` is equivalent to the two divisibility tests in the marked
row. Repeated factors are retained when the marker also divides `d`. -/
theorem marked_dvd_iff {P d F : K[X]} (hp : P.Monic) :
    P*d ∣ F ↔ P ∣ F ∧ d ∣ F /ₘ P := by
  constructor
  · rintro ⟨u,rfl⟩
    rw [mul_assoc,Polynomial.mul_divByMonic_cancel_left _ hp]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  · rintro ⟨⟨u,rfl⟩,hu⟩
    rw [Polynomial.mul_divByMonic_cancel_left _ hp] at hu
    exact mul_dvd_mul_left P hu

variable {ι : Type*}

/-- A finite divisor sum. The index set may, for example, consist of subsets
of the small primes and `m i` may be their squarefree product. -/
noncomputable def divisorWeight (S : Finset ι) (m : ι → K[X]) (w : ι → ℝ) (F : K[X]) : ℝ :=
  ∑ i ∈ S, if m i ∣ F then w i else 0

theorem sum_divisor_weight (f : K[X] → ℤ) (h : K[X]) {n : ℕ} (hh : h.natDegree < n)
    (S : Finset ι) (m : ι → K[X]) (w : ι → ℝ) :
    (∑ F ∈ monics K n, divisorWeight S m w F * f (F+h)) =
      ∑ i ∈ S, w i * (progressionSum n (m i) h f : ℝ) := by
  classical
  simp_rw [divisorWeight,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [←shifted_divisor_row f (m i) h hh,Int.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F _
  by_cases hd : m i ∣ F <;> simp [hd]

/-- The joint divisor condition carries the correct multiplicities also for
the marked prime. No coprimality assumption between the two indices is used. -/
theorem sum_marked_divisor_weight (f : K[X] → ℤ) (h : K[X]) {n : ℕ} (hh : h.natDegree < n)
    (T : Finset K[X]) (hm : ∀ P ∈ T, P.Monic)
    (S : Finset ι) (m : ι → K[X]) (w : K[X] → ι → ℝ) :
    (∑ F ∈ monics K n, (∑ P ∈ T, if P ∣ F then divisorWeight S m (w P) (F /ₘ P) else 0) *
      f (F+h)) = ∑ P ∈ T, ∑ i ∈ S, w P i * (progressionSum n (P*m i) h f : ℝ) := by
  classical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro P hP
  rw [←sum_divisor_weight f h hh S (fun i => P*m i) (w P)]
  apply Finset.sum_congr rfl
  intro F _
  congr 1
  unfold divisorWeight
  by_cases hd : P ∣ F
  · simp only [marked_dvd_iff (hm P hP),hd,true_and,ite_true]
  · simp only [marked_dvd_iff (hm P hP),hd,false_and,ite_false,Finset.sum_const_zero]

theorem count_monic_indices {D : ℕ} (S : Finset ι) (m : ι → K[X])
    (hinj : Set.InjOn m S) (hm : ∀ i ∈ S, (m i).Monic ∧ (m i).natDegree ≤ D) :
    (S.card : ℝ) ≤ 2*(qK K:ℝ)^D := by
  classical
  have hsub : S.image m ⊆ monicDegLeFinsetK K D := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact mem_monicDegLeFinsetK.mpr (hm i hi)
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at h
  exact (by exact_mod_cast h : (S.card : ℝ) ≤ _).trans (small_moduli_count D)

/-- Absolute mass of the progression sums before assigning sieve signs. -/
theorem typeI_rows_absolute (f : K[X] → ℤ) (h : K[X]) {n D : ℕ}
    (S : Finset ι) (m : ι → K[X]) (hinj : Set.InjOn m S)
    (hm : ∀ i ∈ S, (m i).Monic ∧ (m i).natDegree ≤ D) {L : ℝ} (hL : 0 ≤ L)
    (hrow : ∀ M : K[X], M.Monic → M.natDegree ≤ D → |(progressionSum n M h f : ℝ)| ≤ L) :
    (∑ i ∈ S, |(progressionSum n (m i) h f : ℝ)|) ≤ 2*(qK K:ℝ)^D*L := by
  calc _ ≤ ∑ _i ∈ S, L := sum_le_sum (fun i hi => hrow _ (hm i hi).1 (hm i hi).2)
       _ = S.card*L := by simp [nsmul_eq_mul]
       _ ≤ _ := mul_le_mul_of_nonneg_right (count_monic_indices S m hinj hm) hL

theorem typeI_marked_rows_absolute (f : K[X] → ℤ) (h : K[X]) {n D y : ℕ}
    (T : Finset K[X]) (hT : ∀ P ∈ T, P.Monic ∧ P.natDegree ≤ y)
    (S : Finset ι) (m : ι → K[X]) (hinj : Set.InjOn m S)
    (hm : ∀ i ∈ S, (m i).Monic ∧ (m i).natDegree ≤ D) {L : ℝ} (hL : 0 ≤ L)
    (hrow : ∀ M : K[X], M.Monic → M.natDegree ≤ D+y → |(progressionSum n M h f : ℝ)| ≤ L) :
    (∑ P ∈ T, ∑ i ∈ S, |(progressionSum n (P*m i) h f : ℝ)|) ≤ 4*(qK K:ℝ)^(D+y)*L := by
  have each (P : K[X]) (hP : P ∈ T) :
      (∑ i ∈ S, |(progressionSum n (P*m i) h f : ℝ)|) ≤ 2*(qK K:ℝ)^D*L := by
    calc _ ≤ ∑ _i ∈ S, L := by
           apply sum_le_sum
           intro i hi
           apply hrow _ ((hT _ hP).1.mul (hm _ hi).1)
           rw [(hT _ hP).1.natDegree_mul (hm _ hi).1]
           have := (hT _ hP).2; have := (hm _ hi).2; omega
         _ = S.card*L := by simp [nsmul_eq_mul]
         _ ≤ _ := mul_le_mul_of_nonneg_right (count_monic_indices S m hinj hm) hL
  calc _ ≤ ∑ _P ∈ T, 2*(qK K:ℝ)^D*L := sum_le_sum each
       _ = T.card*(2*(qK K:ℝ)^D*L) := by simp [nsmul_eq_mul]
       _ ≤ (2*(qK K:ℝ)^y)*(2*(qK K:ℝ)^D*L) :=
         mul_le_mul_of_nonneg_right (count_monic_indices T id (Set.injOn_id _) hT) (by positivity)
       _ = _ := by rw [pow_add]; ring

end SuperPolyChar2.Part47e
