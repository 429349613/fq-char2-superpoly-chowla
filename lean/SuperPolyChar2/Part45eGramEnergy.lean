import SuperPolyChar2.Part44vFieldWitness

/-! # Masked Gram energy of the centered single-prime witness -/

namespace SuperPolyChar2.Part45e

open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part39a Part44v
open scoped Classical

variable {X S : Type*} [Fintype X] [Fintype S]

/-- The squared norm bound is stated in coordinates and uses counting measure. -/
def TransposeEnergyBound (F : X → S → ℝ) (M : ℝ) : Prop :=
  ∀ v : X → ℝ, ∑ c, (∑ x, F x c * v x) ^ 2 ≤ M * ∑ x, (v x) ^ 2

/-- Dualize a counting-measure energy bound without nonempty assumptions. -/
theorem transpose_energy_dual (L : X → S → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hop : TransposeEnergyBound (fun b i => L i b) R) : TransposeEnergyBound L R := by
  classical
  intro v
  let y (b : S) := ∑ i, L i b * v i
  let z (i : X) := ∑ b, L i b * y b
  have he : ∑ b, (y b)^2 = ∑ i, v i * z i := by
    simp only [z, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    calc
      (y b)^2 = (∑ i, L i b * v i) * y b := by rw [pow_two]
      _ = _ := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset X) v z
  rw [←he] at cs
  have hsq := cs.trans (mul_le_mul_of_nonneg_left (hop y) (Finset.sum_nonneg fun i _ => sq_nonneg (v i)))
  change ∑ b, (y b)^2 ≤ _
  by_cases h : 0 < ∑ b, (y b)^2
  · apply le_of_mul_le_mul_right _ h
    nlinarith only [hsq]
  · exact (le_of_not_gt h).trans (mul_nonneg hR (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The absolute Gram row-sum criterion, in the orientation needed for the
slope factor of the centered witness matrix. -/
theorem transpose_energy_of_gram_rows (L : X → S → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hrow : ∀ a, ∑ b, |∑ i, L i a * L i b| ≤ R) : TransposeEnergyBound L R := by
  classical
  apply transpose_energy_dual L hR
  intro v
  let G (a b : S) := ∑ i, L i a * L i b
  have symmG (a b : S) : G a b = G b a := by simp only [G, mul_comm]
  have he : (∑ i, (∑ a, L i a * v a)^2) = ∑ a, ∑ b, G a b * (v a*v b) := by
    calc
      _ = ∑ i, ∑ a, ∑ b, (L i a*L i b)*(v a*v b) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
        simp only [G, Finset.sum_mul]
  have term (a b : S) :
      G a b * (v a*v b) ≤ |G a b| * ((v a)^2/2 + (v b)^2/2) := by
    calc
      _ ≤ |G a b * (v a*v b)| := le_abs_self _
      _ = |G a b| * (|v a| * |v b|) := by simp only [abs_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        nlinarith [sq_nonneg (|v a|-|v b|), sq_abs (v a), sq_abs (v b)]
  have leftTerm : ∑ a, ∑ b, |G a b| * ((v a)^2/2) ≤ R * (∑ a, (v a)^2) / 2 := by
    calc
      _ ≤ ∑ a, R * ((v a)^2/2) := by
        apply Finset.sum_le_sum
        intro a _
        rw [←Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hrow a) (by positivity)
      _ = _ := by rw [←Finset.mul_sum, ←Finset.sum_div, mul_div_assoc]
  have rightTerm : ∑ a, ∑ b, |G a b| * ((v b)^2/2) ≤ R * (∑ a, (v a)^2) / 2 := by
    rw [Finset.sum_comm]
    simpa only [symmG] using leftTerm
  rw [he]
  calc
    _ ≤ ∑ a, ∑ b, |G a b| * ((v a)^2/2 + (v b)^2/2) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => term a b
    _ ≤ _ := by simp_rw [mul_add, Finset.sum_add_distrib]; linarith

/-- Inserting a bounded row multiplier in the Gram matrix leaves the
operator-times-Frobenius bound unchanged. Apply the transpose to each column. -/
theorem masked_gram_energy (F : X → S → ℝ) (w : X → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hop : TransposeEnergyBound F M) (hw : ∀ x, |w x| ≤ 1) :
    ∑ b, ∑ c, (∑ x, F x c * (w x * F x b)) ^ 2 ≤ M * ∑ b, ∑ x, (F x b) ^ 2 := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  apply (hop fun x => w x * F x b).trans
  apply mul_le_mul_of_nonneg_left _ hM
  apply Finset.sum_le_sum
  intro x _
  rw [mul_pow]
  have hsq : (w x)^2 ≤ 1 := by
    have := abs_le.mp (hw x)
    nlinarith [mul_nonneg (by linarith [this.1] : 0 ≤ 1+w x)
      (by linarith [this.2] : 0 ≤ 1-w x)]
  simpa using mul_le_mul_of_nonneg_right hsq (sq_nonneg (F x b))

/-- Sparse nonnegative columns have small centered Frobenius mass. This is
the exact density gain before the loss from the operator norm. -/
theorem centered_column_energy (f : X → ℝ) {L p : ℝ}
    (hlo : ∀ x, 0 ≤ f x) (hhi : ∀ x, f x ≤ L)
    (hsum : ∑ x, f x = Fintype.card X * p) :
    ∑ x, (f x-p)^2 ≤ (Fintype.card X:ℝ)*p*(L-p) := by
  classical
  have hsecond : ∑ x, (f x)^2 ≤ L * ∑ x, f x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by
      simpa [pow_two] using mul_le_mul_of_nonneg_right (hhi x) (hlo x)
  simp_rw [show ∀ x, (f x-p)^2 = (f x)^2 - (2*p)*f x + p^2 from fun x => by ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum] at hsecond
  linarith

/-- The density factor applies uniformly to every row mask, including a
coset character. The right side retains one power of the density even for
an arbitrary finite family of columns and masks of mixed sign. -/
theorem sparse_masked_gram_energy (f : X → S → ℝ) (w : X → ℝ) {M L p : ℝ}
    (hM : 0 ≤ M) (hop : TransposeEnergyBound (fun x b => f x b - p) M)
    (hw : ∀ x, |w x| ≤ 1) (hlo : ∀ x b, 0 ≤ f x b) (hhi : ∀ x b, f x b ≤ L)
    (hsum : ∀ b, ∑ x, f x b = Fintype.card X * p) :
    ∑ b, ∑ c, (∑ x, (f x c-p) * (w x * (f x b-p))) ^ 2 ≤
      M * ((Fintype.card S:ℝ) * ((Fintype.card X:ℝ)*p*(L-p))) := by
  classical
  apply (masked_gram_energy (fun x b => f x b - p) w hM hop hw).trans
  apply mul_le_mul_of_nonneg_left _ hM
  calc
    _ ≤ ∑ _b : S, (Fintype.card X:ℝ)*p*(L-p) := Finset.sum_le_sum fun b _ =>
      centered_column_energy (fun x => f x b) (fun x => hlo x b) (fun x => hhi x b) (hsum b)
    _ = _ := by simp

/-- The transpose of a scaled factorization passes first through the
frequency matrix and then through the slope matrix. -/
theorem factored_transpose_energy {I : Type*} [Fintype I]
    (A : X → I → ℝ) (L : I → S → ℝ) {a l scale : ℝ}
    (hA : TransposeEnergyBound A a) (hL : TransposeEnergyBound L l) (hl : 0 ≤ l) :
    TransposeEnergyBound (fun x b => scale * ∑ i, A x i * L i b) (scale^2*l*a) := by
  classical
  intro v
  let y (i : I) := ∑ x, A x i * v x
  have hfactor (b : S) :
      ∑ x, (scale * ∑ i, A x i * L i b) * v x = scale * ∑ i, L i b * y i := by
    simp_rw [mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [y, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  simp_rw [hfactor, mul_pow]
  rw [← Finset.mul_sum]
  calc
    _ ≤ scale^2 * (l * ∑ i, (y i)^2) :=
      mul_le_mul_of_nonneg_left (hL y) (sq_nonneg _)
    _ ≤ scale^2 * (l * (a * ∑ x, (v x)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA v) hl) (sq_nonneg _)
    _ = _ := by ring

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance monics (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

/-- Specialization to the actual prime counts. The CRT mean and the height
bound supply the density factor; only the transpose norm remains as input. -/
theorem prime_witness_gram_energy {A B r t : ℕ} {π τ h : K[X]} {M : ℝ}
    (hπ : π ∈ monicIrredFinsetK K r) (hτ : τ ∈ monicIrredFinsetK K r) (hne : π ≠ τ)
    (hsep : 2*r < t) (hB : B < t) (hroom : r+2*t ≤ A+1) (hsize : A ≤ 4*t)
    (hh : (h.natDegree < A+B ∧ (A+r)%2=1) ∨ (h.Monic ∧ h.natDegree=A+B+1 ∧ (A+r)%2=0))
    (w : MonicDegK K A → ℝ) (hw : ∀ x, |w x| ≤ 1) (hM : 0 ≤ M)
    (hop : TransposeEnergyBound (fun (x : MonicDegK K A) (b : MonicDegK K B) =>
      primeWitness t π b.1 h (axisD π x.1) - primeDensity K t) M) :
    let f := fun (x : MonicDegK K A) (b : MonicDegK K B) => primeWitness t π b.1 h (axisD π x.1)
    let p := primeDensity K t
    ∑ b, ∑ c, (∑ x, (f x c-p) * (w x * (f x b-p))) ^ 2 ≤
      M * ((qK K:ℝ)^B * ((qK K:ℝ)^A * p * (4-p))) := by
  classical
  intro f p
  have key (x : MonicDegK K A) (b : MonicDegK K B) : 0 ≤ f x b ∧ f x b ≤ 4 :=
    actual_witness_le_four (mem_monicIrredFinsetK_iff.mp hπ).1
      (mem_monicIrredFinsetK_iff.mp hπ).2.2 (by omega) hsize hB.le (by omega) x b hh
  have mean (b : MonicDegK K B) : ∑ x, f x b = Fintype.card (MonicDegK K A) * p := by
    have hm := actual_witness_mean hπ hτ hne hsep hB hroom b (h:=h)
    change (∑ x, f x b) / (Fintype.card (MonicDegK K A):ℝ) = p at hm
    have hn : (0:ℝ) < Fintype.card (MonicDegK K A) := by
      rw [card_monicDegK, Nat.cast_pow]
      exact pow_pos (qK_cast_pos (K:=K)) A
    simpa [mul_comm] using (div_eq_iff hn.ne').mp hm
  simpa only [card_monicDegK, Nat.cast_pow] using
    sparse_masked_gram_energy f w hM hop hw (fun x b => (key x b).1) (fun x b => (key x b).2) mean

end SuperPolyChar2.Part45e
