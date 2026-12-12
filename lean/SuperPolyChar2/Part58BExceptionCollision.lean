import SuperPolyChar2.Part58WallDefs
import SuperPolyChar2.Part58BExceptionDivisors
import SuperPolyChar2.Part58BExceptionWronskian

/-! # Part 58B: congruence collisions for the large-square exceptions -/

namespace SuperPolyChar2.Part58B.Collision
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part58 Part36b1b
open scoped Classical
noncomputable section

variable {α β ι : Type*}

private def bit (p : Prop) : ℝ := if p then 1 else 0

private theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by
  unfold bit
  split <;> norm_num

private theorem bit_sum (A : Finset α) (p : α → Prop) :
    (∑ x ∈ A, bit (p x)) = ((A.filter p).card : ℝ) := by
  unfold bit
  exact sum_boole p A

/-- Count ordered pairs of indices, so repeated polynomial values are retained. -/
def energy (D : R) (A : Finset α) (f : α → R) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ A, if D ∣ f x - f y then 1 else 0

def hits (D r : R) (A : Finset α) (B : Finset β) (f : α → R) (g : β → R) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, if D ∣ f x * g y - r then 1 else 0

theorem energy_nonneg (D : R) (A : Finset α) (f : α → R) : 0 ≤ energy D A f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => bit_nonneg _

/-- A partial matching of classes cannot create collisions. -/
private theorem class_energy (K : Finset ι) (A : Finset α)
    (p : ι → α → Prop) (rel : α → α → Prop)
    (hu : ∀ i j x, p i x → p j x → i = j)
    (hr : ∀ i x y, p i x → p i y → rel x y) :
    (∑ i ∈ K, (∑ x ∈ A, bit (p i x)) ^ 2) ≤
      ∑ x ∈ A, ∑ y ∈ A, bit (rel x y) := by
  simp only [sq, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  have he : ∀ i, bit (p i x) * bit (p i y) = bit (p i x ∧ p i y) := by
    intro i
    by_cases hx : p i x <;> simp [bit, hx]
  simp_rw [he]
  by_cases h : rel x y
  · rw [bit_sum, show bit (rel x y) = 1 from ite_eq_left h]
    rw [← Nat.cast_one (R := ℝ), Nat.cast_le]
    simp only [card_le_one, mem_filter]
    exact fun i hi j hj => hu i j x hi.2.1 hj.2.1
  · rw [sum_eq_zero, show bit (rel x y) = 0 from ite_eq_right h]
    intro i _
    exact ite_eq_right fun ht => h (hr i x y ht.1 ht.2)

private theorem weighted_hits {Q : Type*} [CommRing Q] (A : Finset α) (B : Finset β)
    (f : α → Q) (g : β → Q) {r : Q} (hr : IsUnit r) :
    (∑ x ∈ A, ∑ y ∈ B, bit (f x * g y = r)) ^ 2 ≤
      (∑ x ∈ A, ∑ z ∈ A, bit (f x = f z)) *
      (∑ y ∈ B, ∑ z ∈ B, bit (g y = g z)) := by
  let K := A.image f
  let F := fun i => ∑ x ∈ A, bit (f x = i)
  let G := fun i => ∑ y ∈ B, bit (i * g y = r)
  have hdecomp : (∑ x ∈ A, ∑ y ∈ B, bit (f x * g y = r)) = ∑ i ∈ K, F i * G i := by
    change (∑ x ∈ A, G (f x)) = _
    unfold F
    simp only [sum_mul]
    rw [sum_comm (s := K)]
    refine sum_congr rfl fun x hx => ?_
    have hm : f x ∈ K := mem_image_of_mem f hx
    simp [bit, ite_mul, hm]
  rw [hdecomp]
  refine (sum_mul_sq_le_sq_mul_sq K F G).trans (mul_le_mul ?_ ?_
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => bit_nonneg _))
  · exact class_energy K A (fun i x => f x = i) _
      (fun _ _ _ hi hj => hi.symm.trans hj) (fun _ _ _ hx hy => hx.trans hy.symm)
  · apply class_energy K B (fun i y => i * g y = r) _
    · intro i j y hi hj
      have hunit : IsUnit (g y) := isUnit_of_dvd_unit (hi ▸ dvd_mul_left (g y) i : g y ∣ r) hr
      exact hunit.mul_right_cancel (hi.trans hj.symm)
    · intro i x y hx hy
      have hunit : IsUnit i := isUnit_of_dvd_unit (hx ▸ dvd_mul_right i (g x) : i ∣ r) hr
      exact hunit.mul_left_cancel (hx.trans hy.symm)

/-- First Cauchy inequality in the residue ring, also for a composite modulus. -/
theorem hits_sq_le {D r : R} (hr : IsCoprime r D)
    (A : Finset α) (B : Finset β) (f : α → R) (g : β → R) :
    hits D r A B f g ^ 2 ≤ energy D A f * energy D B g := by
  let π := Ideal.Quotient.mk (Ideal.span {D})
  have hz : π D = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  have hu := hr.map π
  rw [hz, isCoprime_zero_right] at hu
  have he : ∀ x y, π x = π y ↔ D ∣ x - y := fun _ _ =>
    Ideal.Quotient.eq.trans Ideal.mem_span_singleton
  have hh := weighted_hits A B (π ∘ f) (π ∘ g) hu
  simp only [Function.comp_apply, ← map_mul, he, bit] at hh
  exact hh

/-- Exact (unnormalised) mean bound. Equal values cost the multiplicity bound;
distinct values are charged only to monic divisors of their difference. -/
theorem energy_sum_le (Ds : Finset R) (A : Finset α) (f : α → R) {N : ℕ} {M τ : ℝ}
    (hD : ∀ D ∈ Ds, D.Monic)
    (hd : ∀ x ∈ A, (f x).natDegree ≤ N)
    (hm : ∀ x ∈ A, ((A.filter (fun y => f x = f y)).card : ℝ) ≤ M)
    (ht : ∀ p : R, p ≠ 0 → p.natDegree ≤ N → ((monicDivisorsK p).card : ℝ) ≤ τ)
    (hτ : 0 ≤ τ) :
    (∑ D ∈ Ds, energy D A f) ≤ A.card * (Ds.card * M + A.card * τ) := by
  unfold energy
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const (s := A)]
  refine sum_le_sum fun x hx => ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ y ∈ A, ((Ds.card : ℝ) * bit (f x = f y) + τ) := by
      refine sum_le_sum fun y hy => ?_
      by_cases he : f x = f y
      · simpa [he, bit] using hτ
      · have hh := ht (f x - f y) (sub_ne_zero.mpr he)
          (natDegree_sub_le _ _ |>.trans (max_le (hd x hx) (hd y hy)))
        have hsub : (Ds.filter (fun D => D ∣ f x - f y)) ⊆ monicDivisorsK (f x - f y) := by
          intro D h
          obtain ⟨hmD, hv⟩ := mem_filter.mp h
          exact (mem_monicDivisorsK (sub_ne_zero.mpr he)).mpr ⟨hD D hmD, hv⟩
        rw [sum_boole, show bit (f x = f y) = 0 from ite_eq_right he, mul_zero, zero_add]
        exact le_trans (Nat.cast_le.mpr (card_le_card hsub)) hh
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, bit_sum, sum_const, nsmul_eq_mul]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg Ds.card)) le_rfl
      convert hm x hx using 2
      congr 1
      ext
      simp

/-- Second Cauchy inequality in the modulus. The right-hand side of the
congruence may depend arbitrarily on the modulus, subject to coprimality. -/
theorem hits_sum_le (Ds : Finset R) (r : R → R) (A : Finset α) (B : Finset β)
    (f : α → R) (g : β → R) (hr : ∀ D ∈ Ds, IsCoprime (r D) D) :
    (∑ D ∈ Ds, hits D (r D) A B f g) ≤
      Real.sqrt ((∑ D ∈ Ds, energy D A f) * ∑ D ∈ Ds, energy D B g) := by
  calc
    _ ≤ ∑ D ∈ Ds, Real.sqrt (energy D A f) * Real.sqrt (energy D B g) := by
      refine sum_le_sum fun D hD => ?_
      rw [← Real.sqrt_mul (energy_nonneg D A f)]
      exact Real.le_sqrt_of_sq_le (hits_sq_le (hr D hD) A B f g)
    _ ≤ _ := by
      apply Real.le_sqrt_of_sq_le
      simpa only [Real.sq_sqrt (energy_nonneg _ _ _)] using
        (sum_mul_sq_le_sq_mul_sq Ds (fun D => Real.sqrt (energy D A f))
          (fun D => Real.sqrt (energy D B g)))

/-- The exact algebra behind the large-square congruence. -/
theorem wronskian_congruence {a b c d h D M P W V : R} (hab : a * b + h = c * d)
    (hd : D ∣ d) (hM : D ∣ M) (hw : W ^ 2 = derivative (M * a))
    (hV : W = P ^ 2 * V) :
    D ∣ (P ^ 4 * b) * V ^ 2 - h * derivative M := by
  have he : (P ^ 4 * b) * V ^ 2 - h * derivative M =
      c * d * derivative M + M * derivative a * b := by
    rw [CharTwo.sub_eq_add, ← hab, show P ^ 4 * b * V ^ 2 = W ^ 2 * b by rw [hV]; ring,
      hw, derivative_mul]
    ring
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hM _) _)

theorem target_coprime {h D M : R} (hc : IsCoprime h D) (hD : D ∣ M)
    (hM : Squarefree M) : IsCoprime (h * derivative M) D := by
  have hs : IsCoprime M (derivative M) := PerfectField.separable_iff_squarefree.mpr hM
  exact hc.mul_left (hs.symm.of_isCoprime_of_dvd_right hD)

/-- The large-square left multiset, indexed by pairs (P,b). -/
def leftValue (x : R × R) : R := x.1 ^ 4 * x.2

theorem left_multiplicity (Ps Bs : Finset R)
    (hp : ∀ p ∈ Ps, p.Monic) (hb : ∀ b ∈ Bs, b ≠ 0)
    {x : R × R} (hx : x ∈ Ps ×ˢ Bs) :
    (((Ps ×ˢ Bs).filter fun y => leftValue x = leftValue y).card) ≤
      (monicDivisorsK (leftValue x)).card := by
  have hne : leftValue x ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (hp x.1 (mem_product.mp hx).1).ne_zero) (hb x.2 (mem_product.mp hx).2)
  apply card_le_card_of_injOn Prod.fst
  · intro y hy
    obtain ⟨hmem, he⟩ := mem_filter.mp hy
    refine (mem_monicDivisorsK hne).mpr ⟨hp _ (mem_product.mp hmem).1, ?_⟩
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 4 ≠ 0)) _
  · intro y hy z hz he
    obtain ⟨hmem, hf⟩ := mem_filter.mp hy
    have heq := hf.symm.trans (mem_filter.mp hz).2
    unfold leftValue at heq
    rw [← he] at heq
    exact Prod.ext he (mul_left_cancel₀
      (pow_ne_zero 4 (hp _ (mem_product.mp hmem).1).ne_zero) heq)

theorem right_multiplicity (Vs : Finset R) (V : R) :
    (Vs.filter fun W => V ^ 2 = W ^ 2).card ≤ 1 := by
  refine card_le_one.mpr fun a ha b hb => ?_
  have h := (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2
  simpa [sq_eq_sq_iff_eq_or_eq_neg, CharTwo.neg_eq] using h

/-- Exact joint estimate with all multiplicity losses exposed, before summing over
the square part and the (bounded) common factor with the fixed shift. -/
theorem large_square_bound (Ds Ps Bs Vs : Finset R) (h : R) (M : R → R)
    {N : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (ht : ∀ p : R, p ≠ 0 → p.natDegree ≤ N → ((monicDivisorsK p).card : ℝ) ≤ τ)
    (hD : ∀ D ∈ Ds, D.Monic ∧ IsCoprime h D ∧ D ∣ M D ∧ Squarefree (M D))
    (hp : ∀ p ∈ Ps, p.Monic) (hb : ∀ b ∈ Bs, b ≠ 0)
    (hL : ∀ x ∈ Ps ×ˢ Bs, (leftValue x).natDegree ≤ N)
    (hR : ∀ V ∈ Vs, (V ^ 2).natDegree ≤ N) :
    (∑ D ∈ Ds, hits D (h * derivative (M D)) (Ps ×ˢ Bs) Vs leftValue (fun V => V ^ 2)) ≤
      Real.sqrt (((Ps ×ˢ Bs).card * (Ds.card * τ + (Ps ×ˢ Bs).card * τ)) *
        (Vs.card * (Ds.card * (1 : ℝ) + Vs.card * τ))) := by
  refine (hits_sum_le Ds _ _ _ _ _ ?_).trans (Real.sqrt_le_sqrt ?_)
  · intro D hd
    obtain ⟨_, hc, hdM, hs⟩ := hD D hd
    exact target_coprime hc hdM hs
  · have hm : ∀ D ∈ Ds, D.Monic := fun D hd => (hD D hd).1
    refine mul_le_mul (energy_sum_le Ds _ _ hm hL ?_ ht hτ)
      (energy_sum_le Ds _ _ hm hR ?_ ht hτ)
      (sum_nonneg fun _ _ => energy_nonneg _ _ _) (by positivity)
    · intro x hx
      have hne : leftValue x ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (hp x.1 (mem_product.mp hx).1).ne_zero)
          (hb x.2 (mem_product.mp hx).2)
      exact (Nat.cast_le.mpr (left_multiplicity Ps Bs hp hb hx)).trans
        (ht _ hne (hL x hx))
    · intro V _
      exact_mod_cast right_multiplicity Vs V

open Part58BExceptionWronskian Filter

private theorem size_layer (A : Finset R) (m : ℕ) (hA : ∀ a ∈ A, a.Monic ∧ a.natDegree = m) :
    (A.card : ℝ) ≤ (2 : ℝ)^m := by
  have hs : A ⊆ layer (ZMod 2) true m := fun a ha => mem_top.mpr (hA a ha)
  have h := card_le_card hs
  simp only [card_layer, qK, ZMod.card] at h
  exact_mod_cast h

private theorem energy_cost {a d τ m : ℝ} {s J : ℕ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (ht : 1 ≤ τ) (hm : 0 ≤ m) (hmτ : m ≤ τ)
    (ha' : a ≤ 2 * 2 ^ s) (hd' : d ≤ 2 ^ J) :
    a * (d * m + a * τ) ≤ 6 * τ * 2 ^ (s + J + (s - J)) := by
  have hτ : 0 ≤ τ := le_trans zero_le_one ht
  have h1 : (2 : ℝ)^J ≤ 2^(J + (s-J)) := by
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ)^s ≤ 2^(J + (s-J)) := by
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 := ha'.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  calc
    _ ≤ 2 * 2 ^ s * (2 ^ (J + (s-J)) * τ + 2 * 2 ^ (J + (s-J)) * τ) := by
      exact mul_le_mul ha' (add_le_add (mul_le_mul (hd'.trans h1) hmτ hm (by positivity))
        (mul_le_mul_of_nonneg_right h3 hτ)) (by positivity) (by positivity)
    _ = _ := by rw [add_assoc s J, pow_add _ s]; ring

/-- Uniform binary exponent, with no divisor hypothesis. For s₁=i+ℓ and
s₂=k, each energy costs at most 6·2^(εn)·2^(s+J+(s-J)₊).
The square root keeps the two excess terms separate. -/
theorem large_square_exponent (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J ℓ i k : ℕ) (Ds Ps Bs Vs : Finset R) (h : R) (M : R → R),
    4 * ℓ + i ≤ C * n → 2 * k ≤ C * n →
    (∀ D ∈ Ds, D.Monic ∧ D.natDegree = J ∧ IsCoprime h D ∧ D ∣ M D ∧ Squarefree (M D)) →
    (∀ p ∈ Ps, p.Monic ∧ p.natDegree = ℓ) →
    (∀ b ∈ Bs, b.Monic ∧ b.natDegree = i) →
    (∀ V ∈ Vs, V.Monic ∧ V.natDegree ≤ k) →
    (∑ D ∈ Ds, hits D (h * derivative (M D)) (Ps ×ˢ Bs) Vs leftValue (fun V => V ^ 2)) ≤
      Real.sqrt ((6 * (2 : ℝ)^(ε * n) * 2 ^ (i + ℓ + J + (i + ℓ - J))) *
        (6 * (2 : ℝ)^(ε * n) * 2 ^ (k + J + (k - J)))) := by
  filter_upwards [Part58BExceptionDivisors.divisor_count_subexponential C hε] with n ht
  intro J ℓ i k Ds Ps Bs Vs h M hL hR hD hp hb hv
  have hτ : 1 ≤ (2 : ℝ) ^ (ε * n) := Real.one_le_rpow (by norm_num) (by positivity)
  have hτ' := zero_le_one.trans hτ
  have hd := size_layer Ds J (fun D hmem => ⟨(hD D hmem).1, (hD D hmem).2.1⟩)
  have hx : ((Ps ×ˢ Bs).card : ℝ) ≤ 2 * 2 ^ (i + ℓ) := by
    rw [card_product, Nat.cast_mul, add_comm i ℓ, pow_add]
    refine (mul_le_mul (size_layer Ps ℓ hp) (size_layer Bs i hb) (by positivity)
      (by positivity)).trans ?_
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hy : (Vs.card : ℝ) ≤ 2 * 2 ^ k := by
    have hs : Vs ⊆ monicDegLeFinsetK (ZMod 2) k :=
      fun V hV => mem_monicDegLeFinsetK.mpr (hv V hV)
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    simpa only [qK, ZMod.card, Nat.cast_ofNat] using Part47e.small_moduli_count (K := ZMod 2) k
  refine (large_square_bound Ds Ps Bs Vs h M hτ' ht
    (fun D hmem => ⟨(hD D hmem).1, (hD D hmem).2.2⟩)
    (fun p hmem => (hp p hmem).1) (fun b hmem => (hb b hmem).1.ne_zero) ?_ ?_).trans
    (Real.sqrt_le_sqrt (mul_le_mul
      (energy_cost (by positivity) (by positivity) hτ hτ' le_rfl hx hd)
      (energy_cost (by positivity) (by positivity) hτ zero_le_one hτ hy hd)
      (by positivity) (by positivity)))
  · intro x hmem
    obtain ⟨h1,h2⟩ := mem_product.mp hmem
    unfold leftValue
    apply natDegree_mul_le.trans
    rw [natDegree_pow, (hp _ h1).2, (hb _ h2).2]
    exact hL
  · intro V hmem
    rw [natDegree_pow]
    exact (Nat.mul_le_mul_left 2 (hv V hmem).2).trans hR

/-- Witness rows after eliminating c via d ∣ ab+h. The nonzero modulus d
makes this an exact elimination, not an additional multiplicity charge. -/
def rows (A : ℕ) (h d M : R) (x : R × R) (V : R) : Finset R :=
  (layer (ZMod 2) true A).filter fun a => W M a = x.1 ^ 2 * V ∧ d ∣ a * x.2 + h

theorem rows_iff {A : ℕ} {h d M a V : R} {x : R × R} (hd : d ≠ 0) :
    a ∈ rows A h d M x V ↔ a.Monic ∧ a.natDegree = A ∧ W M a = x.1 ^ 2 * V ∧
      ∃! c, a * x.2 + h = c * d := by
  rw [rows, mem_filter, Part58BExceptionWronskian.mem_top]
  constructor
  · rintro ⟨⟨ha, hA⟩, hW, c, hc⟩
    rw [mul_comm d c] at hc
    refine ⟨ha, hA, hW, c, hc, fun z hz => ?_⟩
    exact mul_right_cancel₀ hd (hz.symm.trans hc)
  · rintro ⟨ha, hA, hW, c, hc, _⟩
    exact ⟨⟨ha, hA⟩, hW, c, hc.trans (mul_comm _ _)⟩

theorem rows_bound (A : ℕ) (h : R) {d M D : R} (x : R × R) (V : R)
    (hd : D ∣ d) (hM : D ∣ M) (hs : Squarefree M) :
    ((rows A h d M x V).card : ℝ) ≤ 2 ^ (A - (A + M.natDegree) / 2) *
      (if D ∣ leftValue x * V ^ 2 - h * derivative M then 1 else 0) := by
  split
  · rw [mul_one]
    have hc := W_fibre_le hs A true (x.1 ^ 2 * V)
    simp only [qK, ZMod.card] at hc
    have hbound : (rows A h d M x V).card ≤ 2 ^ (A - (A + M.natDegree) / 2) := by
      refine le_trans (card_le_card ?_) hc
      intro a ha
      simp only [rows, mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.1⟩
    exact_mod_cast hbound
  · rename_i hnot
    have he : rows A h d M x V = ∅ := by
      refine eq_empty_of_forall_notMem fun a ha => ?_
      obtain ⟨_, hW, c, hc⟩ := mem_filter.mp ha
      exact hnot (wronskian_congruence (hc.trans (mul_comm _ _)) hd hM (W_sq M a) hW)
    simp [he]

/-- The exact row count inherits the two Cauchy estimates with a single
Wronskian fibre factor. No independence in D is required for d or M. -/
theorem rows_exponent (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J ℓ i k A m : ℕ) (Ds Ps Bs Vs : Finset R) (h : R) (d M : R → R),
    4 * ℓ + i ≤ C * n → 2 * k ≤ C * n →
    (∀ D ∈ Ds, D.Monic ∧ D.natDegree = J ∧ IsCoprime h D ∧ D ∣ M D ∧ Squarefree (M D)) →
    (∀ D ∈ Ds, D ∣ d D ∧ (M D).natDegree = m) →
    (∀ p ∈ Ps, p.Monic ∧ p.natDegree = ℓ) →
    (∀ b ∈ Bs, b.Monic ∧ b.natDegree = i) →
    (∀ V ∈ Vs, V.Monic ∧ V.natDegree ≤ k) →
    (∑ D ∈ Ds, ∑ x ∈ Ps ×ˢ Bs, ∑ V ∈ Vs, ((rows A h (d D) (M D) x V).card : ℝ)) ≤
      2 ^ (A - (A + m) / 2) *
      Real.sqrt ((6 * (2 : ℝ)^(ε * n) * 2 ^ (i + ℓ + J + (i + ℓ - J))) *
        (6 * (2 : ℝ)^(ε * n) * 2 ^ (k + J + (k - J)))) := by
  filter_upwards [large_square_exponent C hε] with n ht
  intro J ℓ i k A m Ds Ps Bs Vs h d M hL hR hD hd hp hb hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (ht J ℓ i k Ds Ps Bs Vs h M hL hR hD hp hb hv) (by positivity))
  simp only [hits, mul_sum]
  refine sum_le_sum fun D hmem => sum_le_sum fun x _ => sum_le_sum fun V _ => ?_
  obtain ⟨_, _, _, hdiv, hs⟩ := hD D hmem
  rw [← (hd D hmem).2]
  exact rows_bound A h x V (hd D hmem).1 hdiv hs

end
end SuperPolyChar2.Part58B.Collision
