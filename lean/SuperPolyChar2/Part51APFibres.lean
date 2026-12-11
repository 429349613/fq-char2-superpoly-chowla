import SuperPolyChar2.Part36b1bRarePairsAndDivisors
import SuperPolyChar2.Part51
import SuperPolyChar2.Part32c3CofactorSumClosure

/-! # Uniform coprime progression counts for the Frontier 10A Type I step -/

namespace SuperPolyChar2.Part51APFibres

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open Char2Chowla.Part29c1
open SuperPolyChar2.Part32c SuperPolyChar2.Part32a SuperPolyChar2.Part33a SuperPolyChar2.Part36b1a SuperPolyChar2.Part36b1b
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
/-- Divisibility by a coprime prime power has exactly the usual number of
solutions in the monic parameter box, independently of the modulus degree. -/
theorem card_monic_ap_prime_power {N k : ℕ} {H b P : K[X]} (hPm : P.Monic)
    (hPH : IsCoprime H P) (hk : k * P.natDegree ≤ N) :
    letI : Fintype (MonicDegK K N) := fintypeMonicDegK K N
    ((Finset.univ : Finset (MonicDegK K N)).filter (fun a => P ^ k ∣ H * a.1 + b)).card =
      qK K ^ (N - k * P.natDegree) := by
  have hdeg : (P ^ k).natDegree = k * P.natDegree := by rw [Polynomial.natDegree_pow]
  rw [← hdeg] at hk ⊢
  exact card_monicDegK_ap_dvd (hPm.pow k) (hPH.pow_right) hk

omit [CharP K 2] in
/-- Beyond the available degree, a coprime power has at most one solution. -/
theorem card_monic_ap_prime_power_le_one {N k : ℕ} {H b P : K[X]} (hPm : P.Monic)
    (hPH : IsCoprime H P) (hk : N < k * P.natDegree) :
    letI : Fintype (MonicDegK K N) := fintypeMonicDegK K N
    ((Finset.univ : Finset (MonicDegK K N)).filter (fun a => P ^ k ∣ H * a.1 + b)).card ≤ 1 := by
  have hdeg : (P ^ k).natDegree = k * P.natDegree := by rw [Polynomial.natDegree_pow]
  rw [← hdeg] at hk
  exact card_monicDegK_ap_dvd_le_one (hPm.pow k) (hPH.pow_right) hk.le

omit [Fintype K] [CharP K 2] in
/-- A prime dividing the fixed modulus cannot divide any value in a coprime
residue class. -/
theorem not_prime_dvd_coprime_ap {H b P a : K[X]} (hP : Irreducible P)
    (hPH : P ∣ H) (hHb : IsCoprime H b) : ¬ P ∣ H * a + b := by
  intro hd
  obtain ⟨u, v, huv⟩ := hHb
  have hb : P ∣ b := by
    rw [show b = (H * a + b) - H * a by ring]
    exact dvd_sub hd (dvd_mul_of_dvd_left hPH a)
  exact hP.not_isUnit (isUnit_of_dvd_one (huv ▸ dvd_add (dvd_mul_of_dvd_right hPH u) (dvd_mul_of_dvd_right hb v)))

noncomputable def cofactorWeight (A : K[X]) : ℝ := (qK K : ℝ) ^ (-(A.natDegree : ℤ))

private theorem cofactorWeight_nonneg (A : K[X]) : 0 ≤ cofactorWeight A :=
  (zpow_pos (qK_cast_pos (K := K)) _).le

private theorem cofactorWeight_mul {A B : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) :
    cofactorWeight (A * B) = cofactorWeight A * cofactorWeight B := by
  simp only [cofactorWeight, Polynomial.natDegree_mul hA hB, Nat.cast_add, neg_add_rev]
  rw [zpow_add₀ (qK_cast_pos (K := K)).ne', mul_comm]

theorem sum_all_cofactorWeight (U : ℕ) :
    ∑ A ∈ monicDegLeFinsetK K U, cofactorWeight A = (U : ℝ) + 1 := by
  have hpart : monicDegLeFinsetK K U = (Finset.range (U + 1)).biUnion (fun j =>
      letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
      (Finset.univ : Finset (MonicDegK K j)).image Subtype.val) := by
    ext f; simp only [mem_monicDegLeFinsetK, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hfm, hle⟩; exact ⟨f.natDegree, by omega, ⟨f, hfm, rfl⟩, rfl⟩
    · rintro ⟨j, hj, ⟨g, hgm, hgd⟩, rfl⟩; exact ⟨hgm, by dsimp only; omega⟩
  have hdisj : (Finset.range (U + 1) : Set ℕ).PairwiseDisjoint (fun j =>
      letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
      (Finset.univ : Finset (MonicDegK K j)).image Subtype.val) := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro f hi hj
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, _, hba⟩ := Finset.mem_image.mp hj
    exact hij (a.2.2.symm.trans ((congrArg Polynomial.natDegree hba).symm.trans b.2.2))
  rw [hpart, Finset.sum_biUnion hdisj]
  have hper (j : ℕ) :
      (∑ A ∈ (letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
        (Finset.univ : Finset (MonicDegK K j)).image Subtype.val), cofactorWeight A) = 1 := by
    let _ : Fintype (MonicDegK K j) := fintypeMonicDegK K j
    rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
    unfold cofactorWeight
    rw [Finset.sum_congr rfl (fun a _ => by rw [a.2.2]), Finset.sum_const, Finset.card_univ,
      card_monicDegK, nsmul_eq_mul, Nat.cast_pow, zpow_neg, zpow_natCast]
    exact mul_inv_cancel₀ (pow_ne_zero _ (qK_cast_pos (K := K)).ne')
  simp [hper]


omit [Fintype K] [CharP K 2] in
private theorem prime_dvd_product {P : K[X]} (hp : Prime P) (s : Finset K[X])
    (h : P ∣ ∏ x ∈ s, x) : ∃ x ∈ s, P ∣ x := by
  induction s using Finset.induction_on with
  | empty =>
    have h₁ : P ∣ 1 := by simpa using h
    exact False.elim (hp.not_isUnit (isUnit_of_dvd_one h₁))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_or_dvd h with h₁ | h₂
    · exact ⟨a, Finset.mem_insert_self _ _, h₁⟩
    · obtain ⟨b, hb, hPb⟩ := ih h₂
      exact ⟨b, Finset.mem_insert_of_mem hb, hPb⟩

omit [Fintype K] [CharP K 2] in
private theorem support_subset_product_monic {H : K[X]} (hH : H ≠ 0)
    {s : Finset K[X]} (hs : s ⊆ irredSuppK H) : (∏ p ∈ s, p).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _p hp => ((mem_irredSuppK_iff hH).mp (hs hp)).1)

omit [Fintype K] [CharP K 2] in
private theorem support_subset_product_dvd {H : K[X]} (hH : H ≠ 0)
    {s : Finset K[X]} (hs : s ⊆ irredSuppK H) : (∏ p ∈ s, p) ∣ H := by
  apply (prod_monic_primes_dvd_iff_K
    (fun p hp => ((mem_irredSuppK_iff hH).mp (hs hp)).1)
    (fun p hp => ((mem_irredSuppK_iff hH).mp (hs hp)).2.1.prime) H).mpr
  exact fun p hp => ((mem_irredSuppK_iff hH).mp (hs hp)).2.2

omit [Fintype K] [CharP K 2] in
private theorem prime_dvd_coprime_mul_subset_iff {H A P : K[X]} (hH : H ≠ 0)
    (hHA : IsCoprime H A) (hP : P ∈ irredSuppK H)
    {s : Finset K[X]} (hs : s ⊆ irredSuppK H) : P ∣ A * (∏ p ∈ s, p) ↔ P ∈ s := by
  have ⟨hPm, hPi, hPH⟩ := (mem_irredSuppK_iff hH).mp hP
  constructor
  · intro h
    rcases hPi.prime.dvd_or_dvd h with hPA | hPs
    · have hc : IsCoprime P A := by
        obtain ⟨c, hc⟩ := hPH
        obtain ⟨u, v, huv⟩ := hHA
        refine ⟨u * c, v, ?_⟩
        calc (u * c) * P + v * A = u * (P * c) + v * A := by ring
          _ = 1 := by simpa only [hc] using huv
      exact False.elim (hPi.not_isUnit (hc.isUnit_of_dvd hPA))
    · obtain ⟨p, hp, hPp⟩ := prime_dvd_product hPi.prime s hPs
      obtain ⟨hpm, hpi, _⟩ := (mem_irredSuppK_iff hH).mp (hs hp)
      exact (monic_prime_dvd_prime_eq hPm hpm hPi.prime hpi.prime hPp) ▸ hp
  · exact fun hp => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hp) _

/-- The short coprime cofactor mass cancels the composite-modulus factor in
the one-dimensional sieve. Multiply a coprime cofactor by a squarefree
product of primes of the modulus; unique factorization recovers the pair. -/
theorem fBadMod_mul_coprime_cofactorWeight_le {H : K[X]} (hH : H ≠ 0) (U : ℕ) :
    fBadModK H * (∑ A ∈ (monicDegLeFinsetK K U).filter (IsCoprime H), cofactorWeight A) ≤
      ((U + H.natDegree : ℕ) : ℝ) + 1 := by
  classical
  set C := (monicDegLeFinsetK K U).filter (IsCoprime H)
  set S := irredSuppK H
  set f := fun x : K[X] × Finset K[X] => x.1 * ∏ p ∈ x.2, p
  have hm (x : K[X] × Finset K[X]) (hx : x ∈ C ×ˢ S.powerset) :
      x.1.Monic ∧ (∏ p ∈ x.2, p).Monic := by
    obtain ⟨hc, hs⟩ := Finset.mem_product.mp hx
    exact ⟨(mem_monicDegLeFinsetK.mp (Finset.mem_filter.mp hc).1).1,
      support_subset_product_monic hH (Finset.mem_powerset.mp hs)⟩
  have hi : Set.InjOn f ↑(C ×ˢ S.powerset) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_product.mp (Finset.mem_coe.mp hx)
    have hy' := Finset.mem_product.mp (Finset.mem_coe.mp hy)
    have hxS := Finset.mem_powerset.mp hx'.2
    have hyS := Finset.mem_powerset.mp hy'.2
    have hxyS : x.2 = y.2 := by
      apply Finset.Subset.antisymm
      · intro p hp
        have h := (prime_dvd_coprime_mul_subset_iff hH (Finset.mem_filter.mp hx'.1).2 (hxS hp) hxS).mpr hp
        rw [show x.1 * (∏ p ∈ x.2, p) = y.1 * ∏ p ∈ y.2, p from hxy] at h
        exact (prime_dvd_coprime_mul_subset_iff hH (Finset.mem_filter.mp hy'.1).2 (hxS hp) hyS).mp h
      · intro p hp
        have h := (prime_dvd_coprime_mul_subset_iff hH (Finset.mem_filter.mp hy'.1).2 (hyS hp) hyS).mpr hp
        rw [← show x.1 * (∏ p ∈ x.2, p) = y.1 * ∏ p ∈ y.2, p from hxy] at h
        exact (prime_dvd_coprime_mul_subset_iff hH (Finset.mem_filter.mp hx'.1).2 (hyS hp) hxS).mp h
    apply Prod.ext _ hxyS
    change x.1 * (∏ p ∈ x.2, p) = y.1 * ∏ p ∈ y.2, p at hxy
    rw [hxyS] at hxy
    exact mul_right_cancel₀ (hm y (Finset.mem_coe.mp hy)).2.ne_zero hxy
  have ht : (C ×ˢ S.powerset).image f ⊆ monicDegLeFinsetK K (U + H.natDegree) := by
    intro g hg
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨ha, hb⟩ := hm x hx
    obtain ⟨hc, hs⟩ := Finset.mem_product.mp hx
    have hd := Polynomial.natDegree_le_of_dvd (support_subset_product_dvd hH (Finset.mem_powerset.mp hs)) hH
    apply mem_monicDegLeFinsetK.mpr
    refine ⟨ha.mul hb, ?_⟩
    change (x.1 * ∏ p ∈ x.2, p).natDegree ≤ _
    rw [Polynomial.natDegree_mul ha.ne_zero hb.ne_zero]
    exact Nat.add_le_add (mem_monicDegLeFinsetK.mp (Finset.mem_filter.mp hc).1).2 hd
  have hw {s : Finset K[X]} (hs : s ⊆ S) :
      cofactorWeight (∏ p ∈ s, p) = ∏ p ∈ s, cofactorWeight p := by
    unfold cofactorWeight
    have hd : (∏ p ∈ s, p).natDegree = ∑ p ∈ s, p.natDegree := by
      simpa only [id_eq] using
        Polynomial.natDegree_prod_of_monic s id (fun _p hp => ((mem_irredSuppK_iff hH).mp (hs hp)).1)
    rw [hd]
    simp only [Nat.cast_sum]
    rw [← Finset.sum_neg_distrib]
    clear hs hd
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha,
        zpow_add₀ (qK_cast_pos (K := K)).ne', ih]
  have hf : fBadModK H = ∑ s ∈ S.powerset, cofactorWeight (∏ p ∈ s, p) := by
    unfold fBadModK
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl (fun s hs => (hw (Finset.mem_powerset.mp hs)).symm)
  have hsum :
      ∑ x ∈ C ×ˢ S.powerset, cofactorWeight (f x) ≤
        ∑ A ∈ monicDegLeFinsetK K (U + H.natDegree), cofactorWeight A :=
    Finset.sum_le_sum_of_injOn f hi ht (fun _ _ => le_rfl)
      (fun A _ _ => cofactorWeight_nonneg A)
  have hh :
      ∑ x ∈ C ×ˢ S.powerset, cofactorWeight (f x) =
        fBadModK H * (∑ A ∈ C, cofactorWeight A) := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [hf, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    obtain ⟨hA, hB⟩ := hm (a, s) (Finset.mem_product.mpr ⟨ha, hs⟩)
    exact (cofactorWeight_mul hA.ne_zero hB.ne_zero).trans (mul_comm _ _)
  simpa only [hh, sum_all_cofactorWeight] using hsum

/-- Uniform high-prime AP density for a coprime residue class of any monic
modulus. The finite cofactor mass cancels the composite Selberg factor. -/
theorem density_apModQ_high_prime_le_uniform {m d_max : ℕ} (hm : 2 ≤ m) (hd : 2 * (d_max - m) ≤ m)
    {Q C : K[X]} (hQm : Q.Monic) (hcop : IsCoprime Q C) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun a => Q * a.1 + C ≠ 0 ∧ (Q * a.1 + C).natDegree ≤ d_max ∧
          ∃ P ∈ irredSuppK (Q * a.1 + C), m < P.natDegree)).card : ℝ) /
      (qK K : ℝ) ^ m ≤
      8 * ((d_max - m + Q.natDegree : ℕ) : ℝ) / (m : ℝ) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set BadA := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => Q * a.1 + C ≠ 0 ∧ (Q * a.1 + C).natDegree ≤ d_max ∧
      ∃ P ∈ irredSuppK (Q * a.1 + C), m < P.natDegree)
  by_cases hdm : d_max ≤ m
  · have hemp : BadA = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
      obtain ⟨hne, hle, P, hPm, hPgt⟩ := (Finset.mem_filter.mp ha).2
      have hPd := Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff hne).mp hPm).2.2 hne
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · push Not at hdm
    set Kdiff := d_max - m
    set CofSet : Finset K[X] := (Finset.range Kdiff).biUnion (fun u =>
      letI : Fintype (MonicDegK K u) := fintypeMonicDegK K u
      ((Finset.univ : Finset (MonicDegK K u)).image Subtype.val).filter (fun A => IsCoprime Q A))
    have hcov : BadA ⊆ CofSet.biUnion (fun A =>
        (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun a => A ∣ Q * a.1 + C ∧ Irreducible ((Q * a.1 + C) /ₘ A) ∧ m < ((Q * a.1 + C) /ₘ A).natDegree)) := by
      intro a ha
      obtain ⟨hne, hle, P, hPm, hPgt⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨hPmon, hPirr, hPdvd⟩ := (mem_irredSuppK_iff hne).mp hPm
      set B := (Q * a.1 + C) /ₘ P
      have hPB : P * B = Q * a.1 + C := by
        have h := Polynomial.modByMonic_add_div (Q * a.1 + C) P
        rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hPmon).mpr hPdvd, zero_add] at h
      have hBne : B ≠ 0 := fun h0 => hne (by rw [← hPB, h0, mul_zero])
      set c := B.leadingCoeff
      have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hBne
      set A := Polynomial.C c⁻¹ * B
      have hAm : A.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hc]
      have hAdeg : A.natDegree < Kdiff := by
        have hsum := congrArg Polynomial.natDegree hPB
        rw [Polynomial.natDegree_mul hPmon.ne_zero hBne] at hsum
        rw [Polynomial.natDegree_C_mul (inv_ne_zero hc)]; omega
      have hAdvd_eq : A * (Polynomial.C c * P) = Q * a.1 + C := by
        rw [← hPB]; dsimp only [A]
        calc Polynomial.C c⁻¹ * B * (Polynomial.C c * P)
            = (Polynomial.C c⁻¹ * Polynomial.C c) * (P * B) := by ring
          _ = P * B := by rw [← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      have hAdvd : A ∣ Q * a.1 + C := ⟨Polynomial.C c * P, hAdvd_eq.symm⟩
      have hcopQA : IsCoprime Q A := by
        obtain ⟨u0, v0, huv0⟩ := hcop; obtain ⟨t0, ht0⟩ := hAdvd
        exact ⟨u0 - v0 * a.1, v0 * t0, by linear_combination huv0 - v0 * ht0⟩
      have hquo : (Q * a.1 + C) /ₘ A = Polynomial.C c * P := by
        have h := Polynomial.modByMonic_add_div (Q * a.1 + C) A
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hAm).mpr hAdvd, zero_add] at h
        exact mul_left_cancel₀ hAm.ne_zero (h.trans hAdvd_eq.symm)
      have hqIrr : Irreducible ((Q * a.1 + C) /ₘ A) := by
        rw [hquo]
        have huC : IsUnit (Polynomial.C c) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
        exact (Associated.irreducible_iff (⟨huC.unit, by rw [IsUnit.unit_spec, mul_comm]⟩ : Associated P (Polynomial.C c * P))).mp hPirr
      have hqdeg : m < ((Q * a.1 + C) /ₘ A).natDegree := by
        rw [hquo, Polynomial.natDegree_C_mul hc]; exact hPgt
      let _ : Fintype (MonicDegK K A.natDegree) := fintypeMonicDegK K A.natDegree
      exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_biUnion.mpr ⟨A.natDegree, Finset.mem_range.mpr hAdeg,
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨A, hAm, rfl⟩, Finset.mem_univ _, rfl⟩, hcopQA⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, hAdvd, hqIrr, hqdeg⟩⟩
    have hper_A : ∀ u < Kdiff, ∀ A : K[X], A.Monic → A.natDegree = u → IsCoprime Q A →
        (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
            (fun a => A ∣ Q * a.1 + C ∧ Irreducible ((Q * a.1 + C) /ₘ A) ∧
              m < ((Q * a.1 + C) /ₘ A).natDegree)).card : ℝ) ≤
          8 * fBadModK (K := K) Q * (qK K : ℝ) ^ (m - u) / (m : ℝ) := fun u hu A hAm hAu hcopQA => by
      have hu_le : u ≤ m := by omega
      have ⟨u0, v0, huv0⟩ := hcopQA
      set r₀ : K[X] := (-(u0 * C)) %ₘ A
      have hr₀_mem : r₀ ∈ Polynomial.degreeLT K u := hAu ▸ modByMonic_mem_degreeLTK_33a hAm _
      have hr₀_sol : A ∣ Q * r₀ + C := by
        have h1 : A ∣ r₀ - (-(u0 * C)) := ⟨-(-(u0 * C) /ₘ A), by linear_combination Polynomial.modByMonic_add_div (-(u0 * C)) A⟩
        have h2 : A ∣ u0 * Q - 1 := ⟨-v0, by linear_combination huv0⟩
        rw [show Q * r₀ + C = Q * (r₀ - (-(u0 * C))) - (u0 * Q - 1) * C by ring]
        exact dvd_sub (dvd_mul_of_dvd_right h1 Q) (dvd_mul_of_dvd_left h2 C)
      set C' : K[X] := (Q * r₀ + C) /ₘ A
      have hAC' : A * C' = Q * r₀ + C := by
        have h := Polynomial.modByMonic_add_div (Q * r₀ + C) A
        rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hAm).mpr hr₀_sol, zero_add] at h
      let _ : Fintype (Polynomial.degreeLT K (m - u)) := fintypeDegreeLTK K (m - u)
      set z := (m - u) / 2
      have hrem : ∀ a : Polynomial.degreeLT K m, A ∣ Q * a.1 + C → a.1 %ₘ A = r₀ := fun a hAd => by
        have hd_ar : A ∣ a.1 - r₀ := hcopQA.symm.dvd_of_dvd_mul_left (by
          rw [show Q * (a.1 - r₀) = (Q * a.1 + C) - (Q * r₀ + C) by ring]; exact dvd_sub hAd hr₀_sol)
        have hsub : A ∣ a.1 %ₘ A - r₀ := by
          rw [show a.1 %ₘ A - r₀ = (a.1 %ₘ A - a.1) + (a.1 - r₀) by ring]
          exact dvd_add ⟨-(a.1 /ₘ A), by linear_combination Polynomial.modByMonic_add_div a.1 A⟩ hd_ar
        have hmem_sub : a.1 %ₘ A - r₀ ∈ Polynomial.degreeLT K A.natDegree :=
          sub_mem (modByMonic_mem_degreeLTK_33a hAm a.1) (hAu.symm ▸ hr₀_mem)
        by_contra hne
        have hlt := natDegree_lt_of_mem_degreeLTK hmem_sub (sub_ne_zero.mpr hne)
        have hle := Polynomial.natDegree_le_of_dvd hsub (sub_ne_zero.mpr hne)
        omega
      have hinj : ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun a => A ∣ Q * a.1 + C ∧ Irreducible ((Q * a.1 + C) /ₘ A) ∧
            m < ((Q * a.1 + C) /ₘ A).natDegree)).card ≤
          ((Finset.univ : Finset (Polynomial.degreeLT K (m - u))).filter
            (fun t => Irreducible (Q * t.1 + C') ∧ z < (Q * t.1 + C').natDegree)).card := by
        refine Finset.card_le_card_of_injOn (fun a => ⟨a.1 /ₘ A, hAu ▸ divByMonic_mem_degreeLTK_33a hAm a.2⟩) ?_ ?_
        · intro a ha
          obtain ⟨hAd, hIrr, hdeg⟩ := (Finset.mem_filter.mp ha).2
          have hquo_eq : (Q * a.1 + C) /ₘ A = Q * (a.1 /ₘ A) + C' := by
            have h1 := Polynomial.modByMonic_add_div (Q * a.1 + C) A
            rw [(Polynomial.modByMonic_eq_zero_iff_dvd hAm).mpr hAd, zero_add] at h1
            have hsplit := Polynomial.modByMonic_add_div a.1 A; rw [hrem a hAd] at hsplit
            exact mul_left_cancel₀ hAm.ne_zero (h1.trans (by
              calc Q * a.1 + C = Q * (r₀ + A * (a.1 /ₘ A)) + C := by rw [hsplit]
                _ = A * C' + A * (Q * (a.1 /ₘ A)) := by rw [hAC']; ring
                _ = _ := by ring))
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hquo_eq ▸ hIrr, by rw [← hquo_eq]; dsimp only [z]; omega⟩)
        · intro a₁ ha₁ a₂ ha₂ heq
          have hdiv_eq : a₁.1 /ₘ A = a₂.1 /ₘ A := congrArg Subtype.val heq
          exact Subtype.ext (by rw [← Polynomial.modByMonic_add_div a₁.1 A, ← Polynomial.modByMonic_add_div a₂.1 A,
            hrem a₁ (Finset.mem_filter.mp ha₁).2.1, hrem a₂ (Finset.mem_filter.mp ha₂).2.1, hdiv_eq])
      have hsel := selberg1_ap_irred_card_le_composite (K := K) (N := m - u) (z := z) (by dsimp only [z]; omega) hQm C'
      have hz_ge : (m : ℝ) ≤ 4 * ((z + 1 : ℕ) : ℝ) := by
        have : m ≤ 4 * (z + 1) := by dsimp only [z]; omega
        exact_mod_cast this
      have hFpos := fBadModK_pos (K := K) Q
      calc (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter _).card : ℝ)
          ≤ 2 * fBadModK (K := K) Q * (qK K : ℝ) ^ (m - u) / ((z + 1 : ℕ) : ℝ) := (Nat.cast_le.mpr hinj).trans hsel
        _ ≤ 8 * fBadModK (K := K) Q * (qK K : ℝ) ^ (m - u) / (m : ℝ) := by
            rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < ((z + 1 : ℕ) : ℝ)) hmpos]
            have hnn : 0 ≤ fBadModK (K := K) Q * (qK K : ℝ) ^ (m - u) := by positivity
            nlinarith
    have hnat : BadA.card ≤ ∑ A ∈ CofSet,
        ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun a => A ∣ Q * a.1 + C ∧ Irreducible ((Q * a.1 + C) /ₘ A) ∧ m < ((Q * a.1 + C) /ₘ A).natDegree)).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le

    have hCof : CofSet = (monicDegLeFinsetK K (Kdiff - 1)).filter (IsCoprime Q) := by
      ext A
      simp only [CofSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_image,
        Finset.mem_univ, true_and, mem_monicDegLeFinsetK]
      constructor
      · rintro ⟨u, hu, ⟨a, rfl⟩, hcop⟩
        exact ⟨⟨a.2.1, by rw [a.2.2]; omega⟩, hcop⟩
      · rintro ⟨⟨hAm, hAdeg⟩, hcop⟩
        exact ⟨A.natDegree, by dsimp only [Kdiff] at *; omega, ⟨⟨A, hAm, rfl⟩, rfl⟩, hcop⟩
    have hper (A : K[X]) (hA : A ∈ CofSet) :
        (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun a => A ∣ Q * a.1 + C ∧ Irreducible ((Q * a.1 + C) /ₘ A) ∧
            m < ((Q * a.1 + C) /ₘ A).natDegree)).card : ℝ) ≤
          (8 * (qK K : ℝ) ^ m / (m : ℝ)) * (fBadModK Q * cofactorWeight A) := by
      obtain ⟨u, hu, huA⟩ := Finset.mem_biUnion.mp hA
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp huA).1
      have hu' := Finset.mem_range.mp hu
      have hum : u ≤ m := by omega
      have heq : (qK K : ℝ) ^ (m - u) = (qK K : ℝ) ^ m * cofactorWeight a.1 := by
        rw [cofactorWeight, a.2.2, zpow_neg, zpow_natCast, ← div_eq_mul_inv, eq_div_iff
          (pow_ne_zero _ hqpos.ne'), ← pow_add, Nat.sub_add_cancel hum]
      refine (hper_A u hu' a.1 a.2.1 a.2.2 (Finset.mem_filter.mp huA).2).trans_eq ?_
      rw [heq]
      ring
    have hweighted : fBadModK Q * (∑ A ∈ CofSet, cofactorWeight A) ≤
        ((Kdiff + Q.natDegree : ℕ) : ℝ) := by
      rw [hCof]
      have h := fBadMod_mul_coprime_cofactorWeight_le hQm.ne_zero (Kdiff - 1)
      convert h using 1
      push_cast
      have hK : 1 ≤ Kdiff := by dsimp [Kdiff]; omega
      rw [Nat.cast_sub hK]
      norm_num
      ring
    have hc : (0 : ℝ) ≤ 8 * (qK K : ℝ) ^ m / (m : ℝ) := by positivity
    calc (BadA.card : ℝ) / (qK K : ℝ) ^ m
      ≤ (∑ A ∈ CofSet, (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun a => A ∣ Q * a.1 + C ∧ Irreducible ((Q * a.1 + C) /ₘ A) ∧
            m < ((Q * a.1 + C) /ₘ A).natDegree)).card : ℝ)) / (qK K : ℝ) ^ m :=
        div_le_div_of_nonneg_right (by exact_mod_cast hnat) (by positivity)
      _ ≤ (∑ A ∈ CofSet, (8 * (qK K : ℝ) ^ m / (m : ℝ)) *
          (fBadModK Q * cofactorWeight A)) / (qK K : ℝ) ^ m :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum hper) (by positivity)
      _ = ((8 * (qK K : ℝ) ^ m / (m : ℝ)) *
          (fBadModK Q * (∑ A ∈ CofSet, cofactorWeight A))) / (qK K : ℝ) ^ m := by
        simp only [Finset.mul_sum]
      _ ≤ ((8 * (qK K : ℝ) ^ m / (m : ℝ)) *
          ((Kdiff + Q.natDegree : ℕ) : ℝ)) / (qK K : ℝ) ^ m :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hweighted hc) (by positivity)
      _ = _ := by
        dsimp only [Kdiff]
        field_simp [hqpos.ne']

/-- Uniform combined AP top-band density, with no growing-modulus loss. -/
theorem density_apModQ_topBand_le_uniform {m aTop d_max : ℕ} (hm : 2 ≤ m)
    (ha : 1 ≤ aTop) (_ham : aTop ≤ m) (hd : 2 * (d_max - m) ≤ m)
    {Q C : K[X]} (hQm : Q.Monic) (hcop : IsCoprime Q C) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun a => Q * a.1 + C ≠ 0 ∧ (Q * a.1 + C).natDegree ≤ d_max ∧
          ∃ P ∈ irredSuppK (Q * a.1 + C), aTop ≤ P.natDegree ∧ P.natDegree ≤ d_max)).card : ℝ) /
      (qK K : ℝ) ^ m ≤
      ((m + 1 - aTop : ℕ) : ℝ) / (aTop : ℝ) + 8 * ((d_max - m + Q.natDegree : ℕ) : ℝ) / (m : ℝ) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  set S := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => Q * a.1 + C ≠ 0 ∧ (Q * a.1 + C).natDegree ≤ d_max ∧
      ∃ P ∈ irredSuppK (Q * a.1 + C), aTop ≤ P.natDegree ∧ P.natDegree ≤ d_max)
  set S1 := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => ∃ P ∈ irredSuppK (Q * a.1 + C), aTop ≤ P.natDegree ∧ P.natDegree ≤ m)
  set S2 := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => Q * a.1 + C ≠ 0 ∧ (Q * a.1 + C).natDegree ≤ d_max ∧
      ∃ P ∈ irredSuppK (Q * a.1 + C), m < P.natDegree)
  have hsub : S ⊆ S1 ∪ S2 := by
    intro a ha'; obtain ⟨hne, hle, P, hPm, hPa, _⟩ := (Finset.mem_filter.mp ha').2
    by_cases hPm_le : P.natDegree ≤ m
    · exact Finset.mem_union_left S2 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, P, hPm, hPa, hPm_le⟩)
    · exact Finset.mem_union_right S1 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne, hle, P, hPm, by omega⟩)
  have hcard : (S.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S1 S2)
  have h1 := density_apModQ_prime_band_le_coprime (m := m) ha le_rfl hcop
  have h2 := density_apModQ_high_prime_le_uniform (m := m) (d_max := d_max) hm hd hQm hcop
  calc (S.card : ℝ) / (qK K : ℝ) ^ m
      ≤ ((S1.card : ℝ) + (S2.card : ℝ)) / (qK K : ℝ) ^ m := div_le_div_of_nonneg_right hcard (by positivity)
    _ = (S1.card : ℝ) / (qK K : ℝ) ^ m + (S2.card : ℝ) / (qK K : ℝ) ^ m := add_div _ _ _
    _ ≤ _ := add_le_add h1 h2



omit [Fintype K] [CharP K 2] in
/-- The degree parameter in the coprime affine progression really is the sum
of the modulus degree and the free monic parameter degree. -/
theorem affine_monic_and_natDegree {H b a : K[X]} (hH : H.Monic) (ha : a.Monic)
    (hb : b.degree < (H.natDegree + a.natDegree : ℕ)) :
    (H * a + b).Monic ∧ (H * a + b).natDegree = H.natDegree + a.natDegree := by
  have hd : (H * a).degree = (H.natDegree + a.natDegree : ℕ) := by
    rw [Polynomial.degree_eq_natDegree ((hH.mul ha).ne_zero),
      Polynomial.natDegree_mul hH.ne_zero ha.ne_zero]
  have h := hd ▸ hb
  refine ⟨(hH.mul ha).add_of_left h, ?_⟩
  rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt h),
    Polynomial.natDegree_mul hH.ne_zero ha.ne_zero]


/-- The first moment in the reduced progression is bounded by one per prime
degree. This avoids the exponential-in-L loss of a crude smoothness bound. -/
theorem sum_smooth_squarefree_degree_monic_ap_le {m L : ℕ} (hL : L ≤ m)
    {H b : K[X]} (hHb : IsCoprime H b) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    (∑ a : MonicDegK K m, ((j0SmoothSqfK L (H * a.1 + b)).natDegree : ℝ)) ≤
      (L : ℝ) * (qK K : ℝ) ^ m := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let U := (smoothPrimesK K L).filter (fun P => ¬ P ∣ H)
  have hq := qK_cast_pos (K := K)
  have hdom (a : MonicDegK K m) :
      ((j0SmoothSqfK L (H * a.1 + b)).natDegree : ℝ) ≤
        ∑ P ∈ U, if P ∣ H * a.1 + b then (P.natDegree : ℝ) else 0 := by
    set F := H * a.1 + b
    set S := (irredSuppK (sqfreePartK F)).filter (fun P => P.natDegree ≤ L)
    have hsmon : ∀ p ∈ S, p.Monic :=
      fun _ hp => monic_of_mem_irredSuppK (Finset.mem_filter.mp hp).1
    have hSdeg : (j0SmoothSqfK L F).natDegree = ∑ P ∈ S, P.natDegree :=
      Polynomial.natDegree_prod_of_monic S _ hsmon
    rw [hSdeg, Nat.cast_sum, ← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro P hP
    have hsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hP).1).1
    have hFm : F ≠ 0 := fun he => by simp [he, irredSuppK] at hsf
    obtain ⟨hPm, hPi, hPF⟩ := (mem_irredSuppK_iff hFm).mp hsf
    have hPH : ¬ P ∣ H := fun hd => not_prime_dvd_coprime_ap hPi hd hHb hPF
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr
        ⟨mem_smoothPrimesK_iff.mpr ⟨hPm, hPi, (Finset.mem_filter.mp hP).2⟩, hPH⟩, hPF⟩
  have hper (P : K[X]) (hP : P ∈ U) :
      (∑ a : MonicDegK K m, if P ∣ H * a.1 + b then (P.natDegree : ℝ) else 0) =
        (P.natDegree : ℝ) * (qK K : ℝ) ^ (m - P.natDegree) := by
    obtain ⟨hPs, hPH⟩ := Finset.mem_filter.mp hP
    obtain ⟨hPm, hPi, hPd⟩ := mem_smoothPrimesK_iff.mp hPs
    have hc : IsCoprime H P := (hPi.coprime_iff_not_dvd.mpr hPH).symm
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_monicDegK_ap_dvd hPm hc (hPd.trans hL), Nat.cast_pow, mul_comm]
  have hpart : U = (Finset.Icc 1 L).biUnion (fun k =>
      (monicIrredFinsetK K k).filter (fun P => ¬ P ∣ H)) := by
    ext P
    simp only [U, Finset.mem_filter, mem_smoothPrimesK_iff, Finset.mem_biUnion,
      Finset.mem_Icc, mem_monicIrredFinsetK_iff]
    constructor
    · rintro ⟨⟨hm, hi, hdeg⟩, hneq⟩
      exact ⟨P.natDegree, ⟨by have := hi.natDegree_pos; omega, hdeg⟩,
        ⟨hm, hi, rfl⟩, hneq⟩
    · rintro ⟨k, ⟨_, hk⟩, ⟨hm, hi, hdeg⟩, hneq⟩
      exact ⟨⟨hm, hi, hdeg ▸ hk⟩, hneq⟩
  have hdisj : (Finset.Icc 1 L : Set ℕ).PairwiseDisjoint (fun k =>
      (monicIrredFinsetK K k).filter (fun P => ¬ P ∣ H)) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro P hPi hPj
    exact hij ((mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hPi).1).2.2.symm.trans
      (mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hPj).1).2.2)
  calc (∑ a : MonicDegK K m, ((j0SmoothSqfK L (H * a.1 + b)).natDegree : ℝ))
      ≤ ∑ a : MonicDegK K m, ∑ P ∈ U, if P ∣ H * a.1 + b then (P.natDegree : ℝ) else 0 :=
        Finset.sum_le_sum (fun a _ => hdom a)
    _ = ∑ P ∈ U, (P.natDegree : ℝ) * (qK K : ℝ) ^ (m - P.natDegree) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl hper
    _ ≤ ∑ k ∈ Finset.Icc 1 L, (qK K : ℝ) ^ m := by
      rw [hpart, Finset.sum_biUnion hdisj]
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hkm := (Finset.mem_Icc.mp hk).2.trans hL
      have hcard : (((monicIrredFinsetK K k).filter (fun P => ¬ P ∣ H)).card : ℝ) ≤
          (Iq K k : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hIq : (k : ℝ) * (Iq K k : ℝ) ≤ (qK K : ℝ) ^ k := by exact_mod_cast Iq_upper_bound hk1
      rw [Finset.sum_congr rfl (fun P hp => by
        rw [(mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hp).1).2.2]),
        Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ (Iq K k : ℝ) * ((k : ℝ) * (qK K : ℝ) ^ (m - k)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
       _ = ((k : ℝ) * (Iq K k : ℝ)) * (qK K : ℝ) ^ (m - k) := by ring
       _ ≤ (qK K : ℝ) ^ k * (qK K : ℝ) ^ (m - k) := mul_le_mul_of_nonneg_right hIq (by positivity)
       _ = (qK K : ℝ) ^ m := by rw [← pow_add, Nat.add_sub_of_le hkm]
    _ = _ := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp

/-- Uniform Markov tail for the smooth squarefree degree, valid at the
square-root-of-n times logarithm cutoff. -/
theorem prob_monic_ap_smooth_sqfree_markov {m L D₀ : ℕ} (hL : L ≤ m)
    {H b : K[X]} (hHb : IsCoprime H b) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    (((Finset.univ : Finset (MonicDegK K m)).filter
       (fun a => D₀ < (j0SmoothSqfK L (H * a.1 + b)).natDegree)).card : ℝ) /
       (qK K : ℝ)^m ≤ (L : ℝ) / (D₀ + 1 : ℕ) := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  set U := (Finset.univ : Finset (MonicDegK K m)).filter
    (fun a => D₀ < (j0SmoothSqfK L (H * a.1 + b)).natDegree)
  have hq : 0 < (qK K : ℝ) := qK_cast_pos
  have hp : 0 < ((D₀ + 1 : ℕ) : ℝ) := by positivity
  have hh :
      (U.card : ℝ) * ((D₀ + 1 : ℕ) : ℝ) ≤ (L : ℝ) * (qK K : ℝ) ^ m := by
    have h1 : (U.card : ℝ) * ((D₀ + 1 : ℕ) : ℝ) ≤
        ∑ a ∈ U, ((j0SmoothSqfK L (H * a.1 + b)).natDegree : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun a ha => by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_filter.mp ha).2)
    have h2 : (∑ a ∈ U, ((j0SmoothSqfK L (H * a.1 + b)).natDegree : ℝ)) ≤
        ∑ a : MonicDegK K m, ((j0SmoothSqfK L (H * a.1 + b)).natDegree : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) (fun _ _ _ => by positivity)
    exact h1.trans (h2.trans (sum_smooth_squarefree_degree_monic_ap_le hL hHb))
  change (U.card : ℝ) / (qK K : ℝ) ^ m ≤ (L : ℝ) / ((D₀ + 1 : ℕ) : ℝ)
  exact (div_le_div_iff₀ (pow_pos hq _) hp).mpr hh


omit [Fintype K] [CharP K 2] in
private theorem degreeLT_mul_on_box {Q V : K[X]} {v target : ℕ}
    (hV : V ∈ Polynomial.degreeLT K v) (hQt : Q.natDegree + v ≤ target) :
    Q * V ∈ Polynomial.degreeLT K target := by
  by_cases hQ : Q = 0
  · simp [hQ]
  by_cases hV₀ : V = 0
  · simp [hV₀]
  have hD := natDegree_lt_of_mem_degreeLTK hV hV₀
  rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree (mul_ne_zero hQ hV₀),
    Polynomial.natDegree_mul hQ hV₀]
  exact WithBot.coe_lt_coe.mpr (show Q.natDegree + V.natDegree < target by omega)

omit [CharP K 2] in
/-- Exact distribution of a coprime linear combination of two bounded
coordinates: every target in the full output box has the same fibre size.
This can be used before restoring the monic leading term and fixed gcd. -/
theorem card_coprime_pair_box {u v : ℕ} {P Q D : K[X]} (hPm : P.Monic)
    (hPQ : IsCoprime P Q) (hPv : P.natDegree ≤ v)
    (hwidth : Q.natDegree + v ≤ P.natDegree + u)
    (hD : D ∈ Polynomial.degreeLT K (P.natDegree + u)) :
    letI : Fintype (Polynomial.degreeLT K u) := fintypeDegreeLTK K u
    letI : Fintype (Polynomial.degreeLT K v) := fintypeDegreeLTK K v
    ((Finset.univ : Finset (Polynomial.degreeLT K u × Polynomial.degreeLT K v)).filter
      (fun xy => P * xy.1.1 + Q * xy.2.1 = D)).card = qK K ^ (v - P.natDegree) := by
  let _ : Fintype (Polynomial.degreeLT K u) := fintypeDegreeLTK K u
  let _ : Fintype (Polynomial.degreeLT K v) := fintypeDegreeLTK K v
  rw [← card_degreeLTK_ap_dvd (N := v) (Q := Q) (C := -D) hPm hPQ.symm hPv]
  refine Finset.card_bij (fun xy _ => xy.2) ?_ ?_ ?_
  · intro xy hxy
    have he := (Finset.mem_filter.mp hxy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, -xy.1.1, ?_⟩
    linear_combination he
  · intro xy hxy z hz hy
    apply Prod.ext _ hy
    apply Subtype.ext
    apply mul_left_cancel₀ hPm.ne_zero
    have he₁ := (Finset.mem_filter.mp hxy).2
    have he₂ := (Finset.mem_filter.mp hz).2
    rw [hy] at he₁
    exact add_right_cancel (he₁.trans he₂.symm)
  · intro y hy
    have hdiv : P ∣ D - Q * y.1 := by
      obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hy).2
      exact ⟨-c, by linear_combination -hc⟩
    let x := (D - Q * y.1) /ₘ P
    have hx : x ∈ Polynomial.degreeLT K u := by
      have h₁ := divByMonic_mem_degreeLTK_33a hPm
        (sub_mem hD (degreeLT_mul_on_box y.2 hwidth))
      simpa only [Nat.add_sub_cancel_left] using h₁
    have hEq := Polynomial.modByMonic_add_div (D - Q * y.1) P
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hdiv, zero_add] at hEq
    refine ⟨(⟨x, hx⟩, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    change P * x + Q * y.1 = D
    dsimp only [x]
    linear_combination hEq

omit [Fintype K] [CharP K 2] in
/-- When all factors are below the smoothness cutoff, the simple factors
and the squarefull part account for the entire degree. -/
theorem natDegree_eq_smooth_sqfree_add_sqfull {D : K[X]} (hDm : D.Monic) {L : ℕ}
    (hsmall : ∀ P ∈ irredSuppK D, P.natDegree ≤ L) :
    D.natDegree = (j0SmoothSqfK L D).natDegree + (sqfullPartK D).natDegree := by
  have hf : ((irredSuppK (sqfreePartK D)).filter (fun P => P.natDegree ≤ L)) =
      (irredSuppK D).filter (fun P => multK D P = 1) := by
    ext P
    simp only [Finset.mem_filter, mem_irredSuppK_sqfreePartK]
    constructor
    · exact And.left
    · intro h
      exact ⟨h, hsmall P h.1⟩
  have he : j0SmoothSqfK L D = sqfreePartK D := by
    unfold j0SmoothSqfK sqfreePartK
    exact congrArg (fun S : Finset K[X] => ∏ P ∈ S, P) hf
  rw [he, ← Polynomial.natDegree_mul (sqfreePartK_monic D).ne_zero (sqfullPartK_monic D).ne_zero,
    ← monic_eq_sqfreePartK_mul_sqfullPartK hDm]


omit [CharP K 2] in
/-- The exact box law does not require the coefficient picked for division
to be monic; normalization by its leading coefficient changes neither the
fibres nor the degree. -/
theorem card_coprime_pair_box_nonzero {u v : ℕ} {P Q D : K[X]} (hp : P ≠ 0)
    (hPQ : IsCoprime P Q) (hPv : P.natDegree ≤ v)
    (hwidth : Q.natDegree + v ≤ P.natDegree + u)
    (hD : D ∈ Polynomial.degreeLT K (P.natDegree + u)) :
    letI : Fintype (Polynomial.degreeLT K u) := fintypeDegreeLTK K u
    letI : Fintype (Polynomial.degreeLT K v) := fintypeDegreeLTK K v
    ((Finset.univ : Finset (Polynomial.degreeLT K u × Polynomial.degreeLT K v)).filter
      (fun xy => P * xy.1.1 + Q * xy.2.1 = D)).card = qK K ^ (v - P.natDegree) := by
  let _ : Fintype (Polynomial.degreeLT K u) := fintypeDegreeLTK K u
  let _ : Fintype (Polynomial.degreeLT K v) := fintypeDegreeLTK K v
  let c := P.leadingCoeff
  let t : K[X] := Polynomial.C c⁻¹
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have ht : t ≠ 0 := by simpa [t] using inv_ne_zero hc
  have hdeg (a : K[X]) : (t*a).natDegree = a.natDegree :=
    Polynomial.natDegree_C_mul (inv_ne_zero hc)
  have hm : (t * P).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, show t.leadingCoeff = c⁻¹ from
      Polynomial.leadingCoeff_C _, show P.leadingCoeff = c from rfl, inv_mul_cancel₀ hc]
  have hPQ' : IsCoprime (t*P) (t*Q) := by
    obtain ⟨a,b,hab⟩ := hPQ
    refine ⟨Polynomial.C c * a, Polynomial.C c * b, ?_⟩
    calc (Polynomial.C c * a) * (t * P) + (Polynomial.C c * b) * (t * Q) =
        (Polynomial.C c * t) * (a * P + b * Q) := by ring
      _ = 1 := by rw [hab]; simp [t, ← Polynomial.C_mul, hc]
  have hlD : t*D ∈ Polynomial.degreeLT K ((t*P).natDegree + u) := by
    by_cases h0 : D = 0
    · simp [h0]
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree (mul_ne_zero ht h0), hdeg, hdeg]
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree h0] at hD
    exact hD
  have h' := card_coprime_pair_box (K := K) (u := u) (v := v) (D := t*D) hm hPQ'
    (by simpa only [hdeg] using hPv) (by simpa only [hdeg] using hwidth) hlD
  have he :
      ((Finset.univ : Finset (Polynomial.degreeLT K u × Polynomial.degreeLT K v)).filter
        (fun xy => P * xy.1.1 + Q * xy.2.1 = D)) =
      Finset.univ.filter (fun xy : Polynomial.degreeLT K u × Polynomial.degreeLT K v =>
        (t*P) * xy.1.1 + (t*Q) * xy.2.1 = t*D) := by
    ext xy
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [show t * P * xy.1.1 + t * Q * xy.2.1 = t*(P*xy.1.1+Q*xy.2.1) by ring]
    exact ⟨fun h => congrArg (t*·) h, fun h => mul_left_cancel₀ ht h⟩
  rw [he]
  simpa only [hdeg] using h'


omit [Fintype K] [CharP K 2] in
/-- Remove the normalized gcd from a residue and its monic modulus. -/
theorem exists_monic_reduced_residue {c b : K[X]} (hcm : c.Monic) :
    ∃ g c' b' : K[X], g = monicizeNonzeroK (EuclideanDomain.gcd c b) ∧
      g.Monic ∧ c'.Monic ∧ c = g * c' ∧ b = g * b' ∧ IsCoprime c' b' := by
  set g0 := EuclideanDomain.gcd c b
  have hg0_ne : g0 ≠ 0 := fun h0 => hcm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  set g := monicizeNonzeroK g0
  have hgm : g.Monic := monicizeNonzeroK_monic g0
  have hg_assoc : Associated g g0 := by
    dsimp only [g]; unfold monicizeNonzeroK; rw [ite_eq_right hg0_ne]
    obtain ⟨u, hu⟩ := Polynomial.isUnit_C.mpr
      (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hg0_ne))
    exact ⟨u, by
      rw [hu]; change Polynomial.C g0.leadingCoeff⁻¹ * g0 * Polynomial.C g0.leadingCoeff = g0
      rw [mul_comm _ g0, mul_assoc, ← map_mul,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0_ne), map_one, mul_one]⟩
  have hgc : g ∣ c := dvd_trans hg_assoc.dvd (EuclideanDomain.gcd_dvd_left c b)
  have hgb : g ∣ b := dvd_trans hg_assoc.dvd (EuclideanDomain.gcd_dvd_right c b)
  set c' := c /ₘ g
  set b' := b /ₘ g
  have hc_eq : g * c' = c := by
    have h1 := Polynomial.modByMonic_add_div c g
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hgm).mpr hgc, zero_add] at h1
  have hb_eq : g * b' = b := by
    have h1 := Polynomial.modByMonic_add_div b g
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hgm).mpr hgb, zero_add] at h1
  have hc'm : c'.Monic := by
    have hl := congrArg Polynomial.leadingCoeff hc_eq
    rw [Polynomial.leadingCoeff_mul, hgm.leadingCoeff, one_mul, hcm.leadingCoeff] at hl; exact hl
  have hcop : IsCoprime c' b' := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab c b
    obtain ⟨u, hu⟩ := hg_assoc
    set uinv : K[X] := ((u⁻¹ : K[X]ˣ) : K[X])
    have hu_inv : (u : K[X]) * uinv = 1 := by
      change ((u * u⁻¹ : K[X]ˣ) : K[X]) = 1; simp
    have hmul : g * (c' * EuclideanDomain.gcdA c b * uinv + b' * EuclideanDomain.gcdB c b * uinv) = g := by
      calc g * (c' * EuclideanDomain.gcdA c b * uinv + b' * EuclideanDomain.gcdB c b * uinv)
          = (g * c' * EuclideanDomain.gcdA c b + g * b' * EuclideanDomain.gcdB c b) * uinv := by ring
        _ = (c * EuclideanDomain.gcdA c b + b * EuclideanDomain.gcdB c b) * uinv := by rw [hc_eq, hb_eq]
        _ = g0 * uinv := by rw [← hbez]
        _ = g * ((u : K[X]) * uinv) := by rw [← hu]; ring
        _ = g := by rw [hu_inv, mul_one]
    refine ⟨EuclideanDomain.gcdA c b * uinv, EuclideanDomain.gcdB c b * uinv, ?_⟩
    apply mul_left_cancel₀ hgm.ne_zero
    rw [mul_one]; linear_combination hmul
  exact ⟨g, c', b', rfl, hgm, hc'm, hc_eq.symm, hb_eq.symm, hcop⟩

/-- The exact reduced Type I odd coordinate after (A) has been multiplied
by an arbitrary (M), with its square part extracted as (S^2). -/
theorem exists_typeI_reduced_odd_progression {r : ℕ} {A M S Q B : K[X]}
    (c : Fin r → K[X]) (hS : S.Monic) (hA : A * M = S ^ 2 * Q) :
    ∃ g H b : K[X],
      g = monicizeNonzeroK (EuclideanDomain.gcd S (split1K B)) ∧
      g.Monic ∧ H.Monic ∧ S = g * H ∧ split1K B = g * b ∧ IsCoprime H b ∧
      g.natDegree + H.natDegree = S.natDegree ∧
      ∀ F : K[X],
        split1K (Part51.linearized 1 (A * M) B c F) =
          g * (H * split1K (Q * F) + b) := by
  obtain ⟨g, H, b, hg, hgm, hHm, hSH, hB, hc⟩ := exists_monic_reduced_residue (b := split1K B) hS
  refine ⟨g, H, b, hg, hgm, hHm, hSH, hB, hc, ?_, ?_⟩
  · conv_rhs => rw [hSH, Polynomial.natDegree_mul hgm.ne_zero hHm.ne_zero]
  · intro F
    rw [hA, hSH]
    simpa only [Part51.odd_linearized] using Part51.odd_typeI_fixed_factor g H b Q B F hB

noncomputable local instance apMonicBoxFintype (n : ℕ) : Fintype (MonicDegK K n) :=
  fintypeMonicDegK K n

noncomputable local instance apDegreeBoxFintype (n : ℕ) : Fintype (degreeLT K n) :=
  fintypeDegreeLTK K n

/-- Transport an even-degree monic input fibre to the two homogeneous
boxes with the exact shift from its even monic coordinate. -/
theorem card_even_input_odd_coordinate_box (m : ℕ) (Q D : K[X]) :
    Fintype.card {F : MonicDegK K (2 * m) // split1K (Q * F.1) = D} =
      ((Finset.univ : Finset (Polynomial.degreeLT K m × Polynomial.degreeLT K m)).filter
        (fun xy => split1K Q * xy.1.1 + split0K Q * xy.2.1 = D - split1K Q * X ^ m)).card := by
  let e₀ := frobSplitEquivEvenK (K := K) m
  let e₁ := degreeLTEquivMonicDegK K m
  let e := e₀.trans (Equiv.prodCongr e₁.symm (Equiv.refl _))
  let a := e.subtypeEquiv
    (p := fun F => split1K (Q * F.1) = D)
    (q := fun p => split1K Q * p.1.1 + split0K Q * p.2.1 = D - split1K Q * X ^ m)
    (fun F => by
      have h₀ : split0K F.1 = X ^ m + (e F).1.1 :=
        (congrArg Subtype.val (e₁.apply_symm_apply (e₀ F).1)).symm
      have h₁ : split1K F.1 = (e F).2.1 := rfl
      have ho : split1K (Q * F.1) =
          split0K Q * split1K F.1 + split1K Q * split0K F.1 := by
        simpa only [add_zero, split1K_zero] using Part51.odd_product_add Q 0 F.1
      rw [ho, h₀, h₁]
      constructor <;> intro h <;> linear_combination h)
  exact (Fintype.card_congr a).trans (Fintype.card_subtype _)

/-- Transport an odd-degree monic input fibre to the two homogeneous
boxes with the exact shift from its odd monic coordinate. -/
theorem card_odd_input_odd_coordinate_box (m : ℕ) (Q D : K[X]) :
    Fintype.card {F : MonicDegK K (2 * m + 1) // split1K (Q * F.1) = D} =
      ((Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K m)).filter
        (fun xy => split1K Q * xy.1.1 + split0K Q * xy.2.1 = D - split0K Q * X ^ m)).card := by
  let e₀ := frobSplitEquivOddK (K := K) m
  let e₁ := degreeLTEquivMonicDegK K m
  let e := e₀.trans (Equiv.prodCongr (Equiv.refl _) e₁.symm)
  let a := e.subtypeEquiv
    (p := fun F => split1K (Q * F.1) = D)
    (q := fun p => split1K Q * p.1.1 + split0K Q * p.2.1 = D - split0K Q * X ^ m)
    (fun F => by
      have h₀ : split0K F.1 = (e F).1.1 := rfl
      have h₁ : split1K F.1 = X ^ m + (e F).2.1 :=
        (congrArg Subtype.val (e₁.apply_symm_apply (e₀ F).2)).symm
      have ho : split1K (Q * F.1) =
          split0K Q * split1K F.1 + split1K Q * split0K F.1 := by
        simpa only [add_zero, split1K_zero] using Part51.odd_product_add Q 0 F.1
      rw [ho, h₀, h₁]
      constructor <;> intro h <;> linear_combination h)
  exact (Fintype.card_congr a).trans (Fintype.card_subtype _)


/-- The same smooth first-moment tail on the homogeneous parameter box,
after shifting the constant term by the monic leading term. -/
theorem density_ap_smooth_sqfree_markov {m L D₀ : ℕ} (hL : L ≤ m)
    {H C : K[X]} (hHC : IsCoprime H C) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
       (fun a => D₀ < (j0SmoothSqfK L (H * a.1 + C)).natDegree)).card : ℝ) /
       (qK K : ℝ)^m ≤ (L : ℝ) / (D₀ + 1 : ℕ) := by
  let b := C - H * X ^ m
  have hb : IsCoprime H b := by
    obtain ⟨u, v, h⟩ := hHC
    refine ⟨u + v * X ^ m, v, ?_⟩
    dsimp only [b]
    linear_combination h
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let e := degreeLTEquivMonicDegK K m
  have hs (a : MonicDegK K m) : H * (e.symm a).1 + C = H * a.1 + b := by
    have hv : a.1 = X ^ m + (e.symm a).1 :=
       (congrArg Subtype.val (e.apply_symm_apply a)).symm
    rw [hv]
    dsimp only [b]
    ring
  have hc :
      ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun a => D₀ < (j0SmoothSqfK L (H * a.1 + C)).natDegree)).card =
      ((Finset.univ : Finset (MonicDegK K m)).filter
        (fun a => D₀ < (j0SmoothSqfK L (H * a.1 + b)).natDegree)).card := by
    symm
    refine Finset.card_bij (fun a _ => e.symm a) ?_ (fun _ _ _ _ h => e.symm.injective h) ?_
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs a ▸ (Finset.mem_filter.mp ha).2⟩
    · intro a ha
      refine ⟨e a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply _⟩
      rw [← hs (e a), e.symm_apply_apply]
      exact (Finset.mem_filter.mp ha).2
  rw [hc]
  exact prob_monic_ap_smooth_sqfree_markov (D₀ := D₀) hL hb

omit [Fintype K] [CharP K 2] in
/-- Degree decomposition for a nonzero polynomial, independently of the unit
chosen for normalizing a progression value. -/
theorem natDegree_eq_smooth_sqfree_add_sqfull_nonzero {D : K[X]} (hD : D ≠ 0) {L : ℕ}
    (hsmall : ∀ P ∈ irredSuppK D, P.natDegree ≤ L) :
    D.natDegree = (j0SmoothSqfK L D).natDegree + (sqfullPartK D).natDegree := by
  have hc := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hD)
  have hm : (Polynomial.C D.leadingCoeff⁻¹ * D).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hD)]
  have h := natDegree_eq_smooth_sqfree_add_sqfull hm
    (by simpa only [irredSuppK_C_mul hc] using hsmall)
  simpa only [Polynomial.natDegree_C_mul hc, j0SmoothSqfK_C_mul hc, sqfullPartK_C_mul hc] using h

/-- Combined uniform densities for the high pivot, absent large pivot, and
large squarefull part on the reduced coprime progression. The lower-degree
and zero inputs are deliberately excluded from this event and counted
separately. -/
theorem density_ap_bad_three {m L aTop d_min d_max hstar D₀ : ℕ}
    (hm : 2 ≤ m) (hL : L ≤ m) (ha : 1 ≤ aTop) (ham : aTop ≤ m)
    (hd : 2 * (d_max - m) ≤ m) (hmin : D₀ + hstar < d_min)
    {H C : K[X]} (hHm : H.Monic) (hHC : IsCoprime H C) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
       (fun a => let P := H * a.1 + C
         P ≠ 0 ∧ d_min ≤ P.natDegree ∧ P.natDegree ≤ d_max ∧
           ((∃ p ∈ irredSuppK P, aTop ≤ p.natDegree) ∨
            (∀ p ∈ irredSuppK P, p.natDegree ≤ L) ∨ hstar < (sqfullPartK P).natDegree))).card : ℝ) /
       (qK K : ℝ)^m ≤
       ((m + 1 - aTop : ℕ) : ℝ) / (aTop : ℝ) +
        8 * ((d_max - m + H.natDegree : ℕ) : ℝ) / (m : ℝ) +
        (L : ℝ) / (D₀ + 1 : ℕ) +
        (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 *
          ((qK K : ℝ) ^ (-(hstar : ℝ) / 2) + (qK K : ℝ) ^ ((d_max : ℝ) / 2 - (m : ℝ))) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let U := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => let P := H * a.1 + C
      P ≠ 0 ∧ d_min ≤ P.natDegree ∧ P.natDegree ≤ d_max ∧
        ((∃ p ∈ irredSuppK P, aTop ≤ p.natDegree) ∨
         (∀ p ∈ irredSuppK P, p.natDegree ≤ L) ∨ hstar < (sqfullPartK P).natDegree))
  let T := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => let P := H * a.1 + C
      P ≠ 0 ∧ P.natDegree ≤ d_max ∧ ∃ p ∈ irredSuppK P, aTop ≤ p.natDegree ∧ p.natDegree ≤ d_max)
  let V := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => D₀ < (j0SmoothSqfK L (H * a.1 + C)).natDegree)
  let W := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => let P := H * a.1 + C
      P ≠ 0 ∧ P.natDegree ≤ d_max ∧ hstar < (sqfullPartK P).natDegree)
  have hs : U ⊆ (T ∪ V) ∪ W := by
    intro a ha
    obtain ⟨hP, hPl, hPh, hbad⟩ := (Finset.mem_filter.mp ha).2
    rcases hbad with ⟨p, hp, hpa⟩ | hall | hs
    · refine Finset.mem_union_left W (Finset.mem_union_left V
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP, hPh, p, hp, hpa, ?_⟩))
      exact (Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff hP).mp hp).2.2 hP).trans hPh
    · by_cases hsq : hstar < (sqfullPartK (H * a.1 + C)).natDegree
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP, hPh, hsq⟩)
      · refine Finset.mem_union_left W (Finset.mem_union_right T
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
        have he := natDegree_eq_smooth_sqfree_add_sqfull_nonzero hP hall
        omega
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP, hPh, hs⟩)
  have hcard : U.card ≤ T.card + V.card + W.card :=
    (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hq : 0 < (qK K : ℝ)^m := pow_pos qK_cast_pos _
  change (U.card : ℝ) / (qK K : ℝ)^m ≤ _
  calc (U.card : ℝ) / (qK K : ℝ)^m ≤ ((T.card : ℝ) + V.card + W.card) / (qK K : ℝ)^m :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard) hq.le
    _ = (T.card : ℝ) / (qK K : ℝ)^m + (V.card : ℝ) / (qK K : ℝ)^m +
        (W.card : ℝ) / (qK K : ℝ)^m := by rw [add_div, add_div]
    _ ≤ _ := add_le_add
      (add_le_add (density_apModQ_topBand_le_uniform hm ha ham hd hHm hHC)
        (density_ap_smooth_sqfree_markov hL hHC)) (density_apModQ_sqfull_tail_le_coprime hHC)


omit [CharP K 2] in
/-- Uniform low-degree (including zero) count on an affine parameter box.
The bound also applies when the intercept, or its high coefficients, are
fixed by a preceding monic split. -/
theorem card_ap_degree_drop {m low : ℕ} {H C : K[X]} (hH : H ≠ 0) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
      (fun a => (H * a.1 + C).degree < (low : WithBot ℕ))).card ≤ qK K ^ (low - H.natDegree) := by
  classical
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (Polynomial.degreeLT K (low - H.natDegree)) := fintypeDegreeLTK K _
  let U := (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
    (fun a => (H * a.1 + C).degree < (low : WithBot ℕ))
  change U.card ≤ _
  by_cases hU : U = ∅
  · simp [hU]
  obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr hU
  have hf (a : Polynomial.degreeLT K m) (ha : a ∈ U) :
      a.1 - a₀.1 ∈ Polynomial.degreeLT K (low - H.natDegree) := by
    have hP := (Finset.mem_filter.mp ha).2
    have hP₀ := (Finset.mem_filter.mp ha₀).2
    by_cases hdiff : a.1 - a₀.1 = 0
    · simp [hdiff]
    have hd : (H * (a.1 - a₀.1)).degree < (low : WithBot ℕ) := by
      rw [show H * (a.1 - a₀.1) = (H * a.1 + C) - (H * a₀.1 + C) by ring]
      exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hP hP₀)
    rw [Polynomial.degree_eq_natDegree (mul_ne_zero hH hdiff),
      Polynomial.natDegree_mul hH hdiff] at hd
    have hd' : H.natDegree + (a.1 - a₀.1).natDegree < low := WithBot.coe_lt_coe.mp hd
    exact mem_degreeLTK_of_natDegree_lt (by omega)
  let f : {a // a ∈ U} → Polynomial.degreeLT K (low - H.natDegree) :=
    fun a => ⟨a.1.1 - a₀.1, hf a.1 a.2⟩
  have hi : Function.Injective f := fun a b h => by
    apply Subtype.ext
    apply Subtype.ext
    exact sub_left_inj.mp (congrArg Subtype.val h)
  have hc := Fintype.card_le_of_injective f hi
  rwa [Fintype.card_coe, card_degreeLTK] at hc

end SuperPolyChar2.Part51APFibres
