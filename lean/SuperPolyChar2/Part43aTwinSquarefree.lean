import SuperPolyChar2.Part40fChangeVariable

/-! # The twin-squarefree count over the binary polynomial ring -/

namespace SuperPolyChar2.Part43a

open Polynomial Finset
open Char2Chowla.Part27a1 SuperPolyChar2.Part32a
open scoped Classical

local notation "𝔽" => ZMod 2
local notation "A" => Polynomial 𝔽
local notation "M" => MonicDegK 𝔽
local notation "V" => degreeLT 𝔽

attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

/-- The unnormalized number of simultaneous squarefree values at distance one. -/
noncomputable def twinSquarefreeCount (n : ℕ) : ℤ :=
  ∑ F : M n, muK F.1 ^ 2 * muK (F.1 + 1) ^ 2

/-- The two coprimality conditions on the even Frobenius coordinate. -/
noncomputable def residueWeight (D E : A) : ℤ :=
  if IsCoprime E D ∧ IsCoprime (E + 1) D then 1 else 0

theorem mu_sq (F : A) : muK F ^ 2 = if Squarefree F then 1 else 0 := by
  by_cases h : Squarefree F
  · simp [muK, h]
    exact neg_one_pow_eq_or ..
  · simp [muK, h]

theorem twin_frob (E D : A) :
    muK (E^2 + X * D^2) ^ 2 * muK ((E^2 + X * D^2) + 1) ^ 2 =
      residueWeight D E := by
  have hp : E^2 + X * D^2 + 1 = (E+1)^2 + X * D^2 := by
    rw [add_sq, show (2 : A) = 0 from CharP.cast_eq_zero A 2]
    ring
  rw [hp, mu_sq, mu_sq, frobenius_split_squarefree_iff_isCoprime_K,
    frobenius_split_squarefree_iff_isCoprime_K]
  by_cases h : IsCoprime E D <;> simp [residueWeight, h]

theorem even_count (m : ℕ) : twinSquarefreeCount (2*m) =
    ∑ D : V m, ∑ E : M m, residueWeight D.1 E.1 := by
  rw [twinSquarefreeCount, ← (frobSplitEquivEvenK (K := 𝔽) m).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun E _ => twin_frob E.1 D.1

theorem odd_count (m : ℕ) : twinSquarefreeCount (2*m+1) =
    ∑ D : M m, ∑ E : V (m+1), residueWeight D.1 E.1 := by
  rw [twinSquarefreeCount, ← (frobSplitEquivOddK (K := 𝔽) m).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun E _ => twin_frob E.1 D.1

theorem residueWeight_mod (D E : A) : residueWeight D (E %ₘ D) = residueWeight D E := by
  have hh := modByMonic_add_div E D
  conv_rhs => rw [← hh]
  simp only [residueWeight, add_right_comm (E %ₘ D) _ 1, IsCoprime.add_mul_left_left_iff]

private theorem binary_monic {E : A} (h : E ≠ 0) : E.Monic := by
  have hn := leadingCoeff_ne_zero.mpr h
  change E.leadingCoeff = 1
  generalize hv : E.leadingCoeff = v at *
  fin_cases v
  · exact (hn rfl).elim
  · rfl

private theorem residueWeight_zero (E : A) : residueWeight 0 E = 0 := by
  by_cases h : IsUnit E
  · have he := (binary_monic h.ne_zero).eq_one_of_isUnit h
    simp [residueWeight, he, isCoprime_zero_right, CharTwo.add_self_eq_zero]
  · simp [residueWeight, h, isCoprime_zero_right]

private theorem sum_by_fibres {α β : Type*} [Fintype α] [Fintype β] (f : α → β)
    (g : β → ℤ) (n : ℕ) (hn : ∀ b, (univ.filter (fun a => f a = b)).card = n) :
    (∑ a, g (f a)) = (n : ℤ) * ∑ b, g b := by
  classical
  calc
    _ = ∑ b, ∑ a ∈ univ.filter (fun a => f a = b), g (f a) :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    _ = ∑ b, (n : ℤ) * g b := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← hn b, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun a ha => congrArg g (mem_filter.mp ha).2
    _ = _ := (Finset.mul_sum ..).symm

noncomputable def residueMass (D : A) : ℤ := ∑ r : V D.natDegree, residueWeight D r.1

theorem monic_fibre_sum {D : A} (hm : D.Monic) {N : ℕ} (hN : D.natDegree ≤ N) :
    (∑ E : M N, residueWeight D E.1) = (2:ℤ)^(N-D.natDegree) * residueMass D := by
  let f (E : M N) : V D.natDegree := ⟨E.1 %ₘ D, modByMonic_mem_degreeLTK hm _⟩
  calc
    _ = ∑ E : M N, residueWeight D (f E).1 :=
      Finset.sum_congr rfl fun E _ => (residueWeight_mod D E.1).symm
    _ = _ := by
      apply (sum_by_fibres f (fun r => residueWeight D r.1) (2^(N-D.natDegree)) ?_).trans
      · simp [residueMass]
      · intro r
        convert! (card_monicDegK_modByMonic_eq (N := N) hm hN r) using 1
        · congr 1
          ext w
          simp [f, Subtype.ext_iff]

theorem box_fibre_sum {D : A} (hm : D.Monic) {N : ℕ} (hN : D.natDegree ≤ N) :
    (∑ E : V N, residueWeight D E.1) = (2:ℤ)^(N-D.natDegree) * residueMass D := by
  let f (E : V N) : V D.natDegree := ⟨E.1 %ₘ D, modByMonic_mem_degreeLTK hm _⟩
  calc
    _ = ∑ E : V N, residueWeight D (f E).1 :=
      Finset.sum_congr rfl fun E _ => (residueWeight_mod D E.1).symm
    _ = _ := by
      apply (sum_by_fibres f (fun r => residueWeight D r.1) (2^(N-D.natDegree)) ?_).trans
      · simp [residueMass]
      · intro r
        convert! (card_degreeLTK_modByMonic_eq (N := N) hm hN r) using 1
        · congr 1
          ext w
          simp [f, Subtype.ext_iff]

theorem odd_count_residueMass (m : ℕ) : twinSquarefreeCount (2*m+1) =
    2 * ∑ D : M m, residueMass D.1 := by
  rw [odd_count, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D _
  rw [box_fibre_sum D.2.1 (by rw [D.2.2]; omega : D.1.natDegree ≤ m+1), D.2.2]
  simp

private theorem sum_box_succ (m : ℕ) (f : A → ℤ) :
    (∑ D : V (m+1), f D.1) = (∑ D : V m, f D.1) + ∑ D : M m, f D.1 := by
  let i : V m ⊕ M m → V (m+1) := Sum.elim
    (fun p => ⟨p.1, Polynomial.mem_degreeLT.mpr
      ((Polynomial.mem_degreeLT.mp p.2).trans (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)))⟩)
    (fun p => ⟨p.1, Polynomial.mem_degreeLT.mpr (by
      rw [Polynomial.degree_eq_natDegree p.2.1.ne_zero, p.2.2]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))⟩)
  have disj (p : V m) (q : M m) : p.1 ≠ q.1 := by
    intro h
    have hlt := Polynomial.mem_degreeLT.mp p.2
    rw [h, Polynomial.degree_eq_natDegree q.2.1.ne_zero, q.2.2] at hlt
    exact lt_irrefl _ hlt
  have hi : Function.Bijective i := by
    constructor
    · intro x y h
      have hv := congrArg (fun w : V (m+1) => w.1) h
      cases x <;> cases y <;> dsimp only [i, Sum.elim_inl, Sum.elim_inr] at hv
      · exact congrArg Sum.inl (Subtype.ext hv)
      · exact (disj _ _ hv).elim
      · exact (disj _ _ hv.symm).elim
      · exact congrArg Sum.inr (Subtype.ext hv)
    · intro p
      by_cases h : p.1 ∈ degreeLT 𝔽 m
      · exact ⟨Sum.inl ⟨p.1, h⟩, Subtype.ext rfl⟩
      · have hn : p.1 ≠ 0 := by rintro e; exact h (e ▸ zero_mem _)
        have hle := natDegree_lt_of_mem_degreeLTK p.2 hn
        have hd : p.1.natDegree = m := by
          by_contra! e
          apply h
          rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hn]
          exact WithBot.coe_lt_coe.mpr (by omega : p.1.natDegree < m)
        exact ⟨Sum.inr ⟨p.1, binary_monic hn, hd⟩, Subtype.ext rfl⟩
  rw [← (Equiv.ofBijective i hi).sum_comp (fun D => f D.1), Fintype.sum_sum_type]
  rfl

/-- The exact recurrence for simultaneous squarefreeness in adjacent binary degrees. -/
theorem twinSquarefreeCount_recurrence (m : ℕ) :
    twinSquarefreeCount (2*m+2) =
      twinSquarefreeCount (2*m+1) + 2*twinSquarefreeCount (2*m) := by
  rw [show 2*m+2=2*(m+1) by omega, even_count, odd_count, even_count,
    sum_box_succ m (fun D => ∑ E : M (m+1), residueWeight D E.1)]
  rw [Finset.mul_sum]
  have slow (D : V m) :
      (∑ E : M (m+1), residueWeight D.1 E.1) = 2 * ∑ E : M m, residueWeight D.1 E.1 := by
    by_cases h : D.1 = 0
    · simp [h, residueWeight_zero]
    · have hd := natDegree_lt_of_mem_degreeLTK D.2 h
      rw [monic_fibre_sum (binary_monic h) (by omega),
        monic_fibre_sum (binary_monic h) (by omega),
        show m+1-D.1.natDegree = (m-D.1.natDegree)+1 by omega, pow_succ]
      ring
  have stop (D : M m) :
      (∑ E : M (m+1), residueWeight D.1 E.1) = ∑ E : V (m+1), residueWeight D.1 E.1 := by
    rw [monic_fibre_sum D.2.1 (by rw [D.2.2]; omega : D.1.natDegree ≤ m+1),
      box_fibre_sum D.2.1 (by rw [D.2.2]; omega : D.1.natDegree ≤ m+1)]
  simpa only [slow, stop] using
    (add_comm (∑ D : V m, 2 * ∑ E : M m, residueWeight D.1 E.1)
      (∑ D : M m, ∑ E : V (m+1), residueWeight D.1 E.1))

theorem two_dvd_twinSquarefreeCount {n : ℕ} (hn : 0 < n) : (2 : ℤ) ∣ twinSquarefreeCount n := by
  by_cases he : n % 2 = 0
  · let m := (n-2)/2
    have hd : n = 2*m+2 := by dsimp [m]; omega
    rw [hd, twinSquarefreeCount_recurrence, odd_count_residueMass]
    exact dvd_add (dvd_mul_right ..) (dvd_mul_right ..)
  · rw [show n = 2*(n/2)+1 by omega, odd_count_residueMass]
    exact dvd_mul_right ..

end SuperPolyChar2.Part43a
