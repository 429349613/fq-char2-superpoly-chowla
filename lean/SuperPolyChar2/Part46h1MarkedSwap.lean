import SuperPolyChar2.Part46fSignedReduction

/-! # Interchanging the prime-divisor mark and the polynomial of fixed degree -/

namespace SuperPolyChar2.Part46h1
open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part46a Part46f
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
variable {V : Type*} [AddCommMonoid V]

theorem mem_monic_layer {n : ℕ} {F : K[X]} :
    F ∈ monics K n ↔ F.Monic ∧ F.natDegree=n := by classical simp [monics, MonicDegK]

private theorem marked_layer {P : K[X]} (hp : P.Monic) {k n : ℕ} (dk : P.natDegree=k)
    (hkn : k≤n) (φ : K[X] → V) :
    (∑ F ∈ monics K n, if P∣F then φ (F/P) else 0) =
      ∑ a ∈ monics K (n-k), φ a := by
  classical
  rw [← sum_filter]
  symm
  refine sum_bij (fun a _ => P*a) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hm,hd⟩ := mem_monic_layer.mp ha
    exact mem_filter.mpr ⟨mem_monic_layer.mpr ⟨hp.mul hm,by rw [hp.natDegree_mul hm,dk,hd];omega⟩,
      dvd_mul_right ..⟩
  · intro _ _ _ _ he
    exact mul_left_cancel₀ hp.ne_zero he
  · intro F hF
    obtain ⟨hF',a,he⟩ := mem_filter.mp hF
    obtain ⟨hm,hd⟩ := mem_monic_layer.mp hF'
    rw [he,Monic,leadingCoeff_mul,hp,one_mul] at hm
    have ham : a.Monic := hm
    rw [he,hp.natDegree_mul ham,dk] at hd
    exact ⟨a,mem_monic_layer.mpr ⟨ham,by omega⟩,he.symm⟩
  · intro a _
    rw [mul_div_cancel_left₀ a hp.ne_zero]

/-- The prime divisor is counted once, even when it occurs with multiplicity
in F. No bound on the weights or coprimality of the cofactor is required. -/
theorem marked_swap (φ : K[X] → K[X] → V) {lo hi n : ℕ} (hhi : hi≤n) :
    (∑ F ∈ monics K n, ∑ P ∈ band lo hi F, φ P (F/P)) =
      ∑ k ∈ Icc lo hi, ∑ P ∈ monicIrredFinsetK K k, ∑ a ∈ monics K (n-k), φ P a := by
  classical
  have split (F : K[X]) (hF : F ∈ monics K n) :
      (∑ P ∈ band lo hi F, φ P (F/P)) =
        ∑ k ∈ Icc lo hi, ∑ P ∈ monicIrredFinsetK K k,
          if P∣F then φ P (F/P) else 0 := by
    have nz := (mem_monic_layer.mp hF).1.ne_zero
    rw [← sum_fiberwise_of_maps_to (s:=band lo hi F) (t:=Icc lo hi)
      (g:=Polynomial.natDegree) (fun P hP => mem_Icc.mpr (mem_filter.mp hP).2) (fun P => φ P (F/P))]
    apply sum_congr rfl
    intro k hk
    rw [← sum_filter]
    apply sum_congr _ fun _ _ => rfl
    ext P
    simp only [mem_filter,band, Multiset.mem_toFinset,Polynomial.mem_normalizedFactors_iff nz,
      mem_monicIrredFinsetK_iff]
    obtain ⟨hlo,hhi'⟩ := mem_Icc.mp hk
    aesop
  rw [sum_congr rfl split, sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [sum_comm]
  apply sum_congr rfl
  intro P hP
  obtain ⟨hm,_,dk⟩ := mem_monicIrredFinsetK_iff.mp hP
  exact marked_layer hm dk ((mem_Icc.mp hk).2.trans hhi) _

end SuperPolyChar2.Part46h1
