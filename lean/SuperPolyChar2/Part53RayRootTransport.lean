import SuperPolyChar2.Part53RayTransport

/-! # Reciprocal root transport under deletion of Euler factors -/
namespace SuperPolyChar2.Part53RayRootTransport
open Polynomial Finset Char2Chowla.Part27a1 Part53RaySeries Part53RayEuler Part53RayTransport
open scoped Classical
noncomputable section

/-- A bounded sequence of power sums cannot conceal a nonzero
coefficient at a base with modulus strictly greater than one. -/
theorem big_base_weight_zero {I : Type*} [Fintype I] (u w : I→ℂ) (r : ℂ)
    (hr : 1<‖r‖) {C : ℝ}
    (H : ∀ n : ℕ, 0<n → ‖∑ i,w i*(u i)^n‖≤C) :
    (∑ i∈univ.filter (fun i=>u i=r),w i)=0 := by
  classical
  let G (T : Finset ℂ) (n : ℕ) : ℂ :=
    ∑ i,w i*(∏ z∈T,(u i-z))*(u i)^n
  have filt (T : Finset ℂ) : ∃ R : ℝ, ∀ n : ℕ, 0<n → ‖G T n‖≤R := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨C,by simpa [G] using H⟩
    | @insert z T hz ih =>
      obtain ⟨R,ih⟩ := ih
      refine ⟨R+‖z‖*R,fun n hn=>?_⟩
      have E : G (insert z T) n=G T (n+1)-z*G T n := by
        unfold G
        rw [mul_sum,←sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        rw [prod_insert hz,pow_succ]
        ring
      rw [E]
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      exact add_le_add (ih _ (by omega))
        (mul_le_mul_of_nonneg_left (ih _ hn) (norm_nonneg _))
  let T := (univ.image u).erase r
  let A : ℂ := (∑ i∈univ.filter (fun i=>u i=r),w i)*(∏ z∈T,(r-z))
  have Gzero (i : I) (hi : u i ≠ r) : (∏ z∈T,(u i-z))=0 :=
    prod_eq_zero (mem_erase.mpr ⟨hi,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩) (sub_self _)
  have iso' (n : ℕ) : G T n=A*r^n := by
    unfold G A
    rw [sum_mul,sum_mul,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : u i=r
    · simp [hi]
    · simp [hi,Gzero i hi]
  have prodNZ : (∏ z∈T,(r-z))≠0 := by
    apply prod_ne_zero_iff.mpr
    intro z hz
    exact sub_ne_zero.mpr (mem_erase.mp hz).1.symm
  rcases filt T with ⟨R,hR⟩
  by_contra nz
  have pos : 0<‖A‖ := norm_pos_iff.mpr (mul_ne_zero nz prodNZ)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (R/‖A‖) hr
  have hb := hR (m+1) (by omega)
  rw [iso',norm_mul,norm_pow,mul_comm] at hb
  exact (not_lt_of_ge ((le_div_iff₀ pos).mpr hb))
    (hm.trans_le (pow_le_pow_right₀ hr.le (Nat.le_succ _)))

/-- The roots strictly outside the unit disk are preserved if all
positive power sums differ by a bounded sequence. -/
theorem root_mem_of_bounded_power_sum {d e : ℕ} (a : Fin d→ℂ) (b : Fin e→ℂ)
    {C : ℝ} (H : ∀ n : ℕ, 0<n → ‖(∑ i,(a i)^n)-(∑ j,(b j)^n)‖≤C)
    (i : Fin d) (hi : 1<‖a i‖) : ∃ j, b j=a i := by
  classical
  by_contra! out
  let u : Fin d ⊕ Fin e → ℂ := Sum.elim a b
  let w : Fin d ⊕ Fin e → ℂ := Sum.elim (fun _=>1) (fun _=>-1)
  have hb (n : ℕ) (hn : 0<n) : ‖∑ j,w j*(u j)^n‖≤C := by
    rw [Fintype.sum_sum_type]
    simpa [u,w,←sum_neg_distrib,sub_eq_add_neg] using H n hn
  have z := big_base_weight_zero u w (a i) hi hb
  rw [sum_filter,Fintype.sum_sum_type] at z
  change ((∑ j : Fin d, if a j=a i then (1:ℂ) else 0) +
    (∑ j : Fin e, if b j=a i then (-1:ℂ) else 0))=0 at z
  have q : (∑ j : Fin e, if b j=a i then (-1:ℂ) else 0)=0 := by
    simp [out]
  rw [q,add_zero,←sum_filter,sum_const,nsmul_eq_mul,mul_one] at z
  have p : (univ.filter (fun j : Fin d=>a j=a i)).Nonempty :=
    ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  exact (Nat.cast_ne_zero.mpr (card_ne_zero.mpr p)) z

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- A reciprocal root outside the unit disk survives pullback from any
dividing modulus or shallower infinity depth. -/
theorem root_survives_pull {m M : K[X]} (hm : m.Monic) (hM : M.Monic)
    (dM : m∣M) {k l : ℕ} (kl : k≤l) (chi : Ray m k→*ℂ)
    {d e : ℕ} (a : Fin d→ℂ) (b : Fin e→ℂ)
    (ta : ∀ n : ℕ, 1≤n → (rayWeight m k chi).trace n=-(∑ i,(a i)^n))
    (tb : ∀ n : ℕ, 1≤n → (rayWeight M l (pull dM kl chi)).trace n=-(∑ j,(b j)^n))
    (i : Fin d) (hi : 1<‖a i‖) : ∃ j,b j=a i := by
  obtain ⟨C,hC⟩ := pull_trace_bounded hm hM dM kl chi
  apply root_mem_of_bounded_power_sum a b (C:=C) _ i hi
  intro n hn
  have hh := hC n hn
  rw [ta n hn,tb n hn] at hh
  have er : -(∑ i,(a i)^n) - -(∑ j,(b j)^n) =
      -((∑ i,(a i)^n)-(∑ j,(b j)^n)) := by ring
  rwa [er,norm_neg] at hh

end
end SuperPolyChar2.Part53RayRootTransport
#print axioms SuperPolyChar2.Part53RayRootTransport.root_survives_pull

