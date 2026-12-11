import SuperPolyChar2.Part32aAxisFrobeniusAndXC

/-! # Exact degree-box annihilator for the top residue coefficient -/
namespace SuperPolyChar2.Part54CStripAnnihilator
open Polynomial SuperPolyChar2.Part32a
variable {K : Type*} [Field K]

noncomputable def topResidue (c k x : K[X]) : K :=
  ((k*x) %ₘ c).coeff (c.natDegree-1)

/-- Canonical frequency k annihilates the low-degree interval of depth a
exactly when k lies in the complementary low-degree box. -/
theorem trivial_iff_low (c k : K[X]) (hc : c.Monic) (hm : 0 < c.natDegree)
    (hk : k.natDegree < c.natDegree) (a : ℕ) (ha : a ≤ c.natDegree)
    (ψ : K → ℝ) (ψ0 : ψ 0 = 1)
    (detect : ∀ u : K, u ≠ 0 → ∃ t : K, ψ (t*u) ≠ 1) :
    (∀ x : K[X], x ∈ degreeLT K a → ψ (topResidue c k x) = 1) ↔
      k = 0 ∨ k.natDegree < c.natDegree - a := by
  have nowrap (p : K[X]) (h : p.natDegree < c.natDegree) : p %ₘ c = p := by
    apply modByMonic_eq_self_of_mem_degreeLTK hc
    apply mem_degreeLT.mpr
    exact (degree_le_natDegree (p:=p)).trans_lt (by exact_mod_cast h)
  constructor
  · intro H
    by_cases k0 : k = 0
    · exact Or.inl k0
    apply Or.inr
    by_contra h
    let j := c.natDegree - 1 - k.natDegree
    have hj : j < a := by dsimp [j]; omega
    have hd : k.natDegree+j = c.natDegree-1 := by dsimp [j]; omega
    obtain ⟨t,ht⟩ := detect k.leadingCoeff (leadingCoeff_ne_zero.mpr k0)
    let x : K[X] := C t * X^j
    have hxD : x.natDegree ≤ j := by
      exact (natDegree_mul_le (p:=C t) (q:=X^j)).trans_eq (by simp)
    have hx : x ∈ degreeLT K a := by
      apply mem_degreeLT.mpr
      exact (degree_le_natDegree (p:=x)).trans_lt (by exact_mod_cast hxD.trans_lt hj)
    have hprod : (k*x).natDegree < c.natDegree := by
      have E := (natDegree_mul_le (p:=k) (q:=x)).trans (Nat.add_le_add_left hxD _)
      omega
    have htop : topResidue c k x = t*k.leadingCoeff := by
      unfold topResidue
      rw [nowrap _ hprod, ←hd, show k*x = (C t*k)*X^j by dsimp [x]; ring,
        coeff_mul_X_pow,coeff_C_mul,coeff_natDegree]
    exact ht (htop ▸ H x hx)
  · intro H x hx
    rcases H with k0 | hlow
    · simp [topResidue,k0,ψ0]
    by_cases x0 : x = 0
    · simp [topResidue,x0,ψ0]
    have hx' := mem_degreeLT.mp hx
    rw [degree_eq_natDegree x0] at hx'
    have hxa : x.natDegree < a := WithBot.coe_lt_coe.mp hx'
    have hlow' : (k*x).natDegree < c.natDegree-1 := by
      have E := natDegree_mul_le (p:=k) (q:=x)
      omega
    have hprod : (k*x).natDegree < c.natDegree := by omega
    unfold topResidue
    rw [nowrap _ hprod,coeff_eq_zero_of_natDegree_lt hlow',ψ0]

/-- The annihilator as an actual polynomial subspace, including depth zero
and the full-box boundary where the only dual row is zero. -/
theorem trivial_iff_mem_dual (c k : K[X]) (hc : c.Monic) (hm : 0 < c.natDegree)
    (hk : k.natDegree < c.natDegree) (a : ℕ) (ha : a ≤ c.natDegree)
    (ψ : K → ℝ) (ψ0 : ψ 0 = 1)
    (detect : ∀ u : K, u ≠ 0 → ∃ t : K, ψ (t*u) ≠ 1) :
    (∀ x : K[X], x ∈ degreeLT K a → ψ (topResidue c k x) = 1) ↔
      k ∈ degreeLT K (c.natDegree-a) := by
  rw [trivial_iff_low c k hc hm hk a ha ψ ψ0 detect]
  by_cases h : k = 0
  · simp [h]
  rw [or_iff_right h, mem_degreeLT,degree_eq_natDegree h]
  exact WithBot.coe_lt_coe.symm

end SuperPolyChar2.Part54CStripAnnihilator
#print axioms SuperPolyChar2.Part54CStripAnnihilator.trivial_iff_low


#print axioms SuperPolyChar2.Part54CStripAnnihilator.trivial_iff_mem_dual
