import SuperPolyChar2.Part63S86CaseOneTagged
namespace SuperPolyChar2.Part63.S86.CaseOne
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part52BinMoments SuperPolyChar2.Part52JointBinBound
open SuperPolyChar2.Part52BinnedEventPolynomial SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52InputBins SuperPolyChar2.Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]


/-- Finite coefficient loss, independent of the frequency. It depends on
q and on x, and we pay it only in the exponentially small discrepancy. -/
def tagHead (K : Type*) [Field K] [Fintype K] (x : ℝ) : ℕ :=
  qK K+99+202*(primeBand K 1 (5*⌈x⌉₊)).card

def tagBudget (K : Type*) [Field K] [Fintype K] (x : ℝ) (n : ℕ) : ℝ :=
  (qK K:ℝ)^(tagHead K x + ⌈(n:ℝ)/x⌉₊/2)

theorem tag_card {n z : ℕ} {T : Finset K[X]} (ht : T ∈ tags K n z)
    {x : ℝ} (hx : 0 < x) :
    202*T.card ≤ 202*(primeBand K 1 (5*⌈x⌉₊)).card + ⌈(n:ℝ)/x⌉₊/2 := by
  let k := ⌈x⌉₊
  let c := ⌈(n:ℝ)/x⌉₊
  let L := primeBand K 1 (5*k)
  have hk : 0 < k := Nat.ceil_pos.mpr hx
  have hn : n ≤ k*c := by
    have hn' : (n:ℝ) ≤ (k:ℝ)*c := by
      exact (div_le_iff₀' hx).mp (Nat.le_ceil ((n:ℝ)/x)) |>.trans
        (mul_le_mul_of_nonneg_right (Nat.le_ceil x) (by positivity))
    exact_mod_cast hn'
  have hd : (5*k)*T.card ≤ (5*k)*L.card + n/100 := by
    have hh (P : K[X]) (hp : P ∈ T) :
        5*k ≤ (if P ∈ L then 5*k else 0) + P.natDegree := by
      split
      · omega
      · next h =>
        obtain ⟨hm,hi,hl,_⟩ := band_spec (mem_powerset.mp (mem_filter.mp ht).1 hp)
        by_contra! h'
        exact h (mem_biUnion.mpr ⟨P.natDegree,mem_Icc.mpr ⟨by omega,by omega⟩,
          mem_monicIrredFinsetK_iff.mpr ⟨hm,hi,rfl⟩⟩)
    have he := sum_le_sum hh
    rw [sum_const,smul_eq_mul,mul_comm T.card,sum_add_distrib,←sum_filter,
      sum_const,smul_eq_mul,mul_comm (T.filter fun P => P∈L).card] at he
    exact he.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card
      (fun _ h => (mem_filter.mp h).2))) (mem_filter.mp ht).2)
  have hh : T.card ≤ L.card+c/500 := by
    have he : 500*k*T.card ≤ 500*k*L.card + k*c := by
      rw [show 500*k = 100*(5*k) by ring,mul_assoc 100 (5*k) T.card,mul_assoc 100 (5*k) L.card]
      apply (Nat.mul_le_mul_left 100 hd).trans
      rw [Nat.mul_add]
      exact Nat.add_le_add_left ((Nat.mul_div_le n 100).trans hn) _
    have h' : 500*T.card ≤ 500*L.card + c :=
      Nat.le_of_mul_le_mul_left
        (by nlinarith only [he]) hk
    omega
  change 202*T.card ≤ 202*L.card + c/2
  omega

variable [CharP K 2]

theorem coeff_budget {n z : ℕ} {D M : K[X]} {u : K[X] → ℝ}
    (hm : M ∈ moduli D n z u) (hu : ∀ P,0 ≤ u P) {x : ℝ} (hx : 0 < x) :
    |upperCoeff D z u M| ≤ tagBudget K x n := by
  obtain ⟨⟨T,S⟩,hp,rfl⟩ := mem_image.mp hm
  have ht := (mem_filter.mp (mem_product.mp hp).1).1
  have h : 2 ≤ (qK K:ℝ) := qK_cast_ge_two
  rw [coeff_tag hp,abs_mul,abs_of_nonneg (tagWeight_nonneg T)]
  apply (mul_le_of_le_one_right (tagWeight_nonneg T) (lowCoeff_abs D z hu S)).trans
  rw [tagWeight, ← pow_mul, ← pow_add]
  apply (pow_le_pow_left₀ (by norm_num) h _).trans
  exact pow_le_pow_right₀ (by linarith) (by unfold tagHead; have := tag_card (T:=T) ht hx; omega)

end
end SuperPolyChar2.Part63.S86.CaseOne

#print axioms SuperPolyChar2.Part63.S86.CaseOne.tag_card
#print axioms SuperPolyChar2.Part63.S86.CaseOne.coeff_budget