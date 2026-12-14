import SuperPolyChar2.Part63MovingMangoldt
import SuperPolyChar2.Part63LowDiagonalGate
import SuperPolyChar2.Part63CompactCRTBrun

/-! Exact pure-CRT comparison kernel for the actual S94 divisor products.
First restrict D,E to pairs permitted by the true unit gate. On such
pairs every gate divisor R of h is automatically coprime to DE. -/

namespace SuperPolyChar2.Part63.S94Ch3
open Polynomial Finset Part46f Part46h1 Part36b1b
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

def Legal (h D E : K[X]) : Prop :=
  IsCoprime D h ∧ IsCoprime E h ∧ IsCoprime D E

def legalWeight (h D E : K[X]) : ℝ :=
  if Legal h D E then (muK D:ℝ)*(muK E:ℝ) else 0

def legalRows (h : K[X]) (i j : ℕ) (F : K[X]) : ℝ :=
  ∑ D∈monics K i, ∑ E∈monics K j,
    if D∣F ∧ E∣F+h then legalWeight h D E else 0

def pairMean (h : K[X]) (i j : ℕ) : ℝ :=
  (∑ D∈monics K i, ∑ E∈monics K j, legalWeight h D E)/(qK K:ℝ)^(i+j)

def shortMean (h : K[X]) (t : ℕ) : ℝ :=
  ∑ R∈compactLowShortTags h t,(muK R:ℝ)/(qK K:ℝ)^R.natDegree

def fullMean (h : K[X]) : ℝ :=
  ∑ R∈monicDivisorsK h,(muK R:ℝ)/(qK K:ℝ)^R.natDegree

omit [Fintype K] in
theorem legal_of_gate {h F D E : K[X]} (hc : IsCoprime h F) (dF : D∣F) (eF : E∣F+h) :
    Legal h D E := by
  have dH : IsCoprime D h := (hc.of_isCoprime_of_dvd_right dF).symm
  have eH : IsCoprime E h := ((shift_unit_self.mpr hc).of_isCoprime_of_dvd_right eF).symm
  have gh : gcd D E ∣ h := by
    simpa using dvd_sub ((gcd_dvd_right D E).trans eF) ((gcd_dvd_left D E).trans dF)
  have gd : IsCoprime (gcd D E) h := dH.of_isCoprime_of_dvd_left (gcd_dvd_left ..)
  exact ⟨dH,eH,(gcd_isUnit_iff ..).mp (gd.isUnit_of_dvd gh)⟩

/-- Insert Legal only under the genuine gate, never into an ungated sum. -/
theorem true_cell_eq_legal (n : ℕ) (h : K[X]) (i j : ℕ) :
    movingGatedBracket n h (movingMuRow i) (movingMuRow j) =
      ∑ F : MonicDegK K n, if IsCoprime h F.val then legalRows h i j F.val else 0 := by
  unfold movingGatedBracket
  apply sum_congr rfl
  intro F _
  by_cases hg : IsCoprime h F.val
  · simp only [hg,ite_true,movingMuRow,legalRows,sum_mul_sum]
    apply sum_congr rfl
    intro D _
    apply sum_congr rfl
    intro E _
    by_cases d : D∣F.val <;> by_cases e : E∣F.val+h
    · simp [d,e,legalWeight,legal_of_gate hg d e]
    · simp [d,e]
    · simp [d,e]
    · simp [d,e]
  · simp [hg]

private theorem short_pair_mass {n t i j : ℕ} (budget : i+j+t≤n) {h D E R : K[X]}
    (h0 : h≠0) (hD : D∈monics K i) (hE : E∈monics K j) (hR : R∈compactLowShortTags h t) :
    (∑ F : MonicDegK K n, (if R∣F.val then (muK R:ℝ) else 0) *
      (if D∣F.val ∧ E∣F.val+h then legalWeight h D E else 0)) / (qK K:ℝ)^n =
      ((muK R:ℝ)/(qK K:ℝ)^R.natDegree) * (legalWeight h D E/(qK K:ℝ)^(i+j)) := by
  have q0 : (qK K:ℝ)≠0 := by exact_mod_cast (Fintype.card_pos (α:=K)).ne'
  by_cases H : Legal h D E
  · obtain ⟨dm,dd⟩ := mem_monic_layer.mp hD
    obtain ⟨em,ed⟩ := mem_monic_layer.mp hE
    obtain ⟨rS,tr⟩ := mem_filter.mp hR
    obtain ⟨rm,rd⟩ := (mem_monicDivisorsK h0).mp (mem_filter.mp rS).1
    have dr : IsCoprime D R := H.1.of_isCoprime_of_dvd_right rd
    have er : IsCoprime E R := H.2.1.of_isCoprime_of_dvd_right rd
    have de : IsCoprime (D*R) E := H.2.2.mul_left er.symm
    have degDR := dm.natDegree_mul rm
    have sumdeg : (D*R).natDegree+E.natDegree = (i+j)+R.natDegree := by omega
    have room : (D*R).natDegree+E.natDegree ≤ n := by omega
    have card := card_compactCRTLayer_coprime h (dm.mul rm) em de room
    have hs : (∑ F : MonicDegK K n, (if R∣F.val then (muK R:ℝ) else 0) *
      (if D∣F.val ∧ E∣F.val+h then legalWeight h D E else 0)) =
        ∑ _F∈compactCRTLayer n (D*R) E h,(muK R:ℝ)*legalWeight h D E := by
      unfold compactCRTLayer
      rw [sum_filter]
      apply sum_congr rfl
      intro F _
      have T : D*R∣F.val ↔ D∣F.val ∧ R∣F.val :=
        ⟨fun f => ⟨(dvd_mul_right D R).trans f,(dvd_mul_left R D).trans f⟩,
          fun p => dr.mul_dvd p.1 p.2⟩
      rw [T]
      by_cases d : D∣F.val <;> by_cases r : R∣F.val <;> by_cases e : E∣F.val+h <;>
        simp [d,r,e]
    rw [hs,sum_const,nsmul_eq_mul,card,sumdeg,Nat.cast_pow]
    have hsum : n-(i+j+R.natDegree) + (i+j+R.natDegree) = n := by omega
    have eq : (qK K:ℝ)^n = (qK K:ℝ)^(n-(i+j+R.natDegree)) *
        ((qK K:ℝ)^(i+j) * (qK K:ℝ)^R.natDegree) := by
      rw [←pow_add,←pow_add,hsum]
    nth_rw 1 [eq]
    field_simp
  · simp [legalWeight, H]

/-- Finite equality for the truncated actual gate, before any absolute
value or asymptotic. The legal first filtering makes the whole gate
compatible with the ordinary two-prime CRT weight. -/
theorem short_cell_exact {n t i j : ℕ} (budget : i+j+t≤n) {h : K[X]} (h0 : h≠0) :
    (∑ F : MonicDegK K n, compactLowShortGate h t F.val * legalRows h i j F.val) /
      (qK K:ℝ)^n = shortMean h t * pairMean h i j := by
  unfold shortMean pairMean
  rw [sum_mul]
  simp only [compactLowShortGate,sum_mul,sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro R hR
  simp only [legalRows,mul_sum,sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  rw [sum_comm]
  apply sum_congr rfl
  intro E hE
  rw [←sum_div]
  exact short_pair_mass budget h0 hD hE hR

end
end SuperPolyChar2.Part63.S94Ch3

#print axioms SuperPolyChar2.Part63.S94Ch3.true_cell_eq_legal
#print axioms SuperPolyChar2.Part63.S94Ch3.short_cell_exact
