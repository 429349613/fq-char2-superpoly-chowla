import SuperPolyChar2.Part54CStripAux
import SuperPolyChar2.Part54CTriprimeBoxCover
import SuperPolyChar2.Part54CActualTransition
import SuperPolyChar2.Part54CStripAggregation

/-! # Pair boxes with fixed low-place unit masks -/
namespace SuperPolyChar2.Part54CStripBoxes

open Polynomial Finset Part46f Part47d
open Part54CStripAux Part54CStripMajorant Part54CTriprimeBoxCover Part54CActualTransition
open scoped Classical BigOperators
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
attribute [local instance] fintypeMonicDegK

noncomputable def unitMonics (h : K[X]) (A : ℕ) : Finset K[X] :=
  (monics K A).filter (IsCoprime h)

omit [CharP K 2] in
theorem mem_unitMonics {h P : K[X]} {A : ℕ} :
    P∈unitMonics h A ↔ P.Monic ∧ P.natDegree=A ∧ IsCoprime h P := by
  unfold unitMonics
  rw [mem_filter]
  constructor
  · rintro ⟨hP,hc⟩
    obtain ⟨p,_,rfl⟩ := mem_image.mp hP
    exact ⟨p.2.1,p.2.2,hc⟩
  · rintro ⟨pm,pd,pc⟩
    exact ⟨mem_image.mpr ⟨⟨P,pm,pd⟩,mem_univ _,rfl⟩,pc⟩

noncomputable def boxMass (h : K[X]) (n A : ℕ) : ℝ :=
  ∑ p ∈ unitMonics h A ×ˢ unitMonics h (n-A),
    auxWeight h p.1 n * auxWeight h p.2 n * majorant h (p.1*p.2+h) n

theorem box_entry_nonneg {h : K[X]} {n A : ℕ} (hd : h.natDegree<n) (hA : A≤n)
    {p : K[X]×K[X]} (hp : p∈unitMonics h A ×ˢ unitMonics h (n-A)) :
    0 ≤ auxWeight h p.1 n * auxWeight h p.2 n * majorant h (p.1*p.2+h) n := by
  obtain ⟨p1,p2⟩ := mem_product.mp hp
  obtain ⟨m1,d1,_⟩ := mem_unitMonics.mp p1
  obtain ⟨m2,d2,_⟩ := mem_unitMonics.mp p2
  have hd' : (p.1*p.2).natDegree=n := by rw [m1.natDegree_mul m2,d1,d2]; omega
  have nz := add_ne_zero_at_degree hd' hd
  exact mul_nonneg (mul_nonneg (aux_nonnegative h p.1 n m1.ne_zero)
    (aux_nonnegative h p.2 n m2.ne_zero)) ((abs_nonneg _).trans (actual_majorant h _ n nz))

theorem rough_cover_le_box {h : K[X]} {n z A : ℕ} (hm : h.Monic)
    (hd : h.natDegree<n) (hsmall : h.natDegree<z) (hz : auxCut n≤z) (hA : A≤n) :
    (∑ p ∈ roughPairRow K z n A, majorant h (p.1*p.2+h) n) ≤ boxMass h n A := by
  have sub : roughPairRow K z n A ⊆ unitMonics h A ×ˢ unitMonics h (n-A) := by
    intro p hp
    have cop := pairRow_coprime hm hsmall hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    obtain ⟨pm,pd,_⟩ := mem_roughMonics.mp a
    obtain ⟨qm,qd,_⟩ := mem_roughMonics.mp b
    exact mem_product.mpr ⟨mem_unitMonics.mpr ⟨pm,pd,cop.1.symm⟩,
      mem_unitMonics.mpr ⟨qm,qd,cop.2.symm⟩⟩
  calc
    _ ≤ ∑ p ∈ roughPairRow K z n A,
        auxWeight h p.1 n * auxWeight h p.2 n * majorant h (p.1*p.2+h) n := by
      apply sum_le_sum
      intro p hp
      obtain ⟨a,b⟩ := mem_product.mp hp
      obtain ⟨pm,pd,pr⟩ := mem_roughMonics.mp a
      obtain ⟨qm,qd,qr⟩ := mem_roughMonics.mp b
      have H : (p.1*p.2).natDegree=n := by rw [pm.natDegree_mul qm,pd,qd]; omega
      have nn : 0≤majorant h (p.1*p.2+h) n :=
        (abs_nonneg _).trans (actual_majorant h _ n (add_ne_zero_at_degree H hd))
      have W1 := aux_one_of_rough h p.1 n z pm.ne_zero hz pr
      have W2 := aux_one_of_rough h p.2 n z qm.ne_zero hz qr
      have W : 1 ≤ auxWeight h p.1 n * auxWeight h p.2 n :=
        by simpa using mul_le_mul W1 W2 (by norm_num : (0:ℝ)≤1) (by linarith)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right W nn
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ hp _ => box_entry_nonneg hd hA hp)

theorem triple_majorant_le_boxes {h : K[X]} {n z g : ℕ} (hm : h.Monic)
    (hd : h.natDegree<n) (hsmall : h.natDegree<z) (hz : auxCut n≤z) (hn : n=3*z+g) :
    (∑ F ∈ tripleSupport K z g, majorant h (F+h) n) ≤
      ∑ A ∈ Icc z (n/3), boxMass h n A := by
  let H (M : K[X]) := if M=0 then 0 else majorant h M n
  have hH (M : K[X]) : 0 ≤ H M := by
    by_cases e : M=0
    · simp [H,e]
    · simpa only [H,ite_eq_right e] using (abs_nonneg _).trans (actual_majorant h M n e)
  have T := weighted_triple_cover hn H h hH
  have E : (∑ F ∈ tripleSupport K z g, H (F+h)) =
      (∑ F ∈ tripleSupport K z g, majorant h (F+h) n) := by
    apply sum_congr rfl
    intro F hF
    exact ite_eq_right (add_ne_zero_at_degree ((support_facts hF).2.1.trans hn.symm) hd)
  rw [E] at T
  apply T.trans
  apply sum_le_sum
  intro A hA
  have hAn : A≤n := (mem_Icc.mp hA).2.trans (Nat.div_le_self n 3)
  calc
    _ = ∑ p ∈ roughPairRow K z n A, majorant h (p.1*p.2+h) n := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨p1,p2⟩ := mem_product.mp hp
      obtain ⟨m1,d1,_⟩ := mem_roughMonics.mp p1
      obtain ⟨m2,d2,_⟩ := mem_roughMonics.mp p2
      have hdeg : (p.1*p.2).natDegree=n := by rw [m1.natDegree_mul m2,d1,d2]; omega
      exact ite_eq_right (add_ne_zero_at_degree hdeg hd)
    _ ≤ _ := rough_cover_le_box hm hd hsmall hz hAn


noncomputable def rowCount (h : K[X]) (n A : ℕ) (r : K[X]×K[X]×K[X]) : ℝ :=
  ∑ p ∈ unitMonics h A ×ˢ unitMonics h (n-A),
    (if r.1∣p.1 then 1 else 0) * (if r.2.1∣p.2 then 1 else 0) *
      (if r.2.2∣p.1*p.2+h then 1 else 0)

theorem actual_box_expanded {h : K[X]} {n A : ℕ} (nn : 100≤n)
    (hd : h.natDegree<n) (ha : A≤n) :
    boxMass h n A =
      Part54CStripAggregation.expand (auxSupport h n) (auxSupport h n)
        (Part54CMajorantRows.majorSupport h n) (auxCoeff h n) (auxCoeff h n)
        (Part54CMajorantRows.majorCoeff h n) (rowCount h n A) := by
  unfold boxMass
  calc
    _ = ∑ p ∈ unitMonics h A ×ˢ unitMonics h (n-A),
        (∑ a ∈ auxSupport h n, auxCoeff h n a * (if a∣p.1 then 1 else 0)) *
        (∑ b ∈ auxSupport h n, auxCoeff h n b * (if b∣p.2 then 1 else 0)) *
        (∑ c ∈ Part54CMajorantRows.majorSupport h n,
          Part54CMajorantRows.majorCoeff h n c * (if c∣p.1*p.2+h then 1 else 0)) := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨pm,pd,_⟩ := mem_unitMonics.mp (mem_product.mp hp).1
      obtain ⟨qm,qd,_⟩ := mem_unitMonics.mp (mem_product.mp hp).2
      have deg : (p.1*p.2).natDegree=n := by rw [pm.natDegree_mul qm,pd,qd]; omega
      rw [Part54CMajorantRows.majorant_expansion h _ nn (add_ne_zero_at_degree deg hd)]
      simp only [auxWeight,Part55ChenDivisorBudgets.divisorWeight,mul_ite,mul_one,mul_zero]
    _ = _ := by
      unfold rowCount
      exact Part54CStripAggregation.expansion_identity
        (auxSupport h n) (auxSupport h n) (Part54CMajorantRows.majorSupport h n)
        (unitMonics h A ×ˢ unitMonics h (n-A))
        (auxCoeff h n) (auxCoeff h n) (Part54CMajorantRows.majorCoeff h n)
        (fun a (p : K[X]×K[X]) => if a∣p.1 then 1 else 0)
        (fun b (p : K[X]×K[X]) => if b∣p.2 then 1 else 0)
        (fun c (p : K[X]×K[X]) => if c∣p.1*p.2+h then 1 else 0)


omit [CharP K 2] in
theorem incompatible_row_zero (h : K[X]) (n A : ℕ) (a b c : K[X])
    (hc : IsCoprime c h) (bad : ¬IsCoprime c (a*b)) :
    rowCount h n A (a,b,c)=0 := by
  unfold rowCount
  apply sum_eq_zero
  intro p _
  by_cases h1 : a∣p.1
  · by_cases h2 : b∣p.2
    · have h3 : ¬c∣p.1*p.2+h := by
        intro h3
        obtain ⟨t,ht⟩ := h3
        obtain ⟨u,v,hbez⟩ := hc
        have H : IsCoprime c (p.1*p.2) := by
          refine ⟨u+v*t,-v,?_⟩
          linear_combination hbez - v*ht
        exact bad (H.of_isCoprime_of_dvd_right (mul_dvd_mul h1 h2))
      simp only [h1,h2,h3,ite_true,ite_false,one_mul,mul_zero]
    · simp [h2]
  · simp [h1]

end SuperPolyChar2.Part54CStripBoxes
#print axioms SuperPolyChar2.Part54CStripBoxes.box_entry_nonneg
#print axioms SuperPolyChar2.Part54CStripBoxes.triple_majorant_le_boxes
#print axioms SuperPolyChar2.Part54CStripBoxes.actual_box_expanded
#print axioms SuperPolyChar2.Part54CStripBoxes.incompatible_row_zero
