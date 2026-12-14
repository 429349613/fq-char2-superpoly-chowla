import SuperPolyChar2.Part63S94Ch3CRTBox

/-! Fixed gate-layer reindexing with no pure CRT degree hypothesis.
The long-tag tail estimate is unchanged on a corner cell. -/

namespace SuperPolyChar2.Part63.S94Ch3
open Polynomial Finset Part46f Part46h1 Part36b1b
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

/-- The actual layer in each short-gate C. Its cardinality is retained,
including when the product of moduli is larger than n. -/
def physicalTagMass (n : ℕ) (h : K[X]) (i j : ℕ) (C : K[X]) : ℝ :=
  ∑ D∈monics K i,∑ E∈monics K j,legalWeight h D E * (compactCRTLayer n (D*C) E h).card

theorem gate_layer_reindex {n i j : ℕ} {h C : K[X]} (hc : C∣h) :
    (∑ F : MonicDegK K n,(if C∣F.val then (muK C:ℝ) else 0)*legalRows h i j F.val) =
      (muK C:ℝ)*physicalTagMass n h i j C := by
  unfold legalRows physicalTagMass
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [sum_comm]
  apply sum_congr rfl
  intro E _
  by_cases H : Legal h D E
  · have dC : IsCoprime D C := H.1.of_isCoprime_of_dvd_right hc
    have heq :
        (∑ F : MonicDegK K n,(if C∣F.val then (muK C:ℝ) else 0)*
          (if D∣F.val ∧ E∣F.val+h then legalWeight h D E else 0)) =
          ∑ _F∈compactCRTLayer n (D*C) E h, (muK C:ℝ)*legalWeight h D E := by
      unfold compactCRTLayer
      rw [sum_filter]
      apply sum_congr rfl
      intro F _
      have e : D*C∣F.val ↔ D∣F.val ∧ C∣F.val :=
        ⟨fun g => ⟨(dvd_mul_right D C).trans g,(dvd_mul_left C D).trans g⟩,
         fun p => dC.mul_dvd p.1 p.2⟩
      rw [e]
      by_cases fD : D∣F.val <;> by_cases fC : C∣F.val <;> by_cases fE : E∣F.val+h <;>
        simp [fD,fC,fE]
    rw [heq,sum_const,nsmul_eq_mul]
    ring
  · simp [legalWeight,H]

theorem cut_physical_tags (n : ℕ) {h : K[X]} (h0 : h≠0) (i j t : ℕ) :
    (∑ F : MonicDegK K n,compactLowShortGate h t F.val * legalRows h i j F.val) =
      ∑ C∈compactLowShortTags h t,(muK C:ℝ)*physicalTagMass n h i j C := by
  unfold compactLowShortGate
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro C cC
  exact gate_layer_reindex ((mem_monicDivisorsK h0).mp (mem_filter.mp (mem_filter.mp cC).1).1).2

/-- Per-tag pure CRT equality, useful even in corner rows where only
a subset of tags has enough degree room. -/
theorem physical_tag_in_crt {n i j : ℕ} {h C : K[X]}
    (cm : C.Monic) (ch : C∣h) (hn : i+j+C.natDegree≤n) :
    physicalTagMass n h i j C/(qK K:ℝ)^n = pairMean h i j/(qK K:ℝ)^C.natDegree := by
  have q0 : (qK K:ℝ)≠0 := by exact_mod_cast (Fintype.card_pos (α:=K)).ne'
  unfold physicalTagMass pairMean
  simp only [sum_div]
  apply sum_congr rfl
  intro D hD
  apply sum_congr rfl
  intro E hE
  by_cases H : Legal h D E
  · obtain ⟨dm,dd⟩ := mem_monic_layer.mp hD
    obtain ⟨em,ed⟩ := mem_monic_layer.mp hE
    have cc : IsCoprime (D*C) E := H.2.2.mul_left ((H.2.1.of_isCoprime_of_dvd_right ch).symm)
    have d' : (D*C).natDegree+E.natDegree = (i+j)+C.natDegree := by
      rw [dm.natDegree_mul cm,dd,ed]
      omega
    have card := card_compactCRTLayer_coprime h (dm.mul cm) em cc (d'.trans_le hn)
    rw [card,d',Nat.cast_pow]
    have p : (qK K:ℝ)^n = (qK K:ℝ)^(n-(i+j+C.natDegree)) *
      ((qK K:ℝ)^(i+j)*(qK K:ℝ)^C.natDegree) := by
      rw [←pow_add,←pow_add,Nat.sub_add_cancel hn]
    nth_rw 1 [p]
    field_simp
  · simp [legalWeight,H]

/-- Signed short-tag discrepancy. The ideal C weight is the same
legal coefficient sum times q^(−deg C); no hidden multiplicity of h. -/
def shortTagError (n : ℕ) (h : K[X]) (i j t : ℕ) : ℝ :=
  ∑ C∈compactLowShortTags h t,(muK C:ℝ)*
    (physicalTagMass n h i j C/(qK K:ℝ)^n - pairMean h i j/(qK K:ℝ)^C.natDegree)

theorem cut_physical_minus_ideal (n : ℕ) {h : K[X]} (h0 : h≠0) (i j t : ℕ) :
    (∑ F : MonicDegK K n,compactLowShortGate h t F.val * legalRows h i j F.val)/(qK K:ℝ)^n -
      shortMean h t*pairMean h i j = shortTagError n h i j t := by
  rw [cut_physical_tags n h0,shortMean,sum_mul,sum_div,←sum_sub_distrib]
  unfold shortTagError
  exact sum_congr rfl (fun C _=>by ring)

theorem actual_error_minus_short_tags {n i j t : ℕ} (ht : t≤n) {h : K[X]} (h0 : h≠0)
    {B : ℝ} (b0 : 0≤B) (WB : ∀ F : MonicDegK K n, |legalRows h i j F.val|≤B) :
    |errorCell n h i j-shortTagError n h i j t|≤
      (B+1)*((monicDivisorsK h).card:ℝ)/(qK K:ℝ)^t := by
  let q : ℝ := qK K
  let p := pairMean h i j
  let a := rowCell n h i j/q^n
  let c := (∑ F : MonicDegK K n,compactLowShortGate h t F.val*legalRows h i j F.val)/q^n
  let U := ((monicDivisorsK h).card:ℝ)/q^t
  let s := shortMean h t
  let f := fullMean h
  have q0 : 0<q := by dsimp [q]; exact_mod_cast (Fintype.card_pos (α:=K))
  have cut : shortTagError n h i j t = c-s*p := (cut_physical_minus_ideal n h0 i j t).symm
  have real : |a-c|≤B*U := by
    unfold a c U rowCell
    rw [←sub_div, abs_div,abs_of_pos (pow_pos q0 _),true_cell_eq_legal,←sum_sub_distrib]
    have rt := compactLow_weighted_gate_error (D:=(1:K[X])) (M:=(1:K[X])) (b:=0)
      h0 isCoprime_one_right isCoprime_one_left ht
      (fun F : MonicDegK K n => legalRows h i j F.val) b0 WB
    simpa only [one_mul,add_zero] using rt.trans_eq (by ring)
  have ideal : |s*p-f*p|≤U := by
    rw [←sub_mul,abs_mul]
    exact (mul_le_mul (ideal_long_gate h t) (pairMean_abs_le_one h i j)
      (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  rw [cut]
  change |(a-f*p)-(c-s*p)|≤(B+1)*((monicDivisorsK h).card:ℝ)/q^t
  rw [show (a-f*p)-(c-s*p) = (a-c)+(s*p-f*p) by ring]
  exact ((abs_add_le _ _).trans (add_le_add real ideal)).trans_eq (by unfold U; ring)

end
end SuperPolyChar2.Part63.S94Ch3

#print axioms SuperPolyChar2.Part63.S94Ch3.gate_layer_reindex
#print axioms SuperPolyChar2.Part63.S94Ch3.cut_physical_minus_ideal
#print axioms SuperPolyChar2.Part63.S94Ch3.actual_error_minus_short_tags

#print axioms SuperPolyChar2.Part63.S94Ch3.physical_tag_in_crt

