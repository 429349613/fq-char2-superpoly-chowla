import SuperPolyChar2.Part64Trace

/-! For a genuine full-degree monic target H, subtraction carries the
shorter monic box exactly onto the prescribed depth-one stratum. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Part46f Part46h1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
variable {n : ℕ} {H : K[X]}

theorem trace_reflect_mem (hn : 0<n) (hm : H.Monic) (hd : H.natDegree=n)
    {F : K[X]} (hF : F∈monics K (n-1)) :
    H-F∈traceStratum K n (coeffTrace H-1) := by
  obtain ⟨fm, fd⟩ := mem_monic_layer.mp hF
  have hle : (H-F).natDegree≤n := (natDegree_sub_le _ _).trans (by rw [hd, fd]; omega)
  have hc : (H-F).coeff n=1 := by
    have hh := hm.coeff_natDegree
    have hfz : F.coeff n=0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hd] at hh
    rw [coeff_sub, hh, hfz, sub_zero]
  have hg := natDegree_eq_of_le_of_coeff_ne_zero hle (hc ▸ one_ne_zero)
  have hz : F.coeff (n-1)=1 := by simpa only [fd] using fm.coeff_natDegree
  refine mem_traceStratum.mpr ⟨monic_of_natDegree_le_of_coeff_eq_one _ hle hc, hg, ?_⟩
  rw [coeffTrace_eq_coeff (by omega : 0<(H-F).natDegree), hg,
    coeffTrace_eq_coeff (by omega : 0<H.natDegree), hd, coeff_sub, hz]

theorem trace_unreflected_mem (hn : 0<n) (hm : H.Monic) (hd : H.natDegree=n)
    {G : K[X]} (hG : G∈traceStratum K n (coeffTrace H-1)) :
    H-G∈monics K (n-1) := by
  obtain ⟨gm, gd, ga⟩ := mem_traceStratum.mp hG
  have hle : (H-G).natDegree≤n-1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => ?_)
    rw [coeff_sub]
    by_cases eq : k=n
    · subst k
      rw [← hd, hm.coeff_natDegree, hd, ← gd, gm.coeff_natDegree, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree<k),
        coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree<k), sub_zero]
  have hc : (H-G).coeff (n-1)=1 := by
    rw [coeffTrace_eq_coeff (by omega : 0<G.natDegree), gd,
      coeffTrace_eq_coeff (by omega : 0<H.natDegree), hd] at ga
    rw [coeff_sub, ga]
    abel
  exact mem_monic_layer.mpr ⟨monic_of_natDegree_le_of_coeff_eq_one _ hle hc,
    natDegree_eq_of_le_of_coeff_ne_zero hle (hc ▸ one_ne_zero)⟩

/-- Arbitrary finite sums transport through the exact reflected stratum,
not an approximate counting lemma or an average over unknown h. -/
theorem trace_reflect_sum {A : Type*} [AddCommMonoid A] (hn : 0<n) (hm : H.Monic)
    (hd : H.natDegree=n) (f : K[X] → A) :
    (∑ F∈monics K (n-1), f (H-F)) = ∑ G∈traceStratum K n (coeffTrace H-1), f G := by
  exact sum_bij' (fun F _ => H-F) (fun G _ => H-G)
    (fun _ hF => trace_reflect_mem hn hm hd hF)
    (fun _ hG => trace_unreflected_mem hn hm hd hG)
    (fun _ _ => sub_sub_cancel _ _)
    (fun _ _ => sub_sub_cancel _ _) (fun _ _ => rfl)

variable [CharP K 2]

theorem trace_reflect_add_mem (hn : 0<n) (hm : H.Monic) (hd : H.natDegree=n)
    {F : K[X]} (hF : F∈monics K (n-1)) :
    F+H∈traceStratum K n (coeffTrace H-1) := by
  simpa only [CharTwo.sub_eq_add, add_comm H] using trace_reflect_mem hn hm hd hF

theorem trace_unreflected_add_mem (hn : 0<n) (hm : H.Monic) (hd : H.natDegree=n)
    {G : K[X]} (hG : G∈traceStratum K n (coeffTrace H-1)) :
    G+H∈monics K (n-1) := by
  simpa only [CharTwo.sub_eq_add, add_comm H] using trace_unreflected_mem hn hm hd hG

theorem trace_reflect_add_sum {A : Type*} [AddCommMonoid A] (hn : 0<n) (hm : H.Monic)
    (hd : H.natDegree=n) (f : K[X] → A) :
    (∑ F∈monics K (n-1), f (F+H)) = ∑ G∈traceStratum K n (coeffTrace H-1), f G := by
  simpa only [CharTwo.sub_eq_add, add_comm H] using trace_reflect_sum hn hm hd f

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.trace_reflect_mem
#print axioms SuperPolyChar2.Part64.trace_unreflected_mem
#print axioms SuperPolyChar2.Part64.trace_reflect_sum
#print axioms SuperPolyChar2.Part64.trace_reflect_add_mem
#print axioms SuperPolyChar2.Part64.trace_unreflected_add_mem
#print axioms SuperPolyChar2.Part64.trace_reflect_add_sum
