import SuperPolyChar2.Part53LimitAssembly

/-! # Exact absolute binning identity and deterministic error propagation -/
namespace SuperPolyChar2.Part53AbsoluteBins
open Finset
open scoped Classical
noncomputable section

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]

def fibre (p : G →+ H) (a : H) : Finset G := univ.filter fun x => p x=a

def mass (p : G →+ H) (F : G → ℝ) (a : H) : ℝ := ∑ x∈fibre p a,F x

/-- Summing the shifted correlation over an entire additive residue bin
is exactly the convolution of the absolute class masses. There is no
pointwise shift equidistribution hypothesis in this step. -/
theorem exact_bin (p : G →+ H) (F W : G → ℝ) (c : H) :
    (∑ h∈fibre p c,∑ x,F x*W (x+h))=
      ∑ a,mass p F a * mass p W (a+c) := by
  classical
  have inner (x : G) : (∑ h∈fibre p c,W (x+h))=mass p W (p x+c) := by
    unfold mass
    refine sum_bij' (fun h _ => x+h) (fun y _ => y-x) ?_ ?_ ?_ ?_ ?_
    · intro h hh
      have hpc := (mem_filter.mp hh).2
      exact mem_filter.mpr ⟨mem_univ _,by rw [map_add,hpc]⟩
    · intro y hy
      have hpc := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _,by rw [map_sub,hpc,add_sub_cancel_left]⟩
    · intro h _
      exact add_sub_cancel_left _ _
    · intro y _
      simpa only [add_comm] using sub_add_cancel y x
    · intro h _
      rfl
  rw [sum_comm]
  simp_rw [←mul_sum,inner]
  rw [←sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=p) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro a _
  unfold mass fibre
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

/-- Absolute error of the bin mass product, allowing the rough signed
mass and its main term to have either sign. -/
theorem absolute_product_error {I : Type*} (S : Finset I)
    (a b u v : I → ℝ) {e f : ℝ}
    (ha : ∀ i∈S, |a i-u i|≤e) (hb : ∀ i∈S, |b i-v i|≤f) :
    |(∑ i∈S,a i*b i)-(∑ i∈S,u i*v i)| ≤
      e*(∑ i∈S,|b i|)+f*(∑ i∈S,|u i|) := by
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [show a i*b i-u i*v i=(a i-u i)*b i+u i*(b i-v i) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,mul_comm f]
  exact add_le_add (mul_le_mul_of_nonneg_right (ha i hi) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hb i hi) (abs_nonneg _))

/-- At one prime field factor the forbidden reduced residues are zero
and minus the shift. For a binary linear place and nonzero shift this
gives an empty admissible box, not a small positive main term. -/
theorem local_units_pair_count {F : Type*} [Field F] [Fintype F] (h : F) :
    ((univ : Finset F).filter (fun x => x≠0 ∧ x+h≠0)).card =
      Fintype.card F-(if h=0 then 1 else 2) := by
  classical
  have equal : (univ : Finset F).filter (fun x => x≠0 ∧ x+h≠0) =
      ((univ : Finset F).erase 0).erase (-h) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_erase]
    have flip : x+h≠0 ↔ x≠ -h := not_congr eq_neg_iff_add_eq_zero.symm
    rw [flip]
    tauto
  rw [equal]
  by_cases hn : h=0
  · simp [hn,card_erase_of_mem]
  · have mem : -h ∈ (univ : Finset F).erase 0 := mem_erase.mpr ⟨neg_ne_zero.mpr hn,mem_univ _⟩
    rw [card_erase_of_mem mem,card_erase_of_mem (mem_univ (0:F)),card_univ,ite_eq_right hn]
    omega

end
end SuperPolyChar2.Part53AbsoluteBins
#print axioms SuperPolyChar2.Part53AbsoluteBins.exact_bin
#print axioms SuperPolyChar2.Part53AbsoluteBins.absolute_product_error
#print axioms SuperPolyChar2.Part53AbsoluteBins.local_units_pair_count
