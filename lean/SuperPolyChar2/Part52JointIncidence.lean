import SuperPolyChar2.Part52SieveDivision
import SuperPolyChar2.Part33aSelberg1DApModQ

/-! # Exact mixed divisibility moments on the long monic layer -/
namespace SuperPolyChar2.Part52JointIncidence

open Polynomial Finset Char2Chowla.Part27a1 Part33a Part52SieveDivision
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

omit [Fintype K] in
/-- A common sieve factor excludes the joint event when it does not
divide the shift. -/
theorem incompatible {p d c U h F : K[X]}
    (pd : p∣d) (pc : p∣c) (hh : ¬ p∣h) :
    ¬ (d∣F ∧ c∣U*F+h) := by
  rintro ⟨x,y⟩
  apply hh
  have H := dvd_sub (pc.trans y) (dvd_mul_of_dvd_right (pd.trans x) U)
  rwa [add_sub_cancel_left] at H

/-- For disjoint squarefree supports the mixed event has exactly the
uniform CRT count. Squarefreeness is not needed for this incidence
statement, only the two coprimality conditions. -/
theorem compatible_count {d c U h : K[X]} {n : ℕ}
    (dm : d.Monic) (cm : c.Monic) (dc : IsCoprime d c) (uc : IsCoprime U c)
    (deg : d.natDegree+c.natDegree≤n) :
    ((univ : Finset (MonicDegK K n)).filter (fun F =>
      d∣F.val ∧ c∣U*F.val+h)).card = qK K^(n-(d.natDegree+c.natDegree)) := by
  obtain ⟨a,_,_,ha⟩ := inverse_residue (h := -h) uc
  obtain ⟨b,hb,_,_⟩ := inverse_residue (h := a) dc
  have cnd (F : MonicDegK K n) : (d∣F.val ∧ c∣U*F.val+h) ↔ d*c∣F.val-d*b := by
    rw [show (c∣U*F.val+h) ↔ c∣F.val-a by simpa only [sub_neg_eq_add] using ha F.val]
    exact (and_comm.trans (crt_class dc hb))
  have eq : ((univ : Finset (MonicDegK K n)).filter
      (fun F => d∣F.val ∧ c∣U*F.val+h)) =
      (univ.filter (fun F : MonicDegK K n => d*c∣F.val-d*b)) := by
    ext F
    simp only [mem_filter,mem_univ,true_and]
    exact cnd F
  rw [eq]
  have de : (d*c).natDegree=d.natDegree+c.natDegree :=
    natDegree_mul dm.ne_zero cm.ne_zero
  have H := card_monicDegK_ap_dvd (N:=n) (Q:=1) (C:=-(d*b)) (dm.mul cm)
    isCoprime_one_left (de ▸ deg)
  simpa only [one_mul,←sub_eq_add_neg,de] using H

end SuperPolyChar2.Part52JointIncidence
#print axioms SuperPolyChar2.Part52JointIncidence.compatible_count
