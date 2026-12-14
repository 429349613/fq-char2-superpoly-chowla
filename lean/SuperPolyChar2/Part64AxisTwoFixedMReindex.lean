
import SuperPolyChar2.Part64AxisTwoAlgebra
import SuperPolyChar2.Part63CompactAxisCovariance

/-!
# P6: fixed-M, all-D comparison before regrouping the long moduli

The cofactor box on the A side only sees H modulo M. Changing H to a
single lower-degree lift h with M | h-H changes neither this box nor
the conductor values. The witness mask is treated separately.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK
set_option maxHeartbeats 620000

omit [CharP K 2] in
def axisTwoARows (M D H : K[X]) (b : ℕ) : Finset (MonicDegK K b) :=
  univ.filter fun A => M ∣ D*A.val+H

omit [Fintype K] [CharP K 2] in
theorem axisTwo_congruence_stable {M D H h A : K[X]} (hh : M∣h-H) :
    M∣D*A+H ↔ M∣D*A+h := by
  constructor
  · intro ha
    convert dvd_add ha hh using 1
    ring
  · intro ha
    convert dvd_sub ha hh using 1
    ring

omit [Fintype K] in
theorem axisTwo_native_E_dvd {M D h : K[X]} (dm : D.Monic) (hc : IsCoprime M D) :
    M ∣ D*(compactAxisLift M h D).2+h := by
  unfold compactAxisLift
  rw [dite_eq_left (show D.Monic ∧ IsCoprime M D from ⟨dm,hc⟩)]
  have eq := (compact_axis_lift_exists dm hc h).choose_spec.2
  use (compact_axis_lift_exists dm hc h).choose.1
  linear_combination eq+CharTwo.add_self_eq_zero h

/-- Translate the actual legal A's to the entire native monic X box;
no restriction on the top coefficient of A remains. -/
theorem axisTwo_A_native_row {M D h H : K[X]} {d e a : ℕ}
    (mm : M.Monic) (md : M.natDegree=e) (hd : IsMonicOfDegree D d)
    (hc : IsCoprime M D) (hh : h.degree < ((e+d+a:ℕ):WithBot ℕ)) (hmod : M∣h-H)
    {V : Type*} [AddCommMonoid V] (f : K[X]→V) :
    (∑ A∈axisTwoARows M D H (e+a),f A.val) =
      ∑ X₀ : MonicDegK K a, f (M*X₀.val+(compactAxisLift M h D).2) := by
  let E := (compactAxisLift M h D).2
  have ht : h.degree < ((M.natDegree+d+a:ℕ):WithBot ℕ) := by rwa [md]
  have he : E.degree < ((e+a:ℕ):WithBot ℕ) := by
    simpa only [E,md] using (compact_axis_lift_stats mm hd hc ht).2.2
  have Ediv : M∣D*E+h := axisTwo_native_E_dvd hd.monic hc
  let Aof (X₀ : MonicDegK K a) : MonicDegK K (e+a) := by
    have mX := mm.mul X₀.property.1
    have dX : (M*X₀.val).natDegree=e+a := by rw [mm.natDegree_mul X₀.property.1,md,X₀.property.2]
    have he' : E.degree < (M*X₀.val).degree := by rwa [degree_eq_natDegree mX.ne_zero,dX]
    exact ⟨M*X₀.val+E,mX.add_of_left he',(natDegree_add_eq_left_of_degree_lt he').trans dX⟩
  symm
  refine sum_bij (fun X₀ _ => Aof X₀) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro X₀ _
    apply mem_filter.mpr
    refine ⟨mem_univ _,(axisTwo_congruence_stable (D:=D) hmod).mpr ?_⟩
    change M∣D*(M*X₀.val+E)+h
    have hdvd : M∣D*(M*X₀.val) :=
      (dvd_mul_right M X₀.val).trans (dvd_mul_left (M*X₀.val) D)
    exact (dvd_add hdvd Ediv).trans (dvd_of_eq (by ring))
  · intro X₀ _ Y₀ _ e
    have h : (Aof X₀).val=(Aof Y₀).val := congrArg Subtype.val e
    change M*X₀.val+E=M*Y₀.val+E at h
    exact Subtype.ext (mul_left_cancel₀ mm.ne_zero (add_right_cancel h))
  · intro A hA
    have h1 := (axisTwo_congruence_stable (D:=D) hmod).mp (mem_filter.mp hA).2
    have h2 : M∣A.val-E := by
      apply hc.dvd_of_dvd_mul_left
      convert dvd_sub h1 Ediv using 1
      ring
    obtain ⟨X₀,hX⟩ := h2
    have hE' : (-E).degree < A.val.degree := by
      rw [degree_neg,degree_eq_natDegree A.property.1.ne_zero,A.property.2]
      exact he
    have hm : (M*X₀).Monic := by
      rw [←hX,sub_eq_add_neg]
      exact A.property.1.add_of_left hE'
    have hXm := mm.of_mul_monic_left hm
    have deg : (M*X₀).natDegree=e+a := by
      rw [←hX,sub_eq_add_neg,natDegree_add_eq_left_of_degree_lt hE',A.property.2]
    have xd : X₀.natDegree=a := by rw [mm.natDegree_mul hXm,md] at deg; omega
    refine ⟨⟨X₀,hXm,xd⟩,mem_univ _,Subtype.ext ?_⟩
    change M*X₀+E=A.val
    linear_combination -hX

omit [Fintype K] [CharP K 2] in
theorem axisTwo_small_coprime_prime {h F : K[X]} (hi : Irreducible h)
    (hn : F≠0) (hd : F.natDegree < h.natDegree) :
    IsCoprime F h := (hi.coprime_iff_not_dvd.mpr
      (fun dv => (not_le_of_gt hd) (natDegree_le_of_dvd dv hn))).symm

omit [CharP K 2] in
/-- The subset relation is in the correct direction for nonnegative
Bessel errors. No assumption about overlap of prime factors is made
between the original H and the chosen lower-degree prime. -/
theorem axisTwo_short_side_subset {M H h : K[X]} {d : ℕ} (hm : M.Monic)
    (hi : Irreducible h) (dsmall : d < h.natDegree) (msmall : M.natDegree < h.natDegree) :
    compactShortSide M H d ⊆ compactShortSide M h d := by
  intro D hD
  obtain ⟨dm,hc,_⟩ := compactShortSide_mem.mp hD
  exact compactShortSide_mem.mpr ⟨dm,hc,
    (axisTwo_small_coprime_prime hi hm.ne_zero msmall).mul_left
      (axisTwo_small_coprime_prime hi dm.monic.ne_zero (dm.natDegree_eq.symm ▸ dsmall))⟩

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.axisTwo_A_native_row
#print axioms SuperPolyChar2.Part64.axisTwo_short_side_subset
