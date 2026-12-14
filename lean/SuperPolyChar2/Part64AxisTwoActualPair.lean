import SuperPolyChar2.Part64AxisTwoTruePair
import SuperPolyChar2.Part64AxisTwoPairEstimate

/-! Native signed unequal-row bound in the actual residue+trace classes. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J r a k m d e N b V R G₀ : ℕ} {H π : K[X]} {ρ : Fin J → ℕ}
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK
set_option maxHeartbeats 1600000

theorem axisTwo_actual_pair_bound (j₀ : Fin J) (hinj : Function.Injective ρ)
    (β : K[X]→ℂ) (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ)
    (s : MonicDegK K b) (D : MonicDegK K d) (u : degreeLT K d) (c : K)
    (F : Fin 2 → MonicDegK K (e-2*b))
    (hf : ∀ i,F i ∈ axisTwoClass D u c (e-2*b)) (hneq : F 0≠F 1)
    (hm : IsMonicOfDegree H (N+1)) (hn : e+d+a=N) (hb : 2*b ≤ e)
    (hp : IsMonicOfDegree π r) (hi : Irreducible π)
    (hrm : r+2*m=a+1) (hk : r+a=2*k+1)
    (hρ : ∀ i,6*R+2 ≤ ρ i ∧ 3*ρ i < m ∧ ρ i < r)
    (hρsum : (∑ i,ρ i)=e+r+V)
    (hR : 1 ≤ R) (hV : 6*R+2 ≤ V) (hRG : b+2*G₀ ≤ R/3)
    (hG₀ : (2*G₀+1)*8^(2*J+1) ≤ R) (hpoly : 8*N ≤ qK K^G₀)
    (hN : 2 ≤ N) (hL : ∀ T∈L D.val,T.Monic ∧ 2*T.natDegree ≤ R)
    {W G : ℝ} (hG : (∑ T∈L D.val,‖γ D.val T‖) ≤ G)
    (hW : ∀ (i : Fin 2) (U : MonicDegK K k), ‖axisTwoFrozen ρ β s.val (F i).val H D.val π a U‖ ≤ W) :
    |∑ Z : degreeLT K a,
      axisTwoActualJointRow ρ β (compactAxisShortTag L γ) s.val (fun i => (F i).val) H D.val π a Z.val|
      ≤ (qK K:ℝ)^a*(W^2*G^2*((qK K:ℝ)^G₀)⁻¹) := by
  let Q : Fin 2 → K[X] := fun i => (F i).val
  let E : Fin 2 → K[X] := fun i => axisTwoEReal s.val (Q i) H D.val a
  have Qd (i : Fin 2) : IsMonicOfDegree (Q i) (e-2*b) :=
    ⟨(F i).property.2,(F i).property.1⟩
  have neq : Q 0≠Q 1 := fun h => hneq (Subtype.ext h)
  have md (i : Fin 2) : (s.val^2*Q i).natDegree=e := by
    rw [(s.property.1.pow 2).natDegree_mul (Qd i).monic,natDegree_pow,
      s.property.2,(Qd i).natDegree_eq]
    omega
  by_cases good : ∀ i, (Squarefree (Q i) ∧ IsCoprime (s.val^2*Q i) D.val ∧
      IsCoprime ((s.val^2*Q i)*D.val) H) ∧ ¬π∣s.val^2*Q i
  · have tt (i : Fin 2) : (Q i).nextCoeff=c := (mem_filter.mp (hf i)).2
    have cong (i : Fin 2) : D.val∣Q i-u.val := (mem_filter.mp (mem_filter.mp (hf i)).1).2
    have cc (i : Fin 2) : D.val∣Q i-Q 0 := by
      have ee := dvd_sub (cong i) (cong 0)
      convert ee using 1
      ring
    have bb (i : Fin 2) : axisTwoB0 s.val (Q i) H D.val a=axisTwoB0 s.val (Q 0) H D.val a :=
      axisTwo_B0_class_const D.property.1 (good i).1.2.1 (cc i) ((tt i).trans (tt 0).symm)
    have Edata (i : Fin 2) := axisTwo_E_real_spec s.property.1 (Qd i).monic D.property.1 hm.monic
      (md i) D.property.2 hm.natDegree_eq (by omega : e+d+a+1=N+1) (good i).1.2.1 0
    have lift (i : Fin 2) : D.val*E i=s.val^2*Q i*axisTwoB0 s.val (Q 0) H D.val a+H := by
      change D.val*axisTwoEReal s.val (Q i) H D.val a=_
      rw [←bb i]
      exact (Edata i).1
    have Edeg (i : Fin 2) : (E i).degree < ((2*s.val.natDegree+(e-2*b)+a:ℕ):WithBot ℕ) := by
      have sx := s.property.2
      rw [show 2*s.val.natDegree+(e-2*b)+a=e+a by omega]
      exact (Edata i).2.1
    have qπ (i : Fin 2) : IsCoprime (Q i) π :=
      (hi.coprime_iff_not_dvd.mpr (fun h => (good i).2 (dvd_mul_of_dvd_right h _))).symm
    have hM (i : Fin 2) : IsCoprime (s.val^2*Q i) H := (good i).1.2.2.of_mul_left_left
    have qH (i : Fin 2) : IsCoprime (Q i) H := (hM i).of_mul_left_right
    have co (i : Fin 2) : IsCoprime (s.val^2*Q i) (E i) := by
      have x := (hM i).add_mul_left_right (axisTwoB0 s.val (Q 0) H D.val a)
      rw [add_comm,←lift i] at x
      exact x.of_mul_right_right
    let f := fun (i : Fin 2) (U : MonicDegK K k) => axisTwoFrozen ρ β s.val (Q i) H D.val π a U
    have sup (i : Fin 2) (U : MonicDegK K k) (h : f i U≠0) :
        (¬π∣s.val^2*Q i*(compactAxisSection π a U).val+E i) ∧
          axisDivisorCount ρ (s.val^2*Q i) (axisTwoPairC s.val Q E π U i)≠0 := by
      have z := axisTwo_frozen_support h
      exact ⟨z.2.2.2.2.1,z.2.2.2.2.2⟩
    have totals : (∑ i,ρ i)=2*s.val.natDegree+(e-2*b)+r+V := by
      have sx := s.property.2
      omega
    rw [axisTwo_actual_pair_fibre β L γ Q s.property.1 (fun i => (Qd i).monic) D.property.1
      hm.monic md D.property.2 hm.natDegree_eq hn hp hi.squarefree hrm hk]
    change |∑ U : MonicDegK K k,axisTwoCross f L γ D.val s.val Q E π a m U| ≤ _
    refine (axisTwo_pair_uniform j₀ hinj s.property.1 Qd neq hp hi Edeg
      (fun i => (good i).1.1) qπ qH lift co hrm hk hρ totals (by rw [s.property.2];omega)
      hR hV L γ hL f sup hW hG).trans ?_
    have hj := hρ j₀
    have hq : 2 ≤ qK K := Fintype.one_lt_card
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (compact_axis_pair_exponential hq hN (by omega) (by omega) (by omega)
        hG₀ (by omega) (by omega) (by rwa [s.property.2]) hpoly) (by positivity)) (by positivity)
  · push Not at good
    have z : ∃ i, ¬(Squarefree (Q i) ∧ IsCoprime (s.val^2*Q i) D.val ∧
        IsCoprime ((s.val^2*Q i)*D.val) H) ∨ π∣s.val^2*Q i := by
      obtain ⟨i,h⟩ := good
      exact ⟨i,by tauto⟩
    have k0 : (∑ Z : degreeLT K a,
      axisTwoActualJointRow ρ β (compactAxisShortTag L γ) s.val Q H D.val π a Z.val)=0 :=
      sum_eq_zero fun Z _ => axisTwo_actual_pair_zero β (compactAxisShortTag L γ) Q z Z.val
    change |(∑ Z : degreeLT K a,
      axisTwoActualJointRow ρ β (compactAxisShortTag L γ) s.val Q H D.val π a Z.val)| ≤ _
    rw [k0,abs_zero]
    positivity

end
end SuperPolyChar2.Part64
#print axioms SuperPolyChar2.Part64.axisTwo_actual_pair_bound
