
import SuperPolyChar2.Part64AxisTwoAlgebra

/-! Part64 Orientation 2: exact simultaneous finite residue / trace classes. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 600000

omit [Fintype K] [CharP K 2] in
theorem axisTwo_add_low_monic {F Z : K[X]} {b : ℕ} (fm : F.Monic) (fd : F.natDegree=b)
    (hb : 0 < b) (hz : Z.degree < ((b-1:ℕ):WithBot ℕ)) :
    (Z+F).Monic ∧ (Z+F).natDegree=b ∧ (Z+F).nextCoeff=F.nextCoeff := by
  have hlt : Z.degree < F.degree := by
    rw [degree_eq_natDegree fm.ne_zero,fd]
    exact hz.trans_le (by exact_mod_cast Nat.sub_le b 1)
  have d : (Z+F).natDegree=b :=
    (natDegree_eq_of_degree_eq (degree_add_eq_right_of_degree_lt hlt)).trans fd
  refine ⟨fm.add_of_right hlt,d,?_⟩
  rw [nextCoeff_of_natDegree_pos (by omega : 0 < (Z+F).natDegree),
    nextCoeff_of_natDegree_pos (by omega : 0 < F.natDegree),d,fd,coeff_add,
      coeff_eq_zero_of_degree_lt hz,zero_add]

omit [CharP K 2] in
def axisTwoClass {d : ℕ} (D : MonicDegK K d) (u : degreeLT K d) (t : K) (b : ℕ) :
    Finset (MonicDegK K b) :=
  (compactQClass D u b).filter (fun Q => Q.val.nextCoeff=t)

omit [Fintype K] in
theorem axisTwo_profile_from_box {d b : ℕ} (db : d < b)
    (D : MonicDegK K d) (u : degreeLT K d) (t : K) (Z : degreeLT K (b-d-1)) :
    let Y := axisTwoTop (b-d-1) (t+D.val.nextCoeff)+Z.val
    let Q := u.val+D.val*Y
    Q.Monic ∧ Q.natDegree=b ∧ Q.nextCoeff=t := by
  intro Y Q
  have ⟨ym,yd,yt⟩ := axisTwo_top_add_low (t+D.val.nextCoeff) (mem_degreeLT.mp Z.property)
  have ym' : Y.Monic := ym
  have yd' : Y.natDegree=b-d := by change Y.natDegree=b-d-1+1 at yd; omega
  have ft : (D.val*Y).nextCoeff=t := by
    rw [D.property.1.nextCoeff_mul ym',show Y.nextCoeff=t+D.val.nextCoeff from yt]
    linear_combination CharTwo.add_self_eq_zero D.val.nextCoeff
  have Fm := D.property.1.mul ym'
  have Fd : (D.val*Y).natDegree=b := by
    rw [D.property.1.natDegree_mul ym',D.property.2,yd']
    omega
  have hsmall : u.val.degree < ((b-1:ℕ):WithBot ℕ) :=
    (mem_degreeLT.mp u.property).trans_le (by exact_mod_cast (show d≤b-1 by omega))
  exact ⟨(axisTwo_add_low_monic Fm Fd (by omega) hsmall).1,
    (axisTwo_add_low_monic Fm Fd (by omega) hsmall).2.1,
      (axisTwo_add_low_monic Fm Fd (by omega) hsmall).2.2.trans ft⟩

/-- An actual modulus/trace class is an affine box, including D=1.
The trace remains an independent condition exactly when d < b. -/
theorem axisTwo_class_iff {d b : ℕ} (db : d < b)
    (D : MonicDegK K d) (u : degreeLT K d) (t : K) (Q : MonicDegK K b) :
    Q∈axisTwoClass D u t b ↔ ∃ Z : degreeLT K (b-d-1),
      Q.val = u.val+D.val*(axisTwoTop (b-d-1) (t+D.val.nextCoeff)+Z.val) := by
  constructor
  · intro hs
    have ht := (mem_filter.mp hs).2
    have hd := (mem_filter.mp (mem_filter.mp hs).1).2
    obtain ⟨Y,he⟩ := hd
    have hsmall : (-u.val).degree < ((b-1:ℕ):WithBot ℕ) := by
      rw [degree_neg]
      exact (mem_degreeLT.mp u.property).trans_le (by exact_mod_cast (show d≤b-1 by omega))
    obtain ⟨fm,fd,ft⟩ := axisTwo_add_low_monic Q.property.1 Q.property.2 (by omega : 0 < b) hsmall
    have eq : -u.val+Q.val=D.val*Y := by linear_combination he
    rw [eq] at fm fd ft
    have ym := D.property.1.of_mul_monic_left fm
    have yd : Y.natDegree=b-d-1+1 := by
      rw [D.property.1.natDegree_mul ym,D.property.2] at fd
      omega
    have yt : Y.nextCoeff=t+D.val.nextCoeff := by
      rw [D.property.1.nextCoeff_mul ym,ht] at ft
      linear_combination ft-CharTwo.add_self_eq_zero D.val.nextCoeff
    obtain ⟨Z,hZ⟩ := axisTwo_top_exact (t+D.val.nextCoeff) ym yd yt
    refine ⟨Z,?_⟩
    exact (show Q.val=u.val+D.val*Y by linear_combination he).trans (by rw [hZ])
  · rintro ⟨Z,hZ⟩
    have ht := (axisTwo_profile_from_box db D u t Z).2.2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [hZ,add_sub_cancel_left]
      exact dvd_mul_right ..
    · rw [hZ]
      exact ht

theorem axisTwo_class_card {d b : ℕ} (db : d < b)
    (D : MonicDegK K d) (u : degreeLT K d) (t : K) :
    (axisTwoClass D u t b).card=qK K^(b-d-1) := by
  let a := b-d-1
  let f (Z : degreeLT K a) : MonicDegK K b :=
    ⟨u.val+D.val*(axisTwoTop a (t+D.val.nextCoeff)+Z.val),
      (axisTwo_profile_from_box db D u t Z).1,(axisTwo_profile_from_box db D u t Z).2.1⟩
  rw [← card_degreeLTK (K:=K) a,← card_univ]
  symm
  refine card_bij (fun Z _=>f Z) ?_ ?_ ?_
  · intro Z _
    exact (axisTwo_class_iff db D u t (f Z)).mpr ⟨Z,rfl⟩
  · intro Z _ Z' _ h
    have e := congrArg (fun A : MonicDegK K b => A.val) h
    change u.val+D.val*(axisTwoTop a (t+D.val.nextCoeff)+Z.val)=
      u.val+D.val*(axisTwoTop a (t+D.val.nextCoeff)+Z'.val) at e
    exact Subtype.ext (add_left_cancel (mul_left_cancel₀ D.property.1.ne_zero (add_left_cancel e)))
  · intro Q hQ
    obtain ⟨Z,hZ⟩ := (axisTwo_class_iff db D u t Q).mp hQ
    exact ⟨Z,mem_univ _,Subtype.ext hZ.symm⟩

omit [CharP K 2] in
/-- This is the grouping step, deliberately separate from the upstream
fixed-M Bessel estimate on the unrestricted admissible D layer. -/
theorem axisTwo_class_sum {V : Type*} [AddCommMonoid V] {d b : ℕ}
    (D : MonicDegK K d) (f : MonicDegK K b → V) :
    (∑ u : degreeLT K d,∑ t : K,∑ Q∈axisTwoClass D u t b,f Q) = ∑ Q,f Q := by
  rw [←compact_Q_class_sum D f]
  apply sum_congr rfl
  intro u _
  exact sum_fiberwise_of_maps_to (fun (Q : MonicDegK K b) (_ : Q∈compactQClass D u b) =>
    mem_univ (Q.val.nextCoeff)) f

omit [Fintype K] [CharP K 2] in
theorem axisTwo_B_star_spec {M H D : K[X]} (dm : D.Monic) (co : IsCoprime M D) :
    (axisTwoBStar M H D).degree < D.degree ∧ D∣M*(axisTwoBStar M H D)+H := by
  unfold axisTwoBStar compactAxisLift
  rw [dite_eq_left (show D.Monic ∧ IsCoprime M D from ⟨dm,co⟩)]
  obtain ⟨hdeg,hdiv⟩ := (compact_axis_lift_exists dm co H).choose_spec
  exact ⟨hdeg,⟨_,hdiv.symm⟩⟩

omit [Fintype K] [CharP K 2] in
theorem axisTwo_B_congruence {M H D B : K[X]} (dm : D.Monic) (co : IsCoprime M D) :
    D∣M*B+H ↔ D∣B-axisTwoBStar M H D := by
  let b := axisTwoBStar M H D
  have hb := (axisTwo_B_star_spec (H:=H) dm co).2
  constructor
  · intro e
    apply co.symm.dvd_of_dvd_mul_left
    have h := dvd_sub e hb
    convert h using 1; ring
  · intro e
    have he := dvd_add (dvd_mul_of_dvd_right e M) hb
    convert he using 1; ring

/-- The B-box in a fixed row is literally a trace-and-residue class on
the outer cofactor. No assumption of squarefreeness is used here. -/
theorem axisTwo_actual_B_class {n d e a : ℕ} {M H : K[X]}
    (D : MonicDegK K d) (mm : M.Monic) (co : IsCoprime M D.val)
    (room : e+d+a+1=n) (B : MonicDegK K (n-e)) :
    (D.val∣M*B.val+H ∧ (M*B.val).nextCoeff=H.nextCoeff+1) ↔
      ∃ Z : degreeLT K a, B.val=axisTwoB D.val (axisTwoBStar M H D.val) a
        (M.nextCoeff+H.nextCoeff+D.val.nextCoeff+1) Z.val := by
  have deg : d<n-e := by omega
  have da : n-e-d-1=a := by omega
  let c : degreeLT K d := ⟨axisTwoBStar M H D.val,by
    have h := (axisTwo_B_star_spec (H:=H) D.property.1 co).1
    apply mem_degreeLT.mpr
    rwa [degree_eq_natDegree D.property.1.ne_zero,D.property.2] at h⟩
  let t := M.nextCoeff+H.nextCoeff+1
  have ht : (M*B.val).nextCoeff=H.nextCoeff+1 ↔ B.val.nextCoeff=t := by
    rw [mm.nextCoeff_mul B.property.1]
    have e := CharTwo.add_self_eq_zero M.nextCoeff
    unfold t
    constructor
    · intro h
      linear_combination h-e
    · intro h
      linear_combination h+e
  have e : t+D.val.nextCoeff=M.nextCoeff+H.nextCoeff+D.val.nextCoeff+1 := by unfold t; ring
  rw [axisTwo_B_congruence D.property.1 co,ht]
  have cl := axisTwo_class_iff deg D c t B
  unfold axisTwoClass compactQClass at cl
  simp only [mem_filter,mem_univ,true_and] at cl
  rw [cl,da,e]
  rfl

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.axisTwo_class_card
#print axioms SuperPolyChar2.Part64.axisTwo_class_sum
#print axioms SuperPolyChar2.Part64.axisTwo_actual_B_class
