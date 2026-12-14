
import SuperPolyChar2.Part64AxisTwoClasses
import SuperPolyChar2.Part63CompactAxisCollision

/-!
# Orientation 2: common B-coordinate, actual lifted A, and collisions

The determinant is proved nonzero modulo the first squarefree Q. This
is stronger than needing a rational-function representation.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK
set_option maxHeartbeats 700000

omit [Fintype K] [CharP K 2] in
theorem axisTwo_Top_translate (D b : K[X]) (a : ℕ) (t : K) (Z : K[X]) :
    axisTwoB D b a (t+1) Z = (b+D*axisTwoTop a t)+D*(X^a+Z) := by
  unfold axisTwoB axisTwoTop
  rw [C_add,C_1]
  ring

omit [Fintype K] in
/-- The actual A-coordinate on a class is M times a single shared
monic coordinate plus its row-dependent lower intercept. -/
theorem axisTwo_A_intercept {M D H : K[X]} {e d a n : ℕ}
    (mm : M.Monic) (dm : D.Monic) (mh : H.Monic) (hc : IsCoprime M D)
    (me : M.natDegree=e) (dd : D.natDegree=d) (hn : H.natDegree=n)
    (sz : e+d+a+1=n) (Z : K[X]) :
    let b := axisTwoBStar M H D
    let t := H.nextCoeff+M.nextCoeff+D.nextCoeff
    let B₀ := b+D*axisTwoTop a t
    let E := (M*B₀+H)/ₘ D
    let B := axisTwoB D b a (t+1) Z
    let A := (M*B+H)/ₘ D
    (D*E=M*B₀+H) ∧ E.degree < ((e+a:ℕ):WithBot ℕ) ∧
      A=M*(X^a+Z)+E := by
  intro b t B₀ E B A
  have h0 : D∣M*b+H := (axisTwo_B_star_spec dm hc).2
  have h1 : D∣M*B₀+H := by
    have dd' : D∣M*(D*axisTwoTop a t) :=
      (dvd_mul_right D (axisTwoTop a t)).trans (dvd_mul_left _ M)
    exact (dvd_add dd' h0).trans (dvd_of_eq (by unfold B₀;ring))
  have e1 : D*E=M*B₀+H := by
    have h := modByMonic_add_div (M*B₀+H) D
    rw [(modByMonic_eq_zero_iff_dvd dm).mpr h1,zero_add] at h
    exact h
  have hb : B=B₀+D*(X^a+Z) := axisTwo_Top_translate D b a t Z
  have h2 : D∣M*B+H := by
    rw [hb]
    have d0 : D∣M*(D*(X^a+Z)) :=
      (dvd_mul_right D (X^a+Z)).trans (dvd_mul_left _ M)
    exact (dvd_add d0 h1).trans (dvd_of_eq (by ring))
  have aE : D*A=M*B+H := by
    have h := modByMonic_add_div (M*B+H) D
    rw [(modByMonic_eq_zero_iff_dvd dm).mpr h2,zero_add] at h
    exact h
  have shift := axisTwo_adjusted_shift_low dm mm mh dd me hn sz
  have low : (H+(M*D)*axisTwoTop a t).degree < ((e+d+a:ℕ):WithBot ℕ) := by
    change (H+(M*D)*axisTwoTop a t).degree < ((n-1:ℕ):WithBot ℕ) at shift
    rwa [show n-1=e+d+a by omega] at shift
  have db : b.degree < (d:WithBot ℕ) := by
    have h := (axisTwo_B_star_spec (H:=H) dm hc).1
    rwa [degree_eq_natDegree dm.ne_zero,dd] at h
  have mb : (M*b).degree < ((e+d+a:ℕ):WithBot ℕ) := by
    rw [degree_mul,degree_eq_natDegree mm.ne_zero,me]
    have hg : ((e:ℕ):WithBot ℕ)+b.degree < (e:WithBot ℕ)+(d:WithBot ℕ) :=
      WithBot.add_lt_add_left (WithBot.coe_ne_bot) db
    exact hg.trans_le (by norm_cast; omega)
  have ED : E.degree < ((e+a:ℕ):WithBot ℕ) := by
    by_cases z : E=0
    · simp [z]
    have hde : (D*E).degree < ((e+d+a:ℕ):WithBot ℕ) := by
      rw [e1,show M*B₀+H = M*b+(H+(M*D)*axisTwoTop a t) by unfold B₀;ring]
      exact (degree_add_le ..).trans_lt (max_lt mb low)
    rw [degree_eq_natDegree (mul_ne_zero dm.ne_zero z),natDegree_mul dm.ne_zero z,dd] at hde
    rw [degree_eq_natDegree z]
    have dn : d+E.natDegree<e+d+a := by exact_mod_cast hde
    exact_mod_cast (show E.natDegree<e+a by omega)
  refine ⟨e1,ED,mul_left_cancel₀ dm.ne_zero ?_⟩
  rw [aE,hb]
  linear_combination -e1

omit [Fintype K] in
theorem axisTwo_cross_numerator {s Q₀ Q₁ D H B₀ E₀ E₁ π : K[X]}
    (h₀ : D*E₀=s^2*Q₀*B₀+H) (h₁ : D*E₁=s^2*Q₁*B₀+H) :
    D*(π*(Q₁*E₀+Q₀*E₁))=π*H*(Q₀+Q₁) := by
  linear_combination (π*Q₁)*h₀+(π*Q₀)*h₁+(π*s^2*Q₀*Q₁)*CharTwo.add_self_eq_zero B₀

def axisTwoCollision (s Q₀ Q₁ E₀ E₁ π : K[X]) (j k : ℕ) : Finset (MonicDegK K k) :=
  univ.filter fun U => ∃ P∈monicIrredFinsetK K j, ¬P∣s^2*Q₀ ∧
    P∣longConductor π s Q₀ E₀ U.val ∧ P∣longConductor π s Q₁ E₁ U.val

/-- This joint witness bound is proved on the full shared U layer after
the trace grouping. It requires only the first genuine conductor
congruence for nonvanishing, never a pointwise assumption on W. -/
theorem axisTwo_collision_bound {s Q₀ Q₁ E₀ E₁ π D H B₀ : K[X]} {t r k a j : ℕ}
    (hs : s.Monic) (q₀ : IsMonicOfDegree Q₀ t) (q₁ : IsMonicOfDegree Q₁ t)
    (pp : IsMonicOfDegree π r) (rad : Squarefree Q₀) (cp : IsCoprime Q₀ π)
    (ch : IsCoprime Q₀ H) (ne : Q₀≠Q₁) (ae₀ : D*E₀=s^2*Q₀*B₀+H)
    (d₀ : E₀.degree<((2*s.natDegree+t+a:ℕ):WithBot ℕ))
    (d₁ : E₁.degree<((2*s.natDegree+t+a:ℕ):WithBot ℕ))
    (kr : r+a=2*k+1) (hj : 0<j) (hjk : j≤k) :
    (axisTwoCollision s Q₀ Q₁ E₀ E₁ π j k).card≤
      (t+(s.natDegree+t+k))/j * qK K^(k-j) := by
  let Dlt := Q₁*axisD (π*Q₀) E₀-Q₀*axisD (π*Q₁) E₁
  have hne : Dlt≠0 := longConductor_offdiag_ne E₁ ae₀ q₀ q₁ ne rad cp ch
  let U₀ : MonicDegK K k := ⟨X^k,monic_X_pow k,natDegree_X_pow k⟩
  have c₀ := compact_axis_conductor_degree hs q₀.monic pp U₀ kr
    (by rw [q₀.natDegree_eq]; exact d₀)
  have c₁ := compact_axis_conductor_degree hs q₁.monic pp U₀ kr
    (by rw [q₁.natDegree_eq]; exact d₁)
  have de : Dlt.natDegree≤t+(s.natDegree+t+k) := by
    have split : Dlt=Q₁*longConductor π s Q₀ E₀ U₀.val-
        Q₀*longConductor π s Q₁ E₁ U₀.val := by unfold Dlt longConductor;ring
    rw [split]
    apply (natDegree_sub_le _ _).trans
    rw [q₁.monic.natDegree_mul c₀.monic,q₀.monic.natDegree_mul c₁.monic,
      c₀.natDegree_eq,c₁.natDegree_eq,q₀.natDegree_eq,q₁.natDegree_eq,max_self]
  let R := ((monicIrredFinsetK K j).filter (fun P => P∣Dlt)).filter (fun P => ¬P∣s^2*Q₀)
  let T (P : K[X]) := (univ : Finset (MonicDegK K k)).filter
    fun U => P∣longConductor π s Q₀ E₀ U.val
  have hR : R.card≤(t+(s.natDegree+t+k))/j :=
    (card_filter_le ..).trans ((Part33a.card_irred_dvd_le hne hj).trans (Nat.div_le_div_right de))
  have hT (P : K[X]) (hP : P∈R) : (T P).card=qK K^(k-j) := by
    obtain ⟨hπP,hnot⟩ := mem_filter.mp hP
    obtain ⟨pm,pd,pi⟩ := mem_monicIrredFinsetK.mp (mem_filter.mp hπP).1
    have co : IsCoprime (s*Q₀) P := by
      apply IsCoprime.symm
      apply pi.coprime_iff_not_dvd.mpr
      intro hb
      apply hnot
      rw [sq,mul_assoc]
      exact dvd_mul_of_dvd_right hb s
    unfold T longConductor
    rw [Part33a.card_monicDegK_ap_dvd pm co (pd.le.trans hjk),pd]
  have sub : axisTwoCollision s Q₀ Q₁ E₀ E₁ π j k ⊆ R.biUnion T := by
    intro U hU
    obtain ⟨P,hP,hd,hu,hv⟩ := (mem_filter.mp hU).2
    have hp : P∣Dlt := longConductor_shared_dvd hu hv
    exact mem_biUnion.mpr ⟨P,mem_filter.mpr ⟨mem_filter.mpr ⟨hP,hp⟩,hd⟩,
      mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl hT,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hR

end
end SuperPolyChar2.Part64
#print axioms SuperPolyChar2.Part64.axisTwo_A_intercept
#print axioms SuperPolyChar2.Part64.axisTwo_cross_numerator
#print axioms SuperPolyChar2.Part64.axisTwo_collision_bound
