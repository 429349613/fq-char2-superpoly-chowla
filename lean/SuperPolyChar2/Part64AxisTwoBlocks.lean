
import SuperPolyChar2.Part64AxisTwoClasses
import SuperPolyChar2.Part64AxisTwoFixedMMask

/-! Exact, trace-labelled outer Cauchy blocks for the genuine signed W term. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J : ℕ}
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 850000

def axisTwoBReal (s Q H D : K[X]) (a : ℕ) (Z : K[X]) : K[X] :=
  axisTwoB D (axisTwoBStar (s^2*Q) H D) a
    (Q.nextCoeff+H.nextCoeff+D.nextCoeff+1) Z

def axisTwoAReal (s Q H D : K[X]) (a : ℕ) (Z : K[X]) : K[X] :=
  ((s^2*Q)*axisTwoBReal s Q H D a Z+H)/ₘ D

def axisTwoBlockOuter (α : K[X] → ℂ) (s H D u : K[X]) (t : K) (a : ℕ) (Z : K[X]) : ℂ :=
  let B := axisTwoB D (axisTwoBStar (s^2*u) H D) a
    (t+H.nextCoeff+D.nextCoeff+1) Z
  if IsCoprime B H then α B else 0

def axisTwoSignedRow (ρ : Fin J → ℕ) (r : ℕ) (α β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s Q H D : K[X]) (a : ℕ) (Z : K[X]) : ℂ :=
  let M := s^2*Q
  let B := axisTwoBReal s Q H D a Z
  let A := axisTwoAReal s Q H D a Z
  if Squarefree Q ∧ IsCoprime M D ∧ IsCoprime (M*D) H then
    (if IsCoprime B H then α B else 0) *
      (β M * (muK A:ℂ) * tag D A * axisTwoWeight ρ r s Q H A)
  else 0

def axisTwoSignedQ (ρ : Fin J → ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s Q H D : K[X]) (a : ℕ) (Z π : K[X]) : ℂ :=
  let M := s^2*Q
  let A := axisTwoAReal s Q H D a Z
  if Squarefree Q ∧ IsCoprime M D ∧ IsCoprime (M*D) H then
    β M * (muK A:ℂ) * tag D A *
      (if π∣M*A*H then 0 else axisDivisorCount ρ M (axisD (π*Q) A)) /
        (compactWitnessDensity ρ M:ℂ)
  else 0

theorem axisTwo_signed_block_row {d b : ℕ} (ρ : Fin J → ℕ) (r : ℕ)
    (α β : K[X] → ℂ) (tag : K[X]→K[X]→ℂ) (s H : K[X]) (a : ℕ) (Z : K[X])
    {D : MonicDegK K d} {u : degreeLT K d} {t : K} {Q : MonicDegK K b}
    (hq : Q∈axisTwoClass D u t b) :
    axisTwoSignedRow ρ r α β tag s Q.val H D.val a Z =
      axisTwoBlockOuter α s H D.val u.val t a Z *
        ((∑ π∈monicIrredFinsetK K r,axisTwoSignedQ ρ β tag s Q.val H D.val a Z π)/(Iq K r:ℂ)) := by
  by_cases hg : Squarefree Q.val ∧ IsCoprime (s^2*Q.val) D.val ∧ IsCoprime (s^2*Q.val*D.val) H
  · obtain ⟨rQ,tQ⟩ := mem_filter.mp hq
    have B : axisTwoBReal s Q.val H D.val a Z =
        axisTwoB D.val (axisTwoBStar (s^2*u.val) H D.val) a
          (t+H.nextCoeff+D.val.nextCoeff+1) Z := by
      unfold axisTwoBReal axisTwoBStar
      rw [(compact_Q_class_lift rQ hg.2.1 H).2,tQ]
    simp only [axisTwoSignedRow,axisTwoSignedQ,ite_eq_left hg,axisTwoBlockOuter,B,axisTwoWeight]
    rw [←sum_div,←mul_sum]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  · simp only [axisTwoSignedRow,axisTwoSignedQ,ite_eq_right hg,sum_const_zero,zero_div,mul_zero]

/-- Grouping the signed main term is separate from the fixed-M
nonnegative estimate. Both labels, including all q traces, remain. -/
theorem axisTwo_signed_block_split {d b : ℕ} (ρ : Fin J → ℕ) (r : ℕ) (α β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (s H : K[X]) (a : ℕ) (Z : K[X]) (D : MonicDegK K d) :
    (∑ Q : MonicDegK K b,axisTwoSignedRow ρ r α β tag s Q.val H D.val a Z) =
      ∑ u : degreeLT K d,∑ t : K,∑ π ∈ monicIrredFinsetK K r,
        axisTwoBlockOuter α s H D.val u.val t a Z *
          (∑ Q∈axisTwoClass D u t b,axisTwoSignedQ ρ β tag s Q.val H D.val a Z π) /
          (Iq K r:ℂ) := by
  rw [←axisTwo_class_sum D]
  refine sum_congr rfl fun u _ => sum_congr rfl fun t _ => ?_
  rw [←sum_div,←mul_sum,sum_comm]
  simp only [sum_div,mul_sum]
  refine sum_congr rfl fun Q hQ => ?_
  rw [axisTwo_signed_block_row ρ r α β tag s H a Z hQ,sum_div,mul_sum]
  simp only [mul_div_assoc]

abbrev AxisTwoBlockIndex (K : Type*) [Field K] (d a : ℕ) :=
  Σ b : ℕ, MonicDegK K b × MonicDegK K d × degreeLT K a × degreeLT K d × K × K[X]

omit [CharP K 2] in
def axisTwoBlocks (K : Type*) [Field K] [Fintype K] (S : Finset ℕ) (d a r : ℕ) :
    Finset (AxisTwoBlockIndex K d a) :=
  S.sigma fun _ => univ ×ˢ univ ×ˢ univ ×ˢ univ ×ˢ univ ×ˢ monicIrredFinsetK K r

omit [CharP K 2] in
def axisTwoBlockWeight (K : Type*) [Field K] [Fintype K] (e d a r b : ℕ) : ℝ :=
  (qK K:ℝ)^(e-2*b-d-1) / ((qK K:ℝ)^(e+d+a)*(Iq K r:ℝ))

private theorem axisTwo_geom (q : ℝ) (hq : 2 ≤ q) (t : ℕ) :
    (∑ b∈range t,1/q^b) ≤ 2 := by
  induction t with
  | zero => simp
  | succ t ih => 
    rw [sum_range_succ']
    simp_rw [pow_succ,←div_div]
    rw [←sum_div,pow_zero,div_one]
    have hp : 0 < q := by linarith
    have v := (div_le_one hp).mpr (ih.trans hq)
    linarith

/-- The extra factor q from the trace labels is exactly cancelled
by the smaller class size; the total outer mass is still at most 2. -/
theorem axisTwo_block_mass (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (S : Finset ℕ) (e d a r : ℕ) (hfit : ∀ b∈S,2*b+d+1 ≤ e) (hr : 0 < r) :
    (∑ i∈axisTwoBlocks K S d a r,axisTwoBlockWeight K e d a r i.1) =
      (∑ b∈S,1/(qK K:ℝ)^b) ∧
      (∑ i∈axisTwoBlocks K S d a r,axisTwoBlockWeight K e d a r i.1) ≤ 2 := by
  have q0 : 0 < (qK K:ℝ) := qK_cast_pos
  have I0 : 0 < (Iq K r:ℝ) := axisTwo_Iq_pos hr
  have H : (∑ i∈axisTwoBlocks K S d a r,axisTwoBlockWeight K e d a r i.1) =
      ∑ b∈S,1/(qK K:ℝ)^b := by
    rw [axisTwoBlocks,sum_sigma]
    apply sum_congr rfl
    intro b hB
    dsimp only
    rw [sum_const]
    simp only [card_product,card_univ,card_monicDegK,card_degreeLTK,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]
    have cK : (Fintype.card K:ℝ)=(qK K:ℝ) := rfl
    rw [cK]
    change ((qK K:ℝ)^b*((qK K:ℝ)^d*((qK K:ℝ)^a*((qK K:ℝ)^d*((qK K:ℝ)*(Iq K r:ℝ))))))*
      axisTwoBlockWeight K e d a r b = _
    unfold axisTwoBlockWeight
    rw [←mul_div_assoc,div_eq_div_iff (by positivity) (by positivity),one_mul]
    have z := hfit b hB
    rw [show e+d+a=b+d+a+d+1+(e-2*b-d-1)+b by omega]
    simp only [pow_add,pow_one]
    ring
  refine ⟨H,H.trans_le ?_⟩
  have hsub : S ⊆ range (e+1) := fun b hb => mem_range.mpr (by have := hfit b hb;omega)
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    (axisTwo_geom (qK K:ℝ) (qK_cast_ge_two (K:=K)) (e+1))

end
end SuperPolyChar2.Part64
#print axioms SuperPolyChar2.Part64.axisTwo_signed_block_split
#print axioms SuperPolyChar2.Part64.axisTwo_block_mass
