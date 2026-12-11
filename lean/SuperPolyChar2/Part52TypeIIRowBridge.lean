import SuperPolyChar2.Part52ScaledTypeII
import SuperPolyChar2.Part52RealFractionalSieve
import SuperPolyChar2.Part49bTypeIIWindow

/-! # Real short rows and their separable sieve-weighted Type II bounds -/
namespace SuperPolyChar2.Part52TypeIIRowBridge
open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46a Part46f Part46h1 Part49a
open Part39s Part52ScaledTypeII Part52WeightedTypeIExpansion Part52RealFractionalSieve
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

noncomputable def shortLayer (n j : ℕ) (α w : K[X]→ℝ) : ℝ :=
  ∑ Q∈monicIrredFinsetK K j, ∑ a∈monics K (n-j), α a*w (Q*a)

theorem marked_short_reindex (w : K[X]→ℝ) {n j b y : ℕ} (fit : j+y≤n) :
    (∑ D∈Icc b y,∑ P∈monicIrredFinsetK K D,weightedPrimeSum (fun a => w (P*a)) (n-D) j) =
      shortLayer n j (markedCofactorWeight b y j) w := by
  have pe (a P : K[X]) (am : a.Monic) (hp : P∈band b y a) : P*(a/P)=a := by
    obtain ⟨pi,_,v,e⟩ := (Polynomial.mem_normalizedFactors_iff am.ne_zero).mp
      (Multiset.mem_toFinset.mp (mem_filter.mp hp).1)
    rw [e,mul_div_cancel_left₀ v pi.ne_zero]
  have expand (Q : K[X]) :
      (∑ a∈monics K (n-j),markedCofactorWeight b y j a*w (Q*a)) =
      ∑ D∈Icc b y,∑ P∈monicIrredFinsetK K D,
        ∑ a∈monics K (n-j-D),cofactorWeight j a*w (Q*(P*a)) := by
    rw [←marked_swap (fun P a => cofactorWeight j a*w (Q*(P*a))) (by omega : y≤n-j)]
    apply sum_congr rfl
    intro a ha
    rw [markedCofactorWeight,sum_mul]
    apply sum_congr rfl
    intro P hp
    rw [pe _ _ (mem_monic_layer.mp ha).1 hp]
  unfold shortLayer weightedPrimeSum
  simp_rw [expand]
  conv_lhs =>
    arg 2
    intro D
    rw [sum_comm (s:=monicIrredFinsetK K D) (t:=monicIrredFinsetK K j)]
  rw [sum_comm (s:=Icc b y) (t:=monicIrredFinsetK K j)]
  apply sum_congr rfl
  intro Q _
  apply sum_congr rfl
  intro D _
  apply sum_congr rfl
  intro P _
  rw [show n-D-j=n-j-D by omega]
  exact sum_congr rfl (fun a _ => by rw [mul_left_comm])

private theorem layer_sum (n : ℕ) (w : K[X]→ℂ) :
    ∑ a∈monics K n,w a = ∑ a : MonicDegK K n,w a.val := by
  unfold monics
  rw [sum_image Subtype.val_injective.injOn]

set_option maxHeartbeats 2600000 in
/-- The prime-side mask and the real cofactor weight may be kept
inside the character-absorbed complex Type II bilinear form. -/
theorem short_layer_bound [CharP K 2] (f : K[X]→ℤ) (h : K[X]) {n j : ℕ} (jn : j≤n)
    (α v : K[X]→ℝ) (S : Finset K[X]) {M t : ℝ} (Mp : 0<M)
    (ha : ∀ a∈monics K (n-j),|α a|≤M)
    (support : ∀ c∈S,c.Monic ∧ IsCoprime (-h) c ∧ |v c|≤1)
    (bound : ∀ α' β' : K[X]→ℂ, (∀ P, ‖α' P‖≤1) → (∀ P, ‖β' P‖≤1) →
        ‖Part40d.weightedShift f h (n-j) j α' β'‖≤t) :
    |shortLayer n j α (fun F => (f (F+h):ℝ)*divisorWeight S v (F+h))| ≤
      ((S.card:ℝ)*t)*(M*(qK K:ℝ)^n) := by
  let a (P : K[X]) : ℝ := if P∈monics K (n-j) then α P/M else 0
  let β (P : K[X]) : ℂ := if Irreducible P then 1 else 0
  have a1 (P) : ‖(a P:ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    unfold a
    split_ifs with hp
    · rw [abs_div,abs_of_pos Mp,div_le_one Mp]
      exact ha P hp
    · norm_num
  have b1 (P) : ‖β P‖≤1 := by unfold β; split_ifs <;> simp
  have H := sieveBilinear_le f h (n-j) j (fun P => (a P:ℂ)) β S v a1 b1 support bound
  let Q : ℝ := qK K
  have Qp : 0<Q := qK_cast_pos
  let R := shortLayer n j α (fun F => (f (F+h):ℝ)*divisorWeight S v (F+h))
  have e : sieveBilinear f h (n-j) j (fun P => (a P:ℂ)) β S v =
      ((R/(M*Q^n):ℝ):ℂ) := by
    unfold sieveBilinear complexAvg R shortLayer
    push_cast
    simp only [card_monicDegK,Nat.cast_pow]
    change (∑ a' : MonicDegK K (n-j),(a a'.val:ℂ)*
      ((∑ b' : MonicDegK K j,β b'.val*((f (b'.val*a'.val+h):ℝ):ℂ)*
      (divisorWeight S v (b'.val*a'.val+h):ℂ))/(Q:ℂ)^j))/(Q:ℂ)^(n-j)=_
    simp_rw [←mul_div_assoc,←sum_div]
    rw [div_div,←pow_add,Nat.add_sub_of_le jn]
    rw [←div_div]
    congr 1
    rw [show monicIrredFinsetK K j=(monics K j).filter Irreducible from rfl,sum_filter]
    rw [←layer_sum (n-j) (fun A => (a A:ℂ) *
      ∑ B : MonicDegK K j, β B.val * ((f (B.val*A+h):ℝ):ℂ) *
        (divisorWeight S v (B.val*A+h):ℂ))]
    have layer_eq (A : K[X]) :
        (∑ B : MonicDegK K j, β B.val * ((f (B.val*A+h):ℝ):ℂ) *
          (divisorWeight S v (B.val*A+h):ℂ)) =
        ∑ B∈monics K j, β B * ((f (B*A+h):ℝ):ℂ) * (divisorWeight S v (B*A+h):ℂ) :=
      (layer_sum j (fun B : K[X] => β B * ((f (B*A+h):ℝ):ℂ) * (divisorWeight S v (B*A+h):ℂ))).symm
    simp only [layer_eq]
    conv_lhs => simp only [mul_sum]
    rw [sum_comm (s:=monics K (n-j)) (t:=monics K j),sum_div]
    apply sum_congr rfl
    intro P hP
    unfold β
    by_cases p : Irreducible P
    · simp only [ite_eq_left p,one_mul,sum_div]
      apply sum_congr rfl
      intro A hA
      rw [show a A = α A/M from ite_eq_left hA]
      push_cast
      ring
    · simp [p]
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_pos (mul_pos Mp (pow_pos Qp _)),div_le_iff₀ (mul_pos Mp (pow_pos Qp _))] at H
  exact H

end SuperPolyChar2.Part52TypeIIRowBridge
#print axioms SuperPolyChar2.Part52TypeIIRowBridge.marked_short_reindex
#print axioms SuperPolyChar2.Part52TypeIIRowBridge.short_layer_bound
