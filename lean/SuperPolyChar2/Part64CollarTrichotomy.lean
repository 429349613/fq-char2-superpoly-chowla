import SuperPolyChar2.Part64CollarMassCore

namespace SuperPolyChar2.Part64
open Polynomial Finset Filter MeasureTheory
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S86CaseTwo SuperPolyChar2.Part63.S94Splice
open SuperPolyChar2.Part63.S86.CaseOne
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK
set_option maxHeartbeats 3900000
set_option maxRecDepth 4096


def unsignedCollar (x : ℝ) (m k : ℕ) (h : K[X]) : ℝ :=
  ∑ F∈monics K m, if IsCoprime h F then absoluteEntry x m k h F else 0

omit [CharP K 2] in
theorem absoluteEntry_nonneg (x : ℝ) (m k : ℕ) (h F : K[X]) :
    0≤absoluteEntry x m k h F := by
  unfold absoluteEntry
  exact mul_nonneg (abs_nonneg _) (guardedGamma_nonneg k (F+h))

omit [CharP K 2] in
theorem unsignedCollar_nonneg (x : ℝ) (m k : ℕ) (h : K[X]) :
    0≤unsignedCollar x m k h :=
  sum_nonneg fun F _ => by
    split
    · exact absoluteEntry_nonneg x m k h F
    · exact le_rfl

/-- The unsigned mass splits into the true light family, the actual
square-thin heavy sector and the degree-saturated exceptional tail. -/
theorem collar_trichotomy {x : ℝ} (hx : 20000<x) :
    ∃ D : ℝ, 0≤D ∧ ∀ {n m k : ℕ} {h : K[X]}, 3≤ n →
      n-1≤ m → m≤ n → n-1≤ k → k≤ n → h≠0 → (qK K=2 → X*(X+1)∣h) →
      unsignedCollar x m k h / (qK K:ℝ)^m ≤
        (∑ F∈family x m h, entry x m h (guardedGamma k) F)/(qK K:ℝ)^m +
        heavyConst K*movingSingular h*Real.exp (-(3:ℝ)/(100*(1/x))) +
        D*(m:ℝ)^2*(qK K:ℝ)^(-(1/x)*m/4:ℝ) := by
  let δ : ℝ := 1/x
  have x₀ : 0<x := by linarith
  have d₀ : 0<δ := one_div_pos.mpr x₀
  have d₁ : δ≤1 := (div_le_iff₀ x₀).mpr (by linarith)
  have xx : 1/δ=x := one_div_one_div x
  obtain ⟨C,c₀,EX⟩ := exceptional_adjacent_mass K d₀ d₁
  let A := supBound collarSchwartz * supBound spliceSchwartz
  have a₀ : 0≤A := mul_nonneg (supBound_nonneg _) (supBound_nonneg _)
  refine ⟨2*A*C,by positivity,?_⟩
  intro n m k h hn ml mu kl ku h0 hA
  have mp : 0 < m := by omega
  let q : ℝ := qK K
  let S := sqfullExceptional (K:=K) δ m
  let P (F : MonicDegK K m) := if IsCoprime h F.val then absoluteEntry x m k h F.val else 0
  let L (F : MonicDegK K m) := if F.val∈family x m h then absoluteEntry x m k h F.val else 0
  let H (F : MonicDegK K m) := if GoodPair n h F.val ∧ heavySmoothRegion δ m F.val then
    absoluteEntry x m k h F.val else 0
  let τ (F : MonicDegK K m) :=
    if GoodPair n h F.val then ((monicDivisorsK F.val).card:ℝ)*(monicDivisorsK (F.val+h)).card else 0
  let E (F : MonicDegK K m) := if F∈S then ((m:ℝ)*(k:ℝ)*A)*τ F else 0
  have τ0 (F : MonicDegK K m) : 0≤τ F := by
    unfold τ
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  have en (F) : 0≤E F := by
    unfold E τ
    split
    · split <;> positivity
    · exact le_rfl
  have ln (F) : 0≤L F := by
    unfold L
    split
    · exact absoluteEntry_nonneg .. 
    · exact le_rfl
  have hn' (F) : 0≤H F := by
    unfold H
    split
    · exact absoluteEntry_nonneg ..
    · exact le_rfl
  have split (F : MonicDegK K m) : P F ≤ L F+H F+E F := by
    by_cases g0 : GoodPair n h F.val
    · rw [show P F=absoluteEntry x m k h F.val from ite_eq_left g0.1]
      by_cases exc : F∈S
      · have b := entry_divisor_bound mp d₀ d₁ (h:=h) (k:=k) F
        rw [xx] at b
        have be : absoluteEntry x m k h F.val ≤ E F := b.trans_eq (by
          unfold E τ A; rw [ite_eq_left exc,ite_eq_left g0]; ring)
        exact be.trans (le_add_of_nonneg_left (add_nonneg (ln F) (hn' F))) 
      have sq : ((sqfullPartK F.val).natDegree:ℝ)≤δ*m := by
        by_contra! d
        exact exc (mem_filter.mpr ⟨mem_univ _,d⟩)
      by_cases heavy : (2:ℝ)/5*m < ((smoothPart (δ*m) F.val).natDegree:ℝ)
      · rw [show H F=absoluteEntry x m k h F.val from ite_eq_left ⟨g0,⟨sq,heavy⟩⟩]
        linarith only [ln F,en F]
      · have sim : Simple ⌈(m:ℝ)/x⌉₊ F.val := by
          intro R r hr
          obtain ⟨rm,ri,_,rd⟩ := rough_properties F.prop.1 r
          have ry : δ*m≤R.natDegree := by
            have E : (m:ℝ)/x ≤ R.natDegree := Nat.ceil_le.mp rd
            rw [show δ*(m:ℝ)=(m:ℝ)/x by unfold δ; ring]
            exact E
          exact (not_lt_of_ge sq) (rough_repeat_exceptional F.prop.1.ne_zero rm ri.prime hr
            (mul_pos d₀ (by exact_mod_cast mp)) ry)
        have e : δ*m=(m:ℝ)/x := by unfold δ; ring
        have co := smoothPart_eq_cofactor (y:=δ*m) F.prop.1 (by rwa [e])
        have b : (5:ℝ)*((cofactor ⌈(m:ℝ)/x⌉₊ F.val).natDegree:ℝ) ≤ 2*m := by
          rw [e] at co
          rw [←co,←e]
          linarith only [le_of_not_gt heavy]
        have mem : F.val ∈ family x m h :=
          mem_filter.mpr ⟨mem_monic_layer.mpr F.prop,g0.1,sim,by exact_mod_cast b⟩
        rw [show L F=absoluteEntry x m k h F.val from ite_eq_left mem]
        linarith only [hn' F,en F]
    · have zero : P F=0 := by
        by_cases hF : IsCoprime h F.val
        · have noG : ¬ ((F.val+h).Monic ∧ (F.val+h).natDegree=k) :=
            fun good => g0 ⟨hF,good.1,good.2.trans_le ku⟩
          rw [show P F=_ from ite_eq_left hF,absoluteEntry,guardedGamma,ite_eq_right noG,mul_zero]
        · exact ite_eq_right hF
      rw [zero]
      exact add_nonneg (add_nonneg (ln F) (hn' F)) (en F)
  have p : (∑ F,P F) = unsignedCollar x m k h := by
    unfold unsignedCollar monics
    rw [sum_image Subtype.val_injective.injOn]
  have l : (∑ F,L F) = ∑ F∈family x m h, entry x m h (guardedGamma k) F := by
    let test (F : K[X]) : ℝ := if F∈family x m h then absoluteEntry x m k h F else 0
    change (∑ F : MonicDegK K m, test F.val)=_
    rw [←show (∑ F∈monics K m,test F)=(∑ F : MonicDegK K m,test F.val) from by
      unfold monics; rw [sum_image Subtype.val_injective.injOn]]
    unfold test
    rw [←sum_filter]
    have ww : (monics K m).filter (fun F => F∈family x m h)=family x m h := by
      ext F
      exact ⟨fun e=>(mem_filter.mp e).2,
        fun e=>mem_filter.mpr ⟨(mem_filter.mp e).1,e⟩⟩
    rw [ww]
    rfl
  have KHeavy := guarded_heavy hn ⟨ml,mu⟩ ⟨kl,ku⟩ h0 hA d₀ d₁
  rw [xx] at KHeavy
  have e : (∑ F,E F)/q^m ≤ (2*A*C)*(m:ℝ)^2*q^(-δ*m/4:ℝ) := by
    have es : (∑ F,E F) = ((m:ℝ)*(k:ℝ)*A) * ∑ F∈S,τ F := by
      unfold E
      rw [←sum_filter,←mul_sum]
      have sq : ((univ : Finset (MonicDegK K m)).filter (fun a=>a∈S))=S :=
        by ext; simp
      rw [sq]
    rw [es,mul_div_assoc]
    have mm : (k:ℝ)≤2*m := by exact_mod_cast (show k≤2*m by omega)
    have ascal : (m:ℝ)*(k:ℝ)*A ≤ 2*A*(m:ℝ)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mm (Nat.cast_nonneg (α:=ℝ) m)) a₀]
    have expB : (∑ F∈S,τ F)/q^m ≤ C*q^(-δ*m/4:ℝ) := EX (h:=h) ml mu
    exact (mul_le_mul ascal expB
       (div_nonneg (sum_nonneg fun F _=>τ0 F) (pow_nonneg (qK_cast_pos (K:=K)).le _))
       (by positivity)).trans_eq (by ring)
  have S := sum_le_sum (s:=univ) (fun F _=>split F)
  rw [sum_add_distrib,sum_add_distrib,p,l] at S
  have LL := div_le_div_of_nonneg_right S (show 0≤q^m by positivity)
  rw [add_div,add_div] at LL
  apply LL.trans
  exact add_le_add (add_le_add le_rfl KHeavy) e


end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.collar_trichotomy