import SuperPolyChar2.Part58WallFinite

/-! # Strict-wall blocks as actual monic solutions of ab + h = cd -/
namespace SuperPolyChar2.Part58
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part36b1b Part46f Part46h1 Part53AdditiveVaughanArithmetic
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 800000

def solutions (n : ℕ) (a c : R) : Finset (R × R) :=
  ((monics (ZMod 2) (n-a.natDegree)) ×ˢ (monics (ZMod 2) (n-c.natDegree))).filter
    (fun bd => a*bd.1+h = c*bd.2)

/-- The strict moving-divisor sum, with the factors (a,c) in their
respective degree layers and (b,d) in the corresponding solution set. -/
def quadrupleWall (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
    if L n < i ∧ L n < j ∧ n < i+j then
      ∑ a ∈ monics (ZMod 2) i, ∑ c ∈ monics (ZMod 2) j,
        ∑ bd ∈ solutions n a c,
          (muK a:ℝ)*(muK c:ℝ)*bd.1.natDegree*bd.2.natDegree
    else 0

theorem solution_card {n : ℕ} (hn : 2 < n) {a c : R}
    (am : a.Monic) (cm : c.Monic) (ad : a.natDegree ≤ n) :
    (solutions n a c).card =
      ((monics (ZMod 2) n).filter (fun f => a ∣ f ∧ c ∣ f+h)).card := by
  refine card_bij (fun bd _ => a*bd.1) ?_ ?_ ?_
  · intro bd hb
    obtain ⟨mm,eq⟩ := mem_filter.mp hb
    obtain ⟨bm,bdg⟩ := mem_monic_layer.mp (mem_product.mp mm).1
    refine mem_filter.mpr ⟨mem_monic_layer.mpr ⟨am.mul bm,?_⟩,dvd_mul_right _ _,bd.2,eq⟩
    rw [am.natDegree_mul bm,bdg,Nat.add_sub_of_le ad]
  · intro p hp q hq eq
    have ep := (mem_filter.mp hp).2
    have eq' := (mem_filter.mp hq).2
    exact Prod.ext (mul_left_cancel₀ am.ne_zero eq)
      (mul_left_cancel₀ cm.ne_zero (ep.symm.trans ((congrArg (· + h) eq).trans eq')))
  · intro f hf
    obtain ⟨mf,⟨b,eb⟩,⟨d,ed⟩⟩ := mem_filter.mp hf
    obtain ⟨fm,fd⟩ := mem_monic_layer.mp mf
    obtain ⟨gm,gd⟩ := mem_monic_layer.mp (shift_mem hn mf)
    have bm := Monic.of_mul_monic_left am (eb ▸ fm)
    have dm := Monic.of_mul_monic_left cm (ed ▸ gm)
    rw [eb,am.natDegree_mul bm] at fd
    rw [ed,cm.natDegree_mul dm] at gd
    exact ⟨(b,d),mem_filter.mpr ⟨mem_product.mpr ⟨mem_monic_layer.mpr ⟨bm,by change b.natDegree = n-a.natDegree; omega⟩,
      mem_monic_layer.mpr ⟨dm,by change d.natDegree = n-c.natDegree; omega⟩⟩,(congrArg (· + h) eb.symm).trans ed⟩,eb.symm⟩

theorem Tgt_eq_quadrupleWall {n : ℕ} (hn : 2 < n) : Tgt n = quadrupleWall n := by
  unfold Tgt quadrupleWall
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  split_ifs
  · rw [block_count]
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro c hc
    obtain ⟨am,ad⟩ := mem_monic_layer.mp ha
    obtain ⟨cm,cd⟩ := mem_monic_layer.mp hc
    rw [mem_range] at hi hj
    have ai : a.natDegree ≤ n := by omega
    have cj : c.natDegree ≤ n := by omega
    rw [←solution_card hn am cm ai,mul_comm,←nsmul_eq_mul,←sum_const]
    apply sum_congr rfl
    intro bd hbd
    obtain ⟨b,d⟩ := mem_product.mp (mem_filter.mp hbd).1
    rw [(mem_monic_layer.mp b).2,(mem_monic_layer.mp d).2,Nat.cast_sub ai,Nat.cast_sub cj,w,w]
    ring
  · rfl

end
end SuperPolyChar2.Part58
#print axioms SuperPolyChar2.Part58.Tgt_eq_quadrupleWall
