import SuperPolyChar2.Part58BExceptionHighest
import SuperPolyChar2.Part58BExceptionAssembly

/-! # Highest-degree bound summed over the true square rows -/
namespace SuperPolyChar2.Part58BExceptions
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part46h1 Part46f Part58
open Part58BExceptionWronskian Part58BExceptionDifferential
open scoped Classical
noncomputable section

private abbrev F := ZMod 2
private abbrev Quad := R × R × R × R
set_option maxHeartbeats 1000000

private theorem monics_card (i : ℕ) : (monics F i).card = 2^i := by
  simp only [monics,card_image_of_injective _ Subtype.val_injective,card_univ,card_monicDegK,
    qK,F,ZMod.card]

theorem highest_square_card {H : R} {n i j x s : ℕ}
    (hh : H ≠ 0) (hdeg : H.natDegree ≤ 2) (hx : 4<x) :
    (squareRows H n i j x s).card ≤
      2^(i+(n-j)+x+(j-i-(2*x-((n-j+i)/2))+7)) := by
  let V := (monics F i) ×ˢ (monics F (n-j))
  let Q := monicIrredFinsetK F x
  let row (v : R × R) (P : R) := (squareRows H n i j x s).filter
    (fun t : Quad => t.2.1=v.1 ∧ t.2.2.1=v.2 ∧ P^2∣W t.2.2.2 t.1)
  have inc : squareRows H n i j x s ⊆ V.biUnion (fun v => Q.biUnion (row v)) := by
    intro t ht
    obtain ⟨hm,_,_,_,_,_,P,pm,pi,pd,_,ph⟩ := mem_filter.mp ht
    have mb := (mem_product.mp (mem_product.mp hm).2).1
    have mc := (mem_product.mp (mem_product.mp (mem_product.mp hm).2).2).1
    refine mem_biUnion.mpr ⟨(t.2.1,t.2.2.1),mem_product.mpr ⟨mb,mc⟩,?_⟩
    exact mem_biUnion.mpr ⟨P,mem_monicIrredFinsetK.mpr ⟨pm,pd,pi⟩,
      mem_filter.mpr ⟨ht,rfl,rfl,ph⟩⟩
  let C := 2^(j-i-(2*x-((n-j+i)/2))+7)
  have localCount (v : R × R) (hv : v ∈ V) (P : R) (hp : P ∈ Q) :
      (row v P).card ≤ C := by
    rcases (row v P).eq_empty_or_nonempty with empty | ⟨z,hz⟩
    · rw [empty,card_empty]
      exact Nat.zero_le _
    obtain ⟨zh,ezb,ezc,_⟩ := mem_filter.mp hz
    have nz : W v.1 v.2 ≠ 0 := by
      rw [←ezb,←ezc]
      exact (mem_filter.mp zh).2.2.2.2.1
    obtain ⟨mb,mc⟩ := mem_product.mp hv
    have bm := (mem_monic_layer.mp mb).1
    refine (card_le_card_of_injOn (s:=row v P) (t:=squareRow j v.1 v.2 H P)
      (fun t => t.2.2.2) ?_ ?_).trans ?_
    · intro t ht
      obtain ⟨hp,eb,ec,hw⟩ := mem_filter.mp ht
      obtain ⟨tm,th,_⟩ := mem_filter.mp hp
      rw [eb,ec] at th
      exact mem_filter.mpr ⟨mem_top.mpr (mem_monic_layer.mp
        (mem_product.mp (mem_product.mp (mem_product.mp tm).2).2).2),t.1,th,hw⟩
    · intro a ha d hd ed
      obtain ⟨ha,ba,ca,_⟩ := mem_filter.mp ha
      obtain ⟨hd,bd,cd,_⟩ := mem_filter.mp hd
      have ae := (mem_filter.mp ha).2.1
      have de := (mem_filter.mp hd).2.1
      rw [ba,ca] at ae
      rw [bd,cd] at de
      change a.2.2.2 = d.2.2.2 at ed
      rw [ed] at ae
      exact Prod.ext (mul_right_cancel₀ bm.ne_zero (add_right_cancel (ae.trans de.symm)))
        (Prod.ext (ba.trans bd.symm) (Prod.ext (ca.trans cd.symm) ed))
    exact highest_row_card hh hdeg (mem_monicIrredFinsetK.mp hp).2.1 hx
      (mem_top.mpr (mem_monic_layer.mp mb)) (mem_top.mpr (mem_monic_layer.mp mc)) nz
  have ps : Q ⊆ monics F x := by
    intro P hP
    have m := mem_monicIrredFinsetK.mp hP
    exact mem_monic_layer.mpr ⟨m.1,m.2.1⟩
  calc
    _ ≤ (V.biUnion (fun v => Q.biUnion (row v))).card := card_le_card inc
    _ ≤ ∑ v ∈ V, (Q.biUnion (row v)).card := card_biUnion_le
    _ ≤ ∑ _v ∈ V, (2^x*C) := by
      apply sum_le_sum
      intro v hv
      calc
        _ ≤ ∑ P ∈ Q, (row v P).card := card_biUnion_le
        _ ≤ ∑ _P ∈ Q,C := sum_le_sum (fun P hp => localCount v hv P hp)
        _ ≤ 2^x*C := by
          rw [sum_const,nsmul_eq_mul]
          exact Nat.mul_le_mul_right _ ((card_le_card ps).trans_eq (monics_card x))
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,V,card_product,monics_card,C,Nat.cast_id]
      rw [←pow_add,←pow_add,←pow_add]
      congr 1
      omega

theorem highest_square_normalized {H : R} {n i j x s : ℕ}
    (hh : H ≠ 0) (hdeg : H.natDegree ≤ 2) (hx : 4<x)
    (hn : 7000 ≤ n) (hij : i ≤ j) (hj : j ≤ n) :
    (squareRows H n i j x s).card / (2:ℝ)^n ≤
      (2:ℝ)^(max ((x:ℝ)-(j-i:ℕ)) (((n:ℝ)-(j-i:ℕ))/2-x) + (n:ℝ)/1000) := by
  have q := highest_square_card (n:=n) (i:=i) (j:=j) (s:=s) hh hdeg hx
  let v := j-i
  let k := (n-j+i)/2
  let e := i+(n-j)+x+(v-(2*x-k)+7)
  have hn' : (7000:ℝ) ≤ n := by exact_mod_cast hn
  have ik : (k:ℝ) ≤ ((n:ℝ)-v)/2 := by
    have H : 2*k+v ≤ n := by dsimp [k,v]; omega
    have H' : 2*(k:ℝ)+(v:ℝ) ≤ (n:ℝ) := by exact_mod_cast H
    linarith
  have E : (e:ℝ)-(n:ℝ) ≤ max ((x:ℝ)-v) (((n:ℝ)-v)/2-x)+7 := by
    have id : e+v=n+x+(v-(2*x-k))+7 := by dsimp [e,v]; omega
    have cid : (e:ℝ)+(v:ℝ)=(n:ℝ)+(x:ℝ)+(↑(v-(2*x-k)):ℝ)+7 := by exact_mod_cast id
    by_cases H : v ≤ 2*x-k
    · rw [Nat.sub_eq_zero_of_le H] at cid
      push_cast at cid
      linarith only [cid,le_max_left ((x:ℝ)-v) (((n:ℝ)-v)/2-x)]
    · by_cases H' : 2*x ≤ k
      · rw [Nat.sub_eq_zero_of_le H',Nat.sub_zero] at cid
        linarith only [cid,ik,le_max_right ((x:ℝ)-v) (((n:ℝ)-v)/2-x),
          (show 2*(x:ℝ) ≤ (k:ℝ) by exact_mod_cast H')]
      · push_cast [Nat.cast_sub (by omega : 2*x-k ≤ v),Nat.cast_sub (by omega : k ≤ 2*x)] at cid
        linarith only [cid,ik,le_max_right ((x:ℝ)-v) (((n:ℝ)-v)/2-x)]
  calc
    _ ≤ (2:ℝ)^e/(2:ℝ)^n := div_le_div_of_nonneg_right (by exact_mod_cast q) (by positivity)
    _ = (2:ℝ)^((e:ℝ)-(n:ℝ)) := by rw [Real.rpow_sub (by norm_num)]; norm_cast
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith only [E,hn']

end
end SuperPolyChar2.Part58BExceptions
#print axioms SuperPolyChar2.Part58BExceptions.highest_square_normalized
