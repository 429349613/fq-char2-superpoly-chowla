import SuperPolyChar2.Part58BExceptionAssembly
import SuperPolyChar2.Part58BExceptionCommonScreens
import SuperPolyChar2.Part58BExceptionParameter

/-! # Raw square rows, counted through the common parameter -/
namespace SuperPolyChar2.Part58BExceptions
open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part46h1 Part46f Part58
open Part58BExceptionWronskian
open scoped Classical Topology
noncomputable section

private abbrev F := ZMod 2
private abbrev Quad := R × R × R × R
set_option maxHeartbeats 1000000

private theorem monics_card (i : ℕ) : (monics F i).card = 2^i := by
  simp only [monics,card_image_of_injective _ Subtype.val_injective,card_univ,card_monicDegK,
    qK,F,ZMod.card]

private theorem subrow_count {H P b d : R} {n i j ℓ s : ℕ}
    (room : i+j ≤ n) (pm : P.Monic) (pi : Irreducible P) (pd : P.natDegree=ℓ) :
    (((squareRows H n i j ℓ s).filter fun t : Quad =>
      t.2.1=b ∧ t.2.2.2=d ∧ ¬ P∣d ∧ P^2∣W d t.1)).card ≤
      2^(n-i-j-min (2*ℓ) ((n-i-j)/2)) := by
  let A := (squareRows H n i j ℓ s).filter fun t : Quad =>
    t.2.1=b ∧ t.2.2.2=d ∧ ¬ P∣d ∧ P^2∣W d t.1
  by_cases ne : A.Nonempty
  · obtain ⟨z,hz⟩ := ne
    have ez := (mem_filter.mp hz).2
    obtain ⟨zm,zh,zc,-⟩ := mem_filter.mp (mem_filter.mp hz).1
    have bd := mem_monic_layer.mp ((mem_product.mp (mem_product.mp zm).2).1)
    have dd := mem_monic_layer.mp (mem_product.mp (mem_product.mp (mem_product.mp zm).2).2).2
    rw [ez.1] at bd
    rw [ez.2.1] at dd
    rw [ez.1,ez.2.1] at zh zc
    let B := (layer F false (n-i-j)).filter (fun u => P^2 ∣ W d (z.1+d*u))
    have ps : A.card ≤ B.card := by
      have eqn : ∀ t ∈ A, ∃ u ∈ B, t.1=z.1+d*u ∧ t.2.2.1=z.2.2.1+b*u := by
        intro t ht
        obtain ⟨hp,eb,ed,hd,hw⟩ := mem_filter.mp ht
        obtain ⟨tm,th,_⟩ := mem_filter.mp hp
        rw [eb,ed] at th
        obtain ⟨u,⟨ua,uc⟩,_⟩ := (common_parameter dd.1.ne_zero zc zh t.1 t.2.2.1).mp th
        have low : u ∈ degreeLT F (n-i-j) := by
          by_cases hu : u=0
          · simp [hu]
          have dj := diff_mem_low (mem_top.mpr (mem_monic_layer.mp (mem_product.mp tm).1))
            (mem_top.mpr (mem_monic_layer.mp (mem_product.mp zm).1))
          rw [ua,add_sub_cancel_left] at dj
          have hi := natDegree_lt_of_mem_degreeLTK dj (mul_ne_zero dd.1.ne_zero hu)
          rw [natDegree_mul dd.1.ne_zero hu,dd.2] at hi
          exact mem_degreeLTK_of_natDegree_lt (by omega)
        exact ⟨u,mem_filter.mpr ⟨mem_low.mpr low,ua ▸ hw⟩,ua,uc⟩
      choose! u um em using eqn
      refine card_le_card_of_injOn u um ?_
      intro p hp q hq ee
      have pz := (mem_filter.mp hp).2
      have qz := (mem_filter.mp hq).2
      exact Prod.ext ((em p hp).1.trans (ee ▸ (em q hq).1).symm) (Prod.ext
        (pz.1.trans qz.1.symm) (Prod.ext ((em p hp).2.trans (ee ▸ (em q hq).2).symm)
          (pz.2.1.trans qz.2.1.symm)))
    refine ps.trans ?_
    simpa only [qK,F,ZMod.card,pd,B] using
      common_large_square_card (a₀:=z.1) (m:=n-i-j) false pm
        (pi.coprime_iff_not_dvd.mpr ez.2.2.1)
  · change A.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _


theorem common_square_card {H : R} {n i j ℓ s : ℕ} (room : i+j ≤ n) :
    (squareRows H n i j ℓ s).card ≤
      2^(n+ℓ-min (2*ℓ) ((n-i-j)/2)) := by
  let V := (monics F i) ×ˢ (monics F j)
  let Q := monicIrredFinsetK F ℓ
  let row (v : R × R) (P : R) := (squareRows H n i j ℓ s).filter
    (fun t : Quad => t.2.1=v.1 ∧ t.2.2.2=v.2 ∧ ¬P∣v.2 ∧ P^2∣W v.2 t.1)
  have inc : squareRows H n i j ℓ s ⊆ V.biUnion (fun v => Q.biUnion (row v)) := by
    intro t ht
    obtain ⟨hm,_,_,_,_,_,P,pm,pi,pd,pnd,ph⟩ := mem_filter.mp ht
    have mb := (mem_product.mp (mem_product.mp hm).2).1
    have md := (mem_product.mp (mem_product.mp (mem_product.mp hm).2).2).2
    have nd : ¬ P ∣ t.2.2.2 := fun hd => pnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
    refine mem_biUnion.mpr ⟨(t.2.1,t.2.2.2),mem_product.mpr ⟨mb,md⟩,?_⟩
    exact mem_biUnion.mpr ⟨P,mem_monicIrredFinsetK.mpr ⟨pm,pd,pi⟩,
      mem_filter.mpr ⟨ht,rfl,rfl,nd,ph⟩⟩
  have sq : Q ⊆ monics F ℓ := by
    intro P hP
    have m := mem_monicIrredFinsetK.mp hP
    exact mem_monic_layer.mpr ⟨m.1,m.2.1⟩
  let C := 2^(n-i-j-min (2*ℓ) ((n-i-j)/2))
  calc
    _ ≤ (V.biUnion (fun v => Q.biUnion (row v))).card := card_le_card inc
    _ ≤ ∑ v ∈ V, (Q.biUnion (row v)).card := card_biUnion_le
    _ ≤ ∑ _v ∈ V, (2^ℓ * C) := by
      apply sum_le_sum
      intro v _
      calc
        _ ≤ ∑ P ∈ Q, (row v P).card := card_biUnion_le
        _ ≤ ∑ _P ∈ Q,C := sum_le_sum (fun P hP => by
          obtain ⟨pm,pd,pi⟩ := mem_monicIrredFinsetK.mp hP
          exact subrow_count room pm pi pd)
        _ ≤ 2^ℓ*C := by
          rw [sum_const,nsmul_eq_mul]
          exact Nat.mul_le_mul_right _ ((card_le_card sq).trans_eq (monics_card ℓ))
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,V,card_product,monics_card,C,Nat.cast_id]
      rw [← pow_add,←pow_add,←pow_add]
      congr 1
      omega

theorem common_square_normalized {H : R} {n i j ℓ s : ℕ}
    (room : i+j ≤ n) (hn : 1000 ≤ n) :
    (squareRows H n i j ℓ s).card / (2:ℝ)^n ≤
      (2:ℝ)^(max (-(ℓ:ℝ)) ((ℓ:ℝ)-(n-i-j:ℕ)/2) + (n:ℝ)/1000) := by
  have q := common_square_card (H:=H) (ℓ:=ℓ) (s:=s) room
  let e := n+ℓ-min (2*ℓ) ((n-i-j)/2)
  have er : (e:ℝ)-(n:ℝ) = (ℓ:ℝ) - (min (2*ℓ) ((n-i-j)/2):ℕ) := by
    unfold e
    push_cast [Nat.cast_sub (by omega : min (2*ℓ) ((n-i-j)/2) ≤ n+ℓ)]
    ring
  have hn' : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have rd : ((n-i-j:ℕ):ℝ)/2 - 1 ≤ (((n-i-j)/2:ℕ):ℝ) := by
    have h : n-i-j ≤ 2*((n-i-j)/2)+1 := by omega
    have hr : ((n-i-j:ℕ):ℝ) ≤ 2*(((n-i-j)/2:ℕ):ℝ)+1 := by exact_mod_cast h
    linarith
  calc
    _ ≤ (2:ℝ)^e/(2:ℝ)^n := div_le_div_of_nonneg_right (by exact_mod_cast q) (by positivity)
    _ = (2:ℝ)^((e:ℝ)-(n:ℝ)) := by rw [Real.rpow_sub (by norm_num)]; norm_cast
    _ ≤ _ := by
      rw [er]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      by_cases H : 2*ℓ ≤ (n-i-j)/2
      · rw [min_eq_left H]
        push_cast
        have v := le_max_left (-(ℓ:ℝ)) ((ℓ:ℝ)-(n-i-j:ℕ)/2)
        linarith
      · rw [min_eq_right (by omega : (n-i-j)/2 ≤ 2*ℓ)]
        have v := le_max_right (-(ℓ:ℝ)) ((ℓ:ℝ)-(n-i-j:ℕ)/2)
        linarith
end
end SuperPolyChar2.Part58BExceptions


#print axioms SuperPolyChar2.Part58BExceptions.common_square_normalized
