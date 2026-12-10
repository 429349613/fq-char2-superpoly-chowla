import SuperPolyChar2.Part43c4PrimePowerMarks

/-! # Exact bilinear decomposition of a natural almost-prime layer -/

namespace SuperPolyChar2.Part43c

open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A SuperPolyChar2.Part40f
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

private theorem sum_monic_divisibility (n : ℕ) {b : K[X]} (hb : b.Monic) (hbn : b.natDegree≤n)
    (g : K[X] → K[X] → ℝ) :
    (∑ F : MonicDegK K n, if b ∣ F.1 then g (F.1 /ₘ b) F.1 else 0) =
      ∑ a : MonicDegK K (n-b.natDegree), g a.1 (b*a.1) := by
  classical
  let lift (a : MonicDegK K (n-b.natDegree)) : MonicDegK K n :=
    ⟨b*a.1,hb.mul a.2.1,by rw [Polynomial.natDegree_mul hb.ne_zero a.2.1.ne_zero,a.2.2]; omega⟩
  have hI : Function.Injective lift := by
    intro x y hxy
    exact Subtype.ext (mul_left_cancel₀ hb.ne_zero (congrArg Subtype.val hxy))
  have he : (univ : Finset (MonicDegK K n)).filter (fun F => b ∣ F.1) = univ.image lift := by
    ext F
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨a,ha⟩
      have ham := Polynomial.Monic.of_mul_monic_left hb (ha ▸ F.2.1)
      have hdeg : b.natDegree+a.natDegree=n := by rw [←F.2.2,ha,Polynomial.natDegree_mul hb.ne_zero ham.ne_zero]
      exact ⟨⟨a,ham,by omega⟩,Subtype.ext ha.symm⟩
    · rintro ⟨a,rfl⟩
      exact dvd_mul_right b a.1
  rw [←sum_filter,he,sum_image hI.injOn]
  simp [lift,Polynomial.mul_divByMonic_cancel_left _ hb]

noncomputable def shortWeight (K : Type*) [Field K] [Fintype K] (B j : ℕ) (b : K[X]) : ℝ :=
  if b ∈ (monicIrredFinsetK K B).image (fun P => P^j) then 1 else 0

theorem shortWeight_bounded (B j : ℕ) (b : K[X]) : |shortWeight K B j b| ≤ 1 := by
  unfold shortWeight
  split_ifs <;> norm_num

private theorem sum_prime_powers {B j : ℕ} (hj : 1≤j) (g : K[X]→ℝ) :
    ∑ P ∈ monicIrredFinsetK K B, g (P^j) =
      ∑ b : MonicDegK K (j*B), shortWeight K B j b.1 * g b.1 := by
  classical
  let S := monicIrredFinsetK K B
  let V := S.image (fun P => P^j)
  have hinj : Set.InjOn (fun P : K[X] => P^j) ↑S := by
    intro P hP Q hQ he
    have hp := mem_monicIrredFinsetK_iff.mp hP
    have hq := mem_monicIrredFinsetK_iff.mp hQ
    change P^j=Q^j at he
    have hpd : P ∣ Q^j := by rw [← he]; exact dvd_pow_self P (by omega)
    exact monic_prime_dvd_prime_eq hp.1 hq.1
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp.2.1)
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hq.2.1)
      ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hp.2.1).dvd_of_dvd_pow hpd)
  have hV (b : K[X]) (hb : b∈V) : b.Monic ∧ b.natDegree=j*B := by
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hb
    have hp := mem_monicIrredFinsetK_iff.mp hP
    exact ⟨hp.1.pow j,by rw [hp.1.natDegree_pow,hp.2.2]⟩
  have hfin (b : MonicDegK K (j*B)) : shortWeight K B j b.1*g b.1 =
      if b.1∈V then g b.1 else 0 := by
    by_cases hh : b.1∈V <;> simp [shortWeight,V,S] at hh ⊢
  calc _ = ∑ b ∈ V, g b := (sum_image hinj).symm
    _ = ∑ b ∈ (univ : Finset (MonicDegK K (j*B))).filter (fun b => b.1∈V), g b.1 := by
        symm
        apply sum_nbij' Subtype.val (fun b => if hb : b∈V then ⟨b,hV b hb⟩ else ⟨X^(j*B),monic_X_pow _,natDegree_X_pow _⟩)
        · exact fun b hb => (mem_filter.mp hb).2
        · intro b hb; simp [hb]
        · intro b hb; simp [(mem_filter.mp hb).2]
        · intro b hb; simp [hb]
        · exact fun _ _ => rfl
    _ = _ := by rw [sum_filter]; exact (sum_congr rfl (fun b _ => hfin b)).symm

private theorem window_missing_iff {F : K[X]} (D : Finset ℕ) :
    markCount (primeRange K D) F=0 ↔ ∀ P ∈ irredSuppK F, P.natDegree ∉ D := by
  classical
  rw [markCount,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro hz P hp hd
    have hh := hz P (mem_primeRange.mpr ⟨monic_of_mem_irredSuppK hp,irreducible_of_mem_irredSuppK hp,hd⟩)
    exact (Nat.ne_of_gt (multK_pos_of_mem_irredSuppK hp)) hh
  · intro hh P hP
    have hnot : P ∉ irredSuppK F := fun h => hh P h (mem_primeRange.mp hP).2.2
    simpa only [multK,irredSuppK,Multiset.mem_toFinset,Multiset.count_eq_zero] using hnot

private theorem raw_layer_sum (n s : ℕ) (g : K[X]→ℝ) :
    ∑ F ∈ layer K n s, g F = ∑ F : MonicDegK K n, if bigOmega F.1=s then g F.1 else 0 := by
  classical
  rw [layer,sum_filter,sum_image Subtype.val_injective.injOn]

private theorem raw_missing_sum (n s lo hi : ℕ) (g : K[X]→ℝ) :
    ∑ F ∈ missing K s n lo hi, g F = ∑ F : MonicDegK K n,
      if bigOmega F.1=s ∧ markCount (primeRange K (Icc lo hi)) F.1=0 then g F.1 else 0 := by
  classical
  rw [missing,sum_filter,raw_layer_sum]
  apply sum_congr rfl
  intro F _
  simp only [← window_missing_iff]
  split_ifs <;> tauto

private theorem sum_primeRange (D : Finset ℕ) (g : K[X]→ℝ) :
    ∑ P ∈ primeRange K D, g P = ∑ d ∈ D, ∑ P ∈ monicIrredFinsetK K d, g P := by
  classical
  apply sum_biUnion
  intro a _ b _ hab
  apply disjoint_left.mpr
  intro P hPa hPb
  exact hab ((mem_monicIrredFinsetK_iff.mp hPa).2.2.symm.trans (mem_monicIrredFinsetK_iff.mp hPb).2.2)

noncomputable def markedBlock (S : Finset K[X]) (s n B j : ℕ) (g : K[X]→ℝ) : ℝ :=
  ∑ a : MonicDegK K (n-j*B), ∑ b : MonicDegK K (j*B),
    longWeight S s j a.1 * shortWeight K B j b.1 * g (b.1*a.1)

private theorem prime_block (S : Finset K[X]) (s n B j : ℕ) (g : K[X]→ℝ)
    (hj : 1≤j) (hfit : j*B≤n) :
    (∑ P ∈ monicIrredFinsetK K B, ∑ F : MonicDegK K n,
      (if P^j ∣ F.1 then longWeight S s j (F.1 /ₘ P^j) else 0)*g F.1) =
      markedBlock S s n B j g := by
  classical
  calc _ = ∑ P ∈ monicIrredFinsetK K B, ∑ a : MonicDegK K (n-j*B),
            longWeight S s j a.1 * g (P^j*a.1) := by
          apply sum_congr rfl
          intro P hP
          have hp := mem_monicIrredFinsetK_iff.mp hP
          have hdeg : (P^j).natDegree = j*B := by rw [hp.1.natDegree_pow,hp.2.2]
          simp_rw [ite_mul,zero_mul]
          have hh := sum_monic_divisibility n (hp.1.pow j) (hdeg.trans_le hfit)
            (fun a F => longWeight S s j a*g F)
          exact hh.trans (congrArg (fun m => ∑ a : MonicDegK K m,
            longWeight S s j a.1 * g (P^j*a.1)) (congrArg (n-·) hdeg))
    _ = _ := by
      rw [sum_comm,markedBlock]
      apply sum_congr rfl
      intro a _
      rw [←mul_sum,sum_prime_powers hj (fun b => g (b*a.1)),mul_sum]
      apply sum_congr rfl
      intro b _
      ring

/-- Exact natural-measure decomposition. The blocks are normalized only when
the Type II estimate is applied. -/
theorem layer_sum_decomposition (s n lo hi : ℕ) (hfit : s*hi≤n) (g : K[X]→ℝ) :
    ∑ F ∈ layer K n s, g F = (∑ F ∈ missing K s n lo hi, g F) +
      ∑ j ∈ Icc 1 s, ∑ B ∈ Icc lo hi, markedBlock (primeRange K (Icc lo hi)) s n B j g := by
  classical
  let D := Icc lo hi
  let S := primeRange K D
  let w (F P : K[X]) (j : ℕ) := if P^j ∣ F then longWeight S s j (F/ₘP^j) else (0:ℝ)
  have hloc (F : MonicDegK K n) : (if bigOmega F.1=s then g F.1 else 0) =
      (if bigOmega F.1=s ∧ markCount S F.1=0 then g F.1 else 0) +
      ∑ j ∈ Icc 1 s, ∑ d ∈ D, ∑ P ∈ monicIrredFinsetK K d, w F.1 P j * g F.1 := by
    have hloc' := marked_layer_identity S (fun P hP =>
      ⟨(mem_primeRange.mp hP).1,(mem_primeRange.mp hP).2.1⟩) s F.2.1
    change (∑ P ∈ S, ∑ j ∈ Icc 1 s, w F.1 P j)=_ at hloc'
    simp_rw [←sum_primeRange,←sum_mul]
    rw [sum_comm (s:=Icc 1 s) (t:=S),hloc']
    by_cases h1 : bigOmega F.1=s <;> by_cases h2 : markCount S F.1=0 <;>
      simp [h1,h2,Nat.pos_of_ne_zero] at *
  rw [raw_layer_sum,raw_missing_sum,sum_congr rfl (fun F _ => hloc F),sum_add_distrib]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  apply sum_congr rfl
  intro B hB
  rw [sum_comm]
  exact prime_block S s n B j g (mem_Icc.mp hj).1
    ((Nat.mul_le_mul (mem_Icc.mp hj).2 (mem_Icc.mp hB).2).trans hfit)

end SuperPolyChar2.Part43c
