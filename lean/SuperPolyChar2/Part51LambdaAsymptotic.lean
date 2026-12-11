import SuperPolyChar2.Part51LambdaTransfer
import SuperPolyChar2.Part51BoundaryTransfer
import SuperPolyChar2.Part51TypeITransfer
import SuperPolyChar2.Part51Schedule

/-! # Liouville bounds from uniform square-residue Möbius estimates -/

namespace SuperPolyChar2.Part51LambdaAsymptotic

open scoped Classical
open Polynomial SuperPolyChar2.Part51 SuperPolyChar2.Part51LambdaTail
open SuperPolyChar2.Part51LambdaTransfer SuperPolyChar2.Part51BoundaryTransfer
open SuperPolyChar2.Part51TypeITransfer
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B
open Char2Chowla.Part1 Char2Chowla.Part29b Char2Chowla.Part27a3A

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] in
private theorem linearized_square_shift_dvd {d : ℕ} (A B S F H : K[X])
    (c : Fin d → K[X]) :
    S^2 ∣ linearized 1 A B c (F+S^2*H)-linearized 1 A B c F := by
  obtain ⟨U,hU⟩ : S^2 ∣ linearized 1 A (0:K[X]) c (S^2*H) := by
    refine ⟨linearized 1 A 0 (squareQuotientCoefficients S c) H, ?_⟩
    have h0 : linearized 1 A (0:K[X]) c 0 = S^2*(0:K[X]) := by
      simp [linearized, frobIter_eq_pow]
    simpa using linearized_square_quotient_class 1 A 0 0 S 0 H c h0
  refine ⟨U,?_⟩
  rw [← hU]
  unfold linearized
  simp only [one_mul, mul_add, add_zero, frobIter_eq_pow]
  have hpow (j : Fin d) :
      (F+S^2*H)^(2^(j:ℕ)) = F^(2^(j:ℕ))+(S^2*H)^(2^(j:ℕ)) :=
    add_pow_char_pow _ _ 2 _
  simp only [hpow,mul_add,add_pow_char _ _ 2,Finset.sum_add_distrib]
  ring

/-- The short signed peel separates exactly into residue classes, and only
the actual square-root classes contribute to its absolute bound. -/
theorem short_peel_normalized_bound {d n : ℕ} (A B S : K[X]) (c : Fin d → K[X])
    (hS : S.Monic) (hn : 2*S.natDegree ≤ n) (b : ℝ)
    (hMu : ∀ F₀ B₀ : K[X], F₀.degree < ((S^2).natDegree : WithBot ℕ) →
      linearized 1 A B c F₀ = S^2*B₀ →
      |monicAvg (n-2*S.natDegree) (fun H => (muK
        (linearized 1 A B₀ (squareQuotientCoefficients S c) H) : ℝ))| ≤ b) :
    |monicAvg n (fun F => (squarePeelMu (linearized 1 A B c F) S : ℝ))| ≤
      b * (Nat.card (ValueRootBox 1 A B c (S^2)) : ℝ) / (qK K : ℝ)^(2*S.natDegree) := by
  classical
  let R := (S^2).natDegree
  have hR : R = 2*S.natDegree := natDegree_pow S 2
  let : Fintype (degreeLT K R) := fintypeDegreeLTK K R
  let k := n-R
  let : Fintype (MonicDegK K n) := fintypeMonicDegK K n
  let : Fintype (MonicDegK K k) := fintypeMonicDegK K k
  have hRn : R ≤ n := hR ▸ hn
  let w (F : K[X]) : ℝ := squarePeelMu (linearized 1 A B c F) S
  let J := (Finset.univ : Finset (degreeLT K R)).filter (fun F₀ => S^2 ∣ linearized 1 A B c F₀.val)
  let t (F₀ : degreeLT K R) : ℝ := ∑ H : MonicDegK K k, w (F₀.val+S^2*H.val)
  have hsum : (∑ F : MonicDegK K n, w F.val) = ∑ F₀ : degreeLT K R, t F₀ :=
    sum_monic_classes (hS.pow 2) hRn w
  have hcut : (∑ F₀ : degreeLT K R, t F₀) = ∑ F₀ ∈ J, t F₀ := by
    symm
    apply Finset.sum_filter_of_ne
    intro F₀ _ hne
    by_contra hbad
    apply hne
    apply Finset.sum_eq_zero
    intro H _
    have hdiv : ¬ S^2 ∣ linearized 1 A B c (F₀.val+S^2*H.val) := fun h =>
      hbad (by simpa using dvd_sub h (linearized_square_shift_dvd A B S F₀.val H.val c))
    simp [w,squarePeelMu,hdiv]
  have ht (F₀ : degreeLT K R) (hJ : F₀ ∈ J) : |t F₀| ≤ b*(qK K : ℝ)^k := by
    obtain ⟨B₀,hB₀⟩ := (Finset.mem_filter.mp hJ).2
    have hpieces : t F₀ = ∑ H : MonicDegK K k, (muK
        (linearized 1 A B₀ (squareQuotientCoefficients S c) H.val) : ℝ) := by
      apply Finset.sum_congr rfl
      intro H _
      dsimp only [w]
      exact_mod_cast squarePeelMu_on_class 1 A B B₀ S F₀.val H.val c hS.ne_zero hB₀
    have h := hMu F₀.val B₀ (mem_degreeLT.mp F₀.property) hB₀
    rw [← hR] at h
    have hq' : 0 < (qK K : ℝ)^k := pow_pos qK_cast_pos _
    rw [monicAvg,abs_div,abs_of_pos hq',← hpieces] at h
    exact (div_le_iff₀ hq').mp h
  have hJ : J.card = Nat.card (ValueRootBox 1 A B c (S^2)) := by
    let e : {x : degreeLT K R // x∈J} ≃ ValueRootBox 1 A B c (S^2) :=
      { toFun := fun x => ⟨x.val.val,x.val.property,(Finset.mem_filter.mp x.property).2⟩
        invFun := fun x => ⟨⟨x.val,x.property.1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  have hM : |∑ F : MonicDegK K n, w F.val| ≤
      (Nat.card (ValueRootBox 1 A B c (S^2)) : ℝ)*(b*(qK K : ℝ)^k) := by
    rw [hsum,hcut]
    calc
      _ ≤ ∑ F₀ ∈ J, |t F₀| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ J, b*(qK K : ℝ)^k := Finset.sum_le_sum (fun F₀ h => ht F₀ h)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hJ]
  have hq : 0 < (qK K : ℝ) := qK_cast_pos
  have hp : (qK K : ℝ)^n = (qK K : ℝ)^k*(qK K : ℝ)^(2*S.natDegree) := by
    rw [← pow_add]
    congr 1
    dsimp [k]
    omega
  rw [monicAvg,abs_div,abs_of_pos (pow_pos hq _)]
  change |∑ F : MonicDegK K n, w F.val| / (qK K : ℝ)^n ≤ _
  refine (div_le_div_of_nonneg_right hM (pow_nonneg hq.le _)).trans_eq ?_
  rw [hp]
  field_simp

private theorem abs_finite_peel_le_one (W : Finset K[X]) (V : K[X])
    (hW : ∀ S ∈ W, S.Monic) :
    |∑ S ∈ W, (squarePeelMu V S : ℝ)| ≤ 1 := by
  classical
  by_cases hV : V=0
  · subst V
    have hz (S : K[X]) (hS : S ∈ W) : squarePeelMu 0 S=0 := by
      rw [squarePeelMu_of_eq (hW S hS).ne_zero (show (0:K[X])=S^2*0 by simp)]
      simp [muK]
    rw [Finset.sum_eq_zero (fun S hS => by rw [hz S hS,Int.cast_zero]),abs_zero]
    norm_num
  · obtain ⟨S,U,hS,hU,he⟩ := exists_monic_squarefree_quotient hV
    by_cases hmem : S∈W
    · have hsum := liouville_eq_sum_squarePeelMu W hW hmem hU he
      have hsum' : (lambdaK V : ℝ) = ∑ S ∈ W, (squarePeelMu V S : ℝ) := by exact_mod_cast hsum
      rw [← hsum']
      simp [lambdaK,hV,abs_pow]
    · have hz (T : K[X]) (hT : T∈W) : squarePeelMu V T=0 := by
        by_cases hdiv : T^2 ∣ V
        · obtain ⟨U',hU'⟩ := hdiv
          rw [squarePeelMu_of_eq (hW T hT).ne_zero hU']
          have hn : ¬ Squarefree U' := fun hh => hmem
            ((monic_squarefree_quotient_unique hS (hW T hT) hU hh (he.symm.trans hU')).symm ▸ hT)
          simp [muK,hn]
        · simp [squarePeelMu,hdiv]
      rw [Finset.sum_eq_zero (fun S hS => by rw [hz S hS,Int.cast_zero]),abs_zero]
      norm_num

private noncomputable def squareShell (m : ℕ) : Finset K[X] :=
  letI := fintypeMonicDegK K m
  (Finset.univ : Finset (MonicDegK K m)).image Subtype.val

omit [CharP K 2] in
private theorem mem_squareShell {S : K[X]} {m : ℕ} :
    S ∈ squareShell m ↔ S.Monic ∧ S.natDegree=m := by
  classical
  let : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  unfold squareShell
  constructor
  · intro hs
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hs
    exact s.property
  · intro hs
    exact Finset.mem_image.mpr ⟨(⟨S,hs⟩ : MonicDegK K m),Finset.mem_univ _,rfl⟩

private noncomputable def squareBox (L : Finset ℕ) : Finset K[X] :=
  L.biUnion squareShell

omit [CharP K 2] in
private theorem mem_squareBox {S : K[X]} {L : Finset ℕ} :
    S ∈ squareBox L ↔ S.Monic ∧ S.natDegree ∈ L := by
  classical
  simp only [squareBox, Finset.mem_biUnion,mem_squareShell]
  exact ⟨fun ⟨m,hm,hs,hsm⟩ => ⟨hs,hsm ▸ hm⟩,fun ⟨hm,hn⟩ => ⟨_,hn,hm,rfl⟩⟩

omit [CharP K 2] in
private theorem squareBox_sum (L : Finset ℕ) (f : K[X] → ℝ) :
    (∑ S ∈ squareBox L, f S) =
      ∑ m ∈ L, (letI := fintypeMonicDegK K m; ∑ S : MonicDegK K m, f S.val) := by
  classical
  unfold squareBox
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro m _
    let : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    unfold squareShell
    rw [Finset.sum_image (s := (Finset.univ : Finset (MonicDegK K m)))]
    exact fun _ _ _ _ h => Subtype.ext h
  · intro m _ j _ hmj
    refine Finset.disjoint_left.mpr fun S hm hj => hmj ?_
    exact ((mem_squareShell.mp hm).2.symm.trans (mem_squareShell.mp hj).2)

/-- The signed short part can be extended to all inputs. The cost of the
degenerate fibre is at most twice its mass, not its mass times the number
of candidate divisors. The remaining error is the actual tail shells. -/
theorem lambda_short_split_normalized {d n H : ℕ} (A B : K[X]) (c : Fin d → K[X])
    (hA : A ≠ 0) :
    |monicAvg n (fun F => (lambdaK (linearized 1 A B c F) : ℝ))| ≤
      (∑ S ∈ squareBox (Finset.range H),
        |monicAvg n (fun F => (squarePeelMu (linearized 1 A B c F) S : ℝ))|) +
      (∑ m ∈ Finset.Icc H (n/2+max A.natDegree B.natDegree),
        squareDivisorShellMass 1 A B c n m) + 2*(1/(qK K : ℝ))^(n/2) := by
  classical
  let : Fintype (MonicDegK K n) := fintypeMonicDegK K n
  let V (F : MonicDegK K n) := linearized 1 A B c F.val
  let Short := squareBox (K:=K) (Finset.range H)
  let Tail := squareBox (K:=K) (Finset.Icc H (n/2+max A.natDegree B.natDegree))
  let f (F : MonicDegK K n) : ℝ := lambdaK (V F)
  let w (F : MonicDegK K n) (S : K[X]) : ℝ := squarePeelMu (V F) S
  let g (F : MonicDegK K n) : ℝ := ∑ S ∈ Short, w F S
  let T (F : MonicDegK K n) : ℝ := ∑ S ∈ Tail, if S^2 ∣ V F then 1 else 0
  let E (F : MonicDegK K n) : ℝ := if split1K (V F)=0 then 2 else 0
  have hd : Disjoint Short Tail := by
    apply Finset.disjoint_left.mpr
    intro S hs ht
    have h₁ := Finset.mem_range.mp (mem_squareBox.mp hs).2
    have h₂ := (Finset.mem_Icc.mp (mem_squareBox.mp ht).2).1
    omega
  have hshort (S : K[X]) (hs : S∈Short) : S.Monic := (mem_squareBox.mp hs).1
  have htail (S : K[X]) (hs : S∈Tail) : S.Monic := (mem_squareBox.mp hs).1
  have hfg (F : MonicDegK K n) : |f F - g F| ≤ T F+E F := by
    by_cases hz : split1K (V F)=0
    · have hf : |f F| ≤ 1 := by dsimp [f]; unfold lambdaK; split_ifs <;> simp [abs_pow]
      have hg : |g F| ≤ 1 := abs_finite_peel_le_one Short (V F) hshort
      have ht : 0 ≤ T F := Finset.sum_nonneg (fun S _ => by split <;> norm_num)
      have h := (abs_sub _ _).trans (add_le_add hf hg)
      simp only [E,ite_eq_left hz]
      linarith
    · have hD : split1K (A*F.val+B)≠0 := by
        simpa only [V,odd_linearized] using hz
      obtain ⟨S,U,hS,hU,hV,hdeg⟩ := exists_bounded_monic_squarefree_quotient A B F c hD
      have hs : S∈Short∪Tail := by
        by_cases hh : S.natDegree<H
        · exact Finset.mem_union_left _ (mem_squareBox.mpr ⟨hS,Finset.mem_range.mpr hh⟩)
        · exact Finset.mem_union_right _ (mem_squareBox.mpr ⟨hS,Finset.mem_Icc.mpr ⟨by omega,hdeg⟩⟩)
      have he := liouville_eq_sum_squarePeelMu (Short∪Tail)
        (fun S hs => (Finset.mem_union.mp hs).elim (hshort S) (htail S)) hs hU hV
      have he' : f F=∑ S ∈ Short∪Tail, w F S := by dsimp [f,w,V]; exact_mod_cast he
      rw [he',Finset.sum_union hd,← show g F=(∑ S∈Short,w F S) by rfl,add_sub_cancel_left,
        show E F=0 by simp [E,hz],add_zero]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun S _ => abs_squarePeelMu_le_indicator (V F) S))
  have hsum : |∑ F : MonicDegK K n, f F| ≤
      (∑ S ∈ Short, |∑ F : MonicDegK K n, w F S|)+
      (∑ F : MonicDegK K n, T F)+(∑ F : MonicDegK K n, E F) := by
    have he : (∑ F : MonicDegK K n, f F) = (∑ F : MonicDegK K n, g F) +
      (∑ F : MonicDegK K n, (f F-g F)) := by rw [Finset.sum_sub_distrib]; ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [add_assoc]
    apply add_le_add
    · dsimp only [g]
      rw [Finset.sum_comm]
      exact Finset.abs_sum_le_sum_abs _ _
    · exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun F _ => hfg F)).trans_eq
          (Finset.sum_add_distrib))
  have hq : 0 < (qK K : ℝ)^n := pow_pos qK_cast_pos _
  have htailEq : (∑ F : MonicDegK K n, T F)/(qK K : ℝ)^n =
      ∑ m ∈ Finset.Icc H (n/2+max A.natDegree B.natDegree), squareDivisorShellMass 1 A B c n m := by
    dsimp only [T]
    rw [Finset.sum_comm,Finset.sum_div,squareBox_sum]
    apply Finset.sum_congr rfl
    intro m _
    unfold squareDivisorShellMass
    apply Finset.sum_congr rfl
    intro S _
    congr 1
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_ite]
    simp [V]
  have hE : (∑ F : MonicDegK K n, E F)/(qK K : ℝ)^n ≤ 2*(1/(qK K : ℝ))^(n/2) := by
    dsimp only [E]
    rw [Finset.sum_ite,Finset.sum_const,Finset.sum_const_zero,add_zero,nsmul_eq_mul]
    rw [← Fintype.card_subtype]
    have he := zero_odd_fiber_mass_le (n:=n) A B c hA
    rw [Nat.card_eq_fintype_card] at he
    rw [mul_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left he (by norm_num)
  simp only [monicAvg,abs_div,abs_of_pos hq]
  change |∑ F : MonicDegK K n, f F|/(qK K : ℝ)^n ≤ _
  apply (div_le_div_of_nonneg_right hsum hq.le).trans
  rw [add_div,add_div,Finset.sum_div,htailEq]
  exact add_le_add_right hE _

/-- A single fixed Euler factor controls all short signed residue sums. -/
theorem lambda_normalized_euler_tail {d n H : ℕ} (A B : K[X]) (c : Fin d → K[X])
    (hA : A ≠ 0) (hH : 2*H ≤ n) (b : ℝ) (hb : 0 ≤ b)
    (hMu : ∀ S F₀ B₀ : K[X], S.Monic → S.natDegree < H →
      F₀.degree < ((S^2).natDegree : WithBot ℕ) → linearized 1 A B c F₀ = S^2*B₀ →
      |monicAvg (n-2*S.natDegree) (fun H => (muK
        (linearized 1 A B₀ (squareQuotientCoefficients S c) H) : ℝ))| ≤ b) :
    |monicAvg n (fun F => (lambdaK (linearized 1 A B c F) : ℝ))| ≤
      b * (badPrimeRootFactor A : ℝ) * (∑' m, squareEulerLayer (K:=K) ((2:ℝ)^d) m) +
      (∑ m ∈ Finset.Icc H (n/2+max A.natDegree B.natDegree),
        squareDivisorShellMass 1 A B c n m) + 2*(1/(qK K : ℝ))^(n/2) := by
  have hsum := lambda_short_split_normalized (H:=H) (n:=n) A B c hA
  apply hsum.trans
  apply add_le_add_left
  apply add_le_add_left
  calc
    _ ≤ ∑ S ∈ squareBox (Finset.range H),
          b * (badPrimeRootFactor A : ℝ) * ((2:ℝ)^d)^(irredSuppK S).card /
            (qK K : ℝ)^(2*S.natDegree) := by
      apply Finset.sum_le_sum
      intro S hS
      obtain ⟨hm,h⟩ := mem_squareBox.mp hS
      have h' := Finset.mem_range.mp h
      have hbS := short_peel_normalized_bound A B S c hm (by omega) b
        (fun F₀ B₀ hF₀ hB₀ => hMu S F₀ B₀ hm h' hF₀ hB₀)
      have hcount := square_rootBox_le (Q:=1) (B:=B) c hm hA
      have hcount' : (Nat.card (ValueRootBox 1 A B c (S^2)) : ℝ) ≤
          (badPrimeRootFactor A : ℝ) * ((2:ℝ)^d)^(irredSuppK S).card := by
        rw [mul_comm]; exact_mod_cast hcount
      exact hbS.trans (by
        rw [mul_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcount' hb) (by positivity))
    _ = b*(badPrimeRootFactor A : ℝ) * ∑ m ∈ Finset.range H, squareEulerLayer (K:=K) ((2:ℝ)^d) m := by
      rw [squareBox_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      unfold squareEulerLayer
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      rw [S.property.2,mul_comm 2 m,pow_mul,mul_div_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (summable_squareEulerLayer (K:=K) (C:=(2:ℝ)^d) (one_le_pow₀ (by norm_num))).sum_le_tsum _
        (fun i _ => by unfold squareEulerLayer; exact Finset.sum_nonneg (fun _ _ => by positivity))

omit [CharP K 2] in
/-- Exact reduction of the absolute normalized original Liouville average
to the boundary-free transformed family. -/
theorem abs_liouville_boundary_avg {d n : ℕ} (Q A B : K[X]) (c : Fin d → K[X]) (hQ : Q ≠ 0) :
    |monicAvg n (fun F => (lambdaK (linearized Q A B c F) : ℝ))| =
      |monicAvg n (fun F => (lambdaK (linearized 1 (Q*A) (Q*B) (fun j => Q*c j) F) : ℝ))| := by
  have hq : |(lambdaK Q : ℝ)| = 1 := by simp [lambdaK,hQ,abs_pow]
  unfold monicAvg
  simp only [liouville_remove_leading_boundary Q A B _ c hQ, Int.cast_mul,← Finset.mul_sum]
  rw [mul_div_assoc,abs_mul,hq,one_mul]

omit [Fintype K] [CharP K 2] in
/-- Every coefficient of the transformed family stays at linear height
in the square-divisor cutoff, including the new constant term. -/
theorem square_quotient_height {d H h : ℕ} (A B S F₀ B₀ : K[X])
    (c : Fin d → K[X]) (hS : S.Monic) (hSH : S.natDegree < H)
    (ha : A.natDegree ≤ h) (hb : B.natDegree ≤ h)
    (hc : ∀ j, (c j).natDegree ≤ h)
    (hr : F₀.degree < ((S^2).natDegree : WithBot ℕ))
    (he : linearized 1 A B c F₀ = S^2*B₀) :
    B₀.natDegree ≤ 2*h+2^(d+2)*H ∧
      ∀ j, (squareQuotientCoefficients S c j).natDegree ≤ 2*h+2^(d+2)*H := by
  have hF : F₀.natDegree ≤ 2*H := by
    by_cases hz : F₀=0
    · simp [hz]
    · rw [degree_eq_natDegree hz,natDegree_pow] at hr
      have hh : F₀.natDegree < 2*S.natDegree := by exact_mod_cast hr
      omega
  have hlin : (linearized 1 A B c F₀).natDegree ≤ 2*h+2^(d+2)*H := by
    unfold linearized
    rw [one_mul]
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · apply natDegree_sum_le_of_forall_le
        intro j _
        rw [natDegree_pow,frobIter_eq_pow]
        have hp : 2^(j:ℕ) ≤ (2:ℕ)^d := Nat.pow_le_pow_right (by decide) (le_of_lt j.isLt)
        have ht := natDegree_mul_le_of_le (p:=c j) (q:=F₀^(2^(j:ℕ))) (hc j)
          (natDegree_pow_le_of_le _ hF)
        exact (Nat.mul_le_mul_left _ ht).trans (by rw [pow_add]; norm_num; nlinarith)
      · have hx := natDegree_mul_le_of_le (p:=A) (q:=F₀) ha hF
        have hp : 2 ≤ (2:ℕ)^(d+2) := by
          simpa only [pow_one] using Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 1≤d+2)
        exact hx.trans (by nlinarith)
    · exact hb.trans (by omega)
  constructor
  · by_cases hz : B₀=0
    · simp [hz]
    · rw [he,natDegree_mul (pow_ne_zero _ hS.ne_zero) hz] at hlin
      omega
  · intro j
    have hp : (2:ℕ)^d ≤ 2^(d+2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hx := squareQuotientCoefficients_degree_le S c j
    exact hx.trans (by
      have ht := Nat.mul_le_mul (Nat.sub_le (2^d) 1 |>.trans hp) (by omega : S.natDegree≤H)
      exact (Nat.add_le_add (hc j) ht).trans (by omega))

open Filter SuperPolyChar2.Part51Schedule

private theorem short_targetRate_le {n k : ℕ} (hn : 2 ≤ n) (hk : n≤2*k) (hkn : k≤n) :
    targetRate 0 k ≤ 2*targetRate 0 n := by
  have hkp : (0:ℝ)<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have hnp : (0:ℝ)<(n:ℝ) := by positivity
  have hlogk : 0 ≤ Real.log (k:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤k))
  have hle : Real.sqrt ((k:ℝ)*Real.log k) ≤ Real.sqrt ((n:ℝ)*Real.log n) :=
    Real.sqrt_le_sqrt (mul_le_mul (by exact_mod_cast hkn)
      (Real.log_le_log hkp (by exact_mod_cast hkn)) hlogk (by positivity))
  have hmul : (n:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast hk
  unfold targetRate
  simp only [Nat.cast_zero,zero_add]
  rw [← mul_div_assoc,div_le_div_iff₀ hkp hnp]
  exact (mul_le_mul_of_nonneg_right hle hnp.le).trans
    (by simpa only [mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg ((n:ℝ)*Real.log n)))

/-- The uniform Möbius input is required only over logarithmic coefficient
height and over the short range of transformed monic degrees. -/
def UniformShortMobius {d : ℕ} (A : K[X]) (c : Fin d → K[X]) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (k : ℕ) (B' : K[X]) (c' : Fin d → K[X]), n ≤ 2*k → k ≤ n →
      (B'.natDegree : ℝ) ≤ D*Real.log ((n:ℝ)+1) →
      (∀ j, ((c' j).natDegree : ℝ) ≤ D*Real.log ((n:ℝ)+1)) →
      (∀ j, c j ≠ 0 → c' j ≠ 0) →
      |monicAvg k (fun F => (muK (linearized 1 A B' c' F) : ℝ))| ≤ C*targetRate 0 k

set_option maxHeartbeats 1000000 in
/-- The actual normalized original Liouville average has the same
square-root logarithmic rate, once the height-uniform Möbius input is
provided. The two discarded pieces are bounded by inverse-square tails. -/
theorem liouville_eventual_rate_of_uniform_short_mu {d : ℕ} (Q A B : K[X])
    (c : Fin d → K[X]) (hQ : Q ≠ 0) (hA : A ≠ 0)
    (hMu : UniformShortMobius (Q*A) (fun j => Q*c j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |monicAvg n (fun F => (lambdaK (linearized Q A B c F) : ℝ))| ≤ C*targetRate 0 n := by
  let A₀ := Q*A
  let B₀ := Q*B
  let c₀ := fun j => Q*c j
  have hA₀ : A₀ ≠ 0 := mul_ne_zero hQ hA
  let q : ℝ := qK K
  have hq : 1 < q := by
    change (1:ℝ)<(Fintype.card K:ℝ)
    exact_mod_cast (Fintype.one_lt_card (α:=K))
  let r := (q+1)/2
  have hr : 1 < r := by dsimp [r]; linarith
  have hrq : r < q := by dsimp [r]; linarith
  let p := q/r
  have hp : 1 < p := (lt_div_iff₀ (by linarith : 0 < r)).mpr (by linarith)
  have hpq : p ≤ q := by
    apply (div_le_iff₀ (by linarith : 0 < r)).mpr
    nlinarith
  have ht : r/q=p⁻¹ := by dsimp [p]; field_simp
  obtain ⟨Ctail,hCt,htail⟩ := squareShellTail_le (K:=K) (d:=d) r hr hrq
  let a := max A₀.natDegree B₀.natDegree
  let h := max a (Finset.univ.sup fun j : Fin d => (c₀ j).natDegree)
  let D : ℝ := 2*h+(2:ℝ)^(d+2)*(2/Real.log p+1)
  have hlogp := Real.log_pos hp
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨Cmu,hCm,hMu'⟩ := hMu D hD
  let E : ℝ := (badPrimeRootFactor A₀ : ℝ)*(∑' m, squareEulerLayer (K:=K) ((2:ℝ)^d) m)
  have hE : 0 ≤ E := by
    apply mul_nonneg (Nat.cast_nonneg _)
    exact tsum_nonneg (fun i => by unfold squareEulerLayer; exact Finset.sum_nonneg (fun _ _ => by positivity))
  let T : ℝ := Ctail*(badPrimeRootFactor A₀ : ℝ)*q^(2*a)/(1-r/q)
  have hden : 0 < 1-r/q := sub_pos.mpr ((div_lt_one (by linarith)).mpr hrq)
  have hT : 0 ≤ T := by dsimp [T]; exact div_nonneg (by positivity) hden.le
  refine ⟨2*Cmu*E+T+2,by positivity,?_⟩
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop _
  filter_upwards [hMu',eventually_cutoff_slack (C:=0) (by norm_num) hp,hlog,
    eventually_ge_atTop (2:ℕ)] with n hmun hcut hln hn
  let H := tailCutoff p n
  have hH : (H:ℝ)≤n/16 := hcut.1
  have h4 : 4*H≤n := by
    have hh : 4*(H:ℝ)≤(n:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact_mod_cast hh
  have hln' : 1 ≤ Real.log ((n:ℝ)+1) := hln.trans (Real.log_le_log (by positivity) (by linarith))
  have hHe : (H:ℝ) ≤ (2/Real.log p+1)*Real.log ((n:ℝ)+1) := by
    have ht := (tailCutoff_bounds hp n).1
    dsimp [H]
    linarith only [ht,hln',show 2*Real.log ((n:ℝ)+1)/Real.log p =
      (2/Real.log p)*Real.log ((n:ℝ)+1) by ring]
  have hhBound : ((↑(2*h+2^(d+2)*H):ℕ):ℝ) ≤ D*Real.log ((n:ℝ)+1) := by
    push_cast
    dsimp [D]
    have hpow : (0:ℝ)≤2^(d+2) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hHe hpow,
      mul_le_mul_of_nonneg_left hln' (show (0:ℝ)≤2*h by positivity)]
  have hshort : ∀ S F₀ U : K[X], S.Monic → S.natDegree < H →
      F₀.degree < ((S^2).natDegree : WithBot ℕ) → linearized 1 A₀ B₀ c₀ F₀=S^2*U →
      |monicAvg (n-2*S.natDegree) (fun F => (muK
        (linearized 1 A₀ U (squareQuotientCoefficients S c₀) F) : ℝ))| ≤ 2*Cmu*targetRate 0 n := by
    intro S F₀ U hm hSH hF he
    let k := n-2*S.natDegree
    have hnk : n≤2*k := by dsimp [k]; omega
    have hkn : k≤n := Nat.sub_le _ _
    have hcc (j : Fin d) : (c₀ j).natDegree≤h :=
      (Finset.le_sup (f:=fun j : Fin d => (c₀ j).natDegree) (Finset.mem_univ j)).trans (le_max_right _ _)
    obtain ⟨hU,hcoef⟩ := square_quotient_height A₀ B₀ S F₀ U c₀ hm hSH
      ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
      hcc hF he
    have hu' : (U.natDegree:ℝ)≤D*Real.log ((n:ℝ)+1) := (by exact_mod_cast hU : _ ≤ (↑(2*h+2^(d+2)*H):ℝ)).trans hhBound
    have hc' : ∀ j, ((squareQuotientCoefficients S c₀ j).natDegree:ℝ)≤D*Real.log ((n:ℝ)+1) := by
      intro j
      exact (by exact_mod_cast hcoef j : _ ≤ (↑(2*h+2^(d+2)*H):ℝ)).trans hhBound
    have hne (j : Fin d) (h' : c₀ j≠0) : squareQuotientCoefficients S c₀ j≠0 := by
      unfold squareQuotientCoefficients
      exact mul_ne_zero h' (pow_ne_zero _ hm.ne_zero)
    exact (hmun k U _ hnk hkn hu' hc' hne).trans
      (by simpa only [mul_assoc,mul_comm,mul_left_comm] using
        mul_le_mul_of_nonneg_left (short_targetRate_le hn hnk hkn) hCm)
  have hfull := lambda_normalized_euler_tail (n:=n) (H:=H) A₀ B₀ c₀ hA₀ (by omega)
    (2*Cmu*targetRate 0 n) (by positivity [targetRate_nonneg 0 n]) hshort
  rw [abs_liouville_boundary_avg Q A B c hQ]
  refine hfull.trans ?_
  have htail' := htail 1 A₀ B₀ c₀ n H a hA₀
  have hR : (r/q)^H ≤ ((n:ℝ)+1)⁻¹^2 := by
    rw [ht,inv_pow]
    exact (tailCutoff_bounds hp n).2
  have hZ : (1/q)^(n/2) ≤ ((n:ℝ)+1)⁻¹^2 := by
    calc
      _ ≤ (1/p)^(n/2) := pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by linarith) hpq) _
      _ ≤ (1/p)^H := pow_le_pow_of_le_one (by positivity) (by rw [one_div]; exact (inv_le_one₀ (by linarith)).mpr hp.le) (by omega)
      _ = (r/q)^H := by rw [ht,one_div]
      _ ≤ _ := hR
  have hRate : ((n:ℝ)+1)⁻¹^2 ≤ targetRate 0 n := by
    have hn' : (2:ℝ)≤n := by exact_mod_cast hn
    refine le_trans ?_ (targetRate_ge_inv (m:=0) hn hln)
    rw [inv_pow]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have htail'' :
      (∑ m ∈ Finset.Icc H (n/2+a), squareDivisorShellMass 1 A₀ B₀ c₀ n m) ≤ T*targetRate 0 n := by
    refine htail'.trans ?_
    change Ctail*(badPrimeRootFactor A₀:ℝ)*q^(2*a)*((r/q)^H/(1-r/q)) ≤ _
    have hm := mul_le_mul_of_nonneg_left (hR.trans hRate) hT
    convert hm using 1
    dsimp [T]
    ring
  change 2*Cmu*targetRate 0 n * (badPrimeRootFactor A₀:ℝ) *
      (∑' m, squareEulerLayer (K:=K) ((2:ℝ)^d) m) + _ + _ ≤ _
  calc
    _ ≤ 2*Cmu*targetRate 0 n * (badPrimeRootFactor A₀:ℝ) *
        (∑' m, squareEulerLayer (K:=K) ((2:ℝ)^d) m) +
        T*targetRate 0 n + 2*targetRate 0 n :=
      add_le_add (add_le_add_right htail'' _) (mul_le_mul_of_nonneg_left (hZ.trans hRate) (by norm_num))
    _ = _ := by dsimp [E]; ring

/-- Conditional cancellation of the original means, not merely the
means of the square-quotient families. -/
theorem tendsto_liouville_of_uniform_short_mu {d : ℕ} (Q A B : K[X])
    (c : Fin d → K[X]) (hQ : Q≠0) (hA : A≠0)
    (hMu : UniformShortMobius (Q*A) (fun j => Q*c j)) :
    Tendsto (fun n => monicAvg n (fun F => (lambdaK (linearized Q A B c F):ℝ)))
      atTop (nhds 0) := by
  obtain ⟨C,_,h⟩ := liouville_eventual_rate_of_uniform_short_mu Q A B c hQ hA hMu
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (by simpa only [mul_zero] using (tendsto_targetRate_zero 0).const_mul C)
  simpa only [Real.norm_eq_abs] using h

omit [CharP K 2] in
/-- Type I normalization with the fixed common factor J removed. The
residual modulus M0 is coprime to B0 and divides every additive
coefficient. In particular its primes cannot divide the residual
value itself. No squarefreeness assumption is made on M. -/
theorem typeI_lambda_remove_fixed_factor {d n : ℕ} (Q A B M : K[X])
    (c : Fin d → K[X]) (hM : M.Monic) (hMn : M.natDegree≤n) :
    ∃ J M₀ B₀ : K[X], J.Monic ∧ M₀.Monic ∧ J=monicGcdK M B ∧ M=J*M₀ ∧
      B=J*B₀ ∧ IsCoprime M₀ B₀ ∧
      ∃ c' : Fin d → K[X], (∀ j, M₀ ∣ c' j) ∧
        (∀ P : K[X], Prime P → P ∣ M₀ → ∀ H : K[X],
          ¬ P ∣ linearized (Q*J) (A*M₀) B₀ c' H) ∧
        |multipleAvg M n (fun F => (lambdaK (linearized Q A B c F):ℝ))| =
          |monicAvg (n-M.natDegree) (fun H => (lambdaK (linearized (Q*J) (A*M₀) B₀ c' H):ℝ))| := by
  let J := monicGcdK M B
  obtain ⟨hJ,hM₀,hM',hB',hcop⟩ :=
    SuperPolyChar2.Part36b2a.coprime_quotient_by_monicGcdK (a:=M) (b:=B) hM
  let M₀ := M /ₘ J
  let B₀ := B /ₘ J
  obtain ⟨c',hc',hform⟩ := typeI_remove_fixed_factor Q A J M₀ B₀ c
  refine ⟨J,M₀,B₀,hJ,hM₀,rfl,hM',hB',hcop,c',hc',?_,?_⟩
  · intro P hP hp H
    exact typeI_removed_factor_residue Q A J M₀ B₀ P H c' hc' hcop hP hp
  · rw [multipleAvg_eq_monicAvg hM hMn]
    have hlam (H : K[X]) : lambdaK (linearized Q A B c (M*H)) =
        lambdaK J*lambdaK (linearized (Q*J) (A*M₀) B₀ c' H) := by
      convert congrArg lambdaK (hform H) using 1
      · rw [← hM',← hB']
      · rw [lambdaK_mul]
    have hj0 : J≠0 := hJ.ne_zero
    have hj : |(lambdaK J:ℝ)|=1 := by simp [lambdaK,hj0,abs_pow]
    unfold monicAvg
    simp only [hlam,Int.cast_mul,← Finset.mul_sum]
    rw [mul_div_assoc,abs_mul,hj,one_mul]

/-- On positive monic degrees the zero-conductor rate is precisely the
usual square-root logarithmic rate. -/
theorem targetRate_zero_eq_sqrt_log_div {n : ℕ} (hn : 0<n) :
    targetRate 0 n = Real.sqrt (Real.log (n:ℝ)/(n:ℝ)) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hlog : 0≤Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (Nat.succ_le_of_lt hn))
  simp only [targetRate,Nat.cast_zero,zero_add,Real.sqrt_mul hn'.le,Real.sqrt_div hlog]
  have hsq : Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ)=n := by rw [← sq,Real.sq_sqrt hn'.le]
  rw [div_eq_div_iff (by positivity) (Real.sqrt_ne_zero'.mpr hn')]
  rw [mul_assoc, mul_comm (Real.sqrt (n:ℝ)),mul_assoc,hsq]

/-- Conditional square-root logarithmic bound in standard asymptotic
notation for the actual normalized Liouville mean. -/
theorem liouville_isBigO_of_uniform_short_mu {d : ℕ} (Q A B : K[X])
    (c : Fin d → K[X]) (hQ : Q≠0) (hA : A≠0)
    (hMu : UniformShortMobius (Q*A) (fun j => Q*c j)) :
    Asymptotics.IsBigO atTop
      (fun n => monicAvg n (fun F => (lambdaK (linearized Q A B c F):ℝ)))
      (fun n : ℕ => Real.sqrt (Real.log (n:ℝ)/(n:ℝ))) := by
  obtain ⟨C,_,hb⟩ := liouville_eventual_rate_of_uniform_short_mu Q A B c hQ hA hMu
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [hb,eventually_ge_atTop (1:ℕ)] with n h hn
  have hpos : 0<n := hn
  simpa only [targetRate_zero_eq_sqrt_log_div hpos,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] using h

end SuperPolyChar2.Part51LambdaAsymptotic
