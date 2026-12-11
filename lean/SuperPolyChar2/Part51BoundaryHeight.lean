import SuperPolyChar2.Part51BoundaryTransfer
import SuperPolyChar2.Part51TypeITransfer
import SuperPolyChar2.Part51Schedule

/-! # Height-uniform transfer through a squarefree boundary -/

namespace SuperPolyChar2.Part51BoundaryHeight

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A Char2Chowla.Part27b1 Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C Char2Chowla.Part29b Char2Chowla.Part29c1
open SuperPolyChar2.Part32b SuperPolyChar2.Part32a SuperPolyChar2.Part36a
open SuperPolyChar2.Part51 SuperPolyChar2.Part51BoundaryTransfer SuperPolyChar2.Part51TypeITransfer
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The boundary gcd depends only on the residue class. -/
noncomputable def boundaryGcd {d : ℕ} (Q A B F₀ : K[X]) (c : Fin d → K[X]) : K[X] :=
  monicGcdK Q (linearized Q A B c F₀)

/-- The residual squarefree boundary. -/
noncomputable def boundaryRest {d : ℕ} (Q A B F₀ : K[X]) (c : Fin d → K[X]) : K[X] :=
  Q /ₘ boundaryGcd Q A B F₀ c

noncomputable def boundaryLinear {d : ℕ} (Q A B F₀ : K[X]) (c : Fin d → K[X]) : K[X] :=
  A*Q*(boundaryRest Q A B F₀ c)^2

noncomputable def boundaryConstant {d : ℕ} (Q A B F₀ : K[X]) (c : Fin d → K[X]) : K[X] :=
  boundaryRest Q A B F₀ c * (linearized Q A B c F₀ /ₘ boundaryGcd Q A B F₀ c)

noncomputable def boundaryCoefficients {d : ℕ} (Q A B F₀ : K[X]) (c : Fin d → K[X])
    (j : Fin d) : K[X] :=
  boundaryRest Q A B F₀ c * c j * frobIter (j : ℕ) (Q^2)

set_option maxHeartbeats 1000000 in
omit [Fintype K] in
/-- Explicit quotient of Q times the entire boundary-class family. -/
theorem boundary_class_quotient {d : ℕ} (Q A B F₀ H : K[X]) (c : Fin d → K[X])
    (hQ : Q.Monic) :
    Q*linearized Q A B c (F₀+Q^2*H) =
      (boundaryGcd Q A B F₀ c)^2 * linearized 1 (boundaryLinear Q A B F₀ c)
        (boundaryConstant Q A B F₀ c) (boundaryCoefficients Q A B F₀ c) H := by
  let G₀ := linearized Q A B c F₀
  let g := boundaryGcd Q A B F₀ c
  let R := boundaryRest Q A B F₀ c
  let b := G₀ /ₘ g
  obtain ⟨hg,hR,hQR,hG,hcop⟩ :=
    SuperPolyChar2.Part36b2a.coprime_quotient_by_monicGcdK (a:=Q) (b:=G₀) hQ
  change Q=g*R at hQR
  change G₀=g*b at hG
  have hh : boundaryLinear Q A B F₀ c = g*R^3*A := by
    change A*Q*R^2=_
    rw [hQR]
    ring
  have hC (j : Fin d) : boundaryCoefficients Q A B F₀ c j =
      R*c j*frobIter (j:ℕ) ((g*R)^2) := by
    change R*c j*frobIter (j:ℕ) (Q^2)=_
    exact congrArg (fun x => R*c j*frobIter (j:ℕ) (x^2)) hQR
  have hC' : boundaryCoefficients Q A B F₀ c =
      fun j => R*c j*frobIter (j:ℕ) ((g*R)^2) := funext hC
  have hL := congrArg (fun x => x*linearized x A B c (F₀+x^2*H)) hQR
  have hV : linearized (g*R) A B c F₀ = g*b := by
    exact ((congrArg (fun x => linearized x A B c F₀) hQR).symm.trans hG)
  have hh' := linearized_boundary_class g R A B b c F₀ H hV
  rw [hh,hC']
  exact hL.trans hh'.symm

omit [Fintype K] in
/-- The explicit quotient retains the actual Möbius sign on all good
boundary classes, including classes with a boundary prime to order one. -/
theorem boundary_good_class_explicit {d : ℕ} (Q A B F₀ : K[X]) (c : Fin d → K[X])
    (hQ : Q.Monic) (hs : Squarefree Q)
    (hgood : ∀ P : K[X], ¬ IsUnit P → P ∣ Q → ¬ P^2 ∣ linearized Q A B c F₀) (H : K[X]) :
    muK (linearized Q A B c (F₀+Q^2*H)) =
      muK Q * muK (linearized 1 (boundaryLinear Q A B F₀ c)
        (boundaryConstant Q A B F₀ c) (boundaryCoefficients Q A B F₀ c) H) := by
  let G₀ := linearized Q A B c F₀
  let g := boundaryGcd Q A B F₀ c
  let R := boundaryRest Q A B F₀ c
  let b := G₀ /ₘ g
  obtain ⟨hg,hR,hQR,hG,hrB⟩ :=
    SuperPolyChar2.Part36b2a.coprime_quotient_by_monicGcdK (a:=Q) (b:=G₀) hQ
  change g.Monic at hg
  change R.Monic at hR
  change Q=g*R at hQR
  change G₀=g*b at hG
  change IsCoprime R b at hrB
  let Z := (∑ j : Fin d, (c j * frobIter (j : ℕ) (Q ^ 2 * H)) ^ 2) + A*g*R*H
  let V := b+R*Z
  have hFV : linearized Q A B c (F₀ + Q ^ 2 * H) = g*V := by
    rw [linearized_translate, show linearized Q A B c F₀ = g*b from hG]
    unfold linearized V Z
    rw [hQR]
    ring
  have hrV : IsCoprime R V := by
    obtain ⟨u,v,huv⟩ := hrB
    refine ⟨u-v*Z,v,?_⟩
    dsimp [V]
    linear_combination huv
  have hgV : IsCoprime g V := by
    apply isRelPrime_iff_isCoprime.mp
    intro P hPg hPv
    by_contra hnu
    exact hgood P hnu (hPg.trans (hQR ▸ dvd_mul_right g R))
      ((square_boundary_divisibility Q A B P c F₀ H (hPg.trans (hQR ▸ dvd_mul_right g R))).mp
        (by rw [hFV, pow_two]; exact mul_dvd_mul hPg hPv))
  obtain ⟨hcop,_,hsR⟩ := squarefree_mul_iff.mp (hQR ▸ hs)
  have hW : linearized 1 (boundaryLinear Q A B F₀ c) (boundaryConstant Q A B F₀ c)
      (boundaryCoefficients Q A B F₀ c) H=R*V := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg.ne_zero)
    rw [← boundary_class_quotient Q A B F₀ H c hQ, hFV, hQR]
    ring
  rw [hFV,hW,hQR]
  exact mobius_boundary_transfer _ _ _ (isRelPrime_iff_isCoprime.mp hcop) hgV hrV hsR

omit [Fintype K] [CharP K 2] in
private theorem degree_linearized_boundary_bound {d h : ℕ} (Q A B F₀ : K[X])
    (c : Fin d → K[X]) (hq : Q.natDegree ≤ h) (ha : A.natDegree ≤ h) (hb : B.natDegree ≤ h)
    (hc : ∀ j, (c j).natDegree ≤ h) (hF : F₀.natDegree ≤ 2*h) :
    (linearized Q A B c F₀).natDegree ≤ (3+2^(d+2))*h := by
  unfold linearized
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · refine (natDegree_mul_le_of_le hq (n := (2+2^(d+2))*h) ?_).trans ?_
      · apply natDegree_sum_le_of_forall_le
        intro j _
        rw [natDegree_pow,frobIter_eq_pow]
        have hp : 2^(j:ℕ) ≤ (2:ℕ)^d := Nat.pow_le_pow_right (by decide) (le_of_lt j.isLt)
        have ht := natDegree_mul_le_of_le (p:=c j) (q:=F₀^(2^(j:ℕ))) (hc j)
          (natDegree_pow_le_of_le _ hF)
        exact (Nat.mul_le_mul_left _ ht).trans (by rw [pow_add,add_mul]; norm_num; nlinarith)
      · rw [add_mul,add_mul]
        omega
    · have hx := natDegree_mul_le_of_le (p:=A) (q:=F₀) ha hF
      exact hx.trans (by rw [add_mul]; omega)
  · exact hb.trans (by rw [add_mul]; omega)

omit [Fintype K] [CharP K 2] in
/-- The explicit class witnesses preserve every nonzero coefficient and
inflate the coefficient height by at most a fixed factor in d. -/
theorem boundary_witness_height {d h : ℕ} (Q A B F₀ : K[X]) (c : Fin d → K[X])
    (hQ : Q.Monic) (hA : A≠0)
    (hq : Q.natDegree ≤ h) (ha : A.natDegree ≤ h) (hb : B.natDegree ≤ h)
    (hc : ∀ j, (c j).natDegree ≤ h) (hF : F₀.natDegree ≤ 2*h) :
    boundaryLinear Q A B F₀ c ≠ 0 ∧
      (∀ j, c j≠0 → boundaryCoefficients Q A B F₀ c j ≠ 0) ∧
      (boundaryLinear Q A B F₀ c).natDegree ≤ 5*h ∧
      (boundaryConstant Q A B F₀ c).natDegree ≤ (4+2^(d+2))*h ∧
      ∀ j, (boundaryCoefficients Q A B F₀ c j).natDegree ≤ (2+2^(d+1))*h := by
  let G₀ := linearized Q A B c F₀
  let g := boundaryGcd Q A B F₀ c
  let R := boundaryRest Q A B F₀ c
  let b := G₀ /ₘ g
  obtain ⟨hg,hR,hQR,hG,_⟩ :=
    SuperPolyChar2.Part36b2a.coprime_quotient_by_monicGcdK (a:=Q) (b:=G₀) hQ
  change g.Monic at hg
  change R.Monic at hR
  change Q=g*R at hQR
  change G₀=g*b at hG
  have hr : R.natDegree ≤ h := by
    rw [hQR,natDegree_mul hg.ne_zero hR.ne_zero] at hq
    omega
  refine ⟨mul_ne_zero (mul_ne_zero hA hQ.ne_zero) (pow_ne_zero _ hR.ne_zero),
    fun j hn => mul_ne_zero (mul_ne_zero hR.ne_zero hn) (by
      rw [frobIter_eq_pow]; exact pow_ne_zero _ (pow_ne_zero _ hQ.ne_zero)),?_,?_,?_⟩
  · change (A*Q*R^2).natDegree ≤ _
    have h1 := natDegree_mul_le_of_le (p:=A) (q:=Q) ha hq
    have h2 := natDegree_mul_le_of_le (p:=A*Q) (q:=R^2) h1 (natDegree_pow_le_of_le _ hr)
    exact h2.trans (by omega)
  · change (R*b).natDegree ≤ _
    have hGd := degree_linearized_boundary_bound Q A B F₀ c hq ha hb hc hF
    have hbd : b.natDegree ≤ (3+2^(d+2))*h := by
      by_cases hz : b=0
      · simp [hz]
      · change G₀.natDegree ≤ _ at hGd
        rw [hG,natDegree_mul hg.ne_zero hz] at hGd
        omega
    exact (natDegree_mul_le_of_le hr hbd).trans (by rw [add_mul,add_mul]; omega)
  · intro j
    change (R*c j*frobIter (j:ℕ) (Q^2)).natDegree ≤ _
    rw [frobIter_eq_pow]
    have h1 := natDegree_mul_le_of_le (p:=R) (q:=c j) hr (hc j)
    have h2 := natDegree_pow_le_of_le (2^(j:ℕ)) (natDegree_pow_le_of_le (p:=Q) 2 hq)
    have hp : (2:ℕ)^(j:ℕ) ≤ 2^d := Nat.pow_le_pow_right (by decide) (le_of_lt j.isLt)
    exact (natDegree_mul_le_of_le h1 h2).trans (by rw [add_mul,pow_succ]; nlinarith)

/-- Transport an actual height-uniform boundary-free bound to the full
normalized Möbius mean at the exact monic quotient length. -/
theorem boundary_mobius_avg_height_bound {d h n : ℕ} (Q A B : K[X]) (c : Fin d → K[X])
    (hQ : Q.Monic) (hs : Squarefree Q) (hA : A≠0) (hn : 2*Q.natDegree ≤ n)
    (hq : Q.natDegree ≤ h) (ha : A.natDegree ≤ h) (hb : B.natDegree ≤ h)
    (hc : ∀ j, (c j).natDegree ≤ h) (b : ℝ) (hb' : 0 ≤ b)
    (hfree : ∀ (A' B' : K[X]) (c' : Fin d → K[X]), A'≠0 →
      (∀ j, c j≠0 → c' j≠0) →
      A'.natDegree ≤ (4+2^(d+2))*h → B'.natDegree ≤ (4+2^(d+2))*h →
      (∀ j, (c' j).natDegree ≤ (4+2^(d+2))*h) →
      |monicAvg (n-2*Q.natDegree) (fun H => (muK (linearized 1 A' B' c' H):ℝ))| ≤ b) :
    |monicAvg n (fun F => (muK (linearized Q A B c F):ℝ))| ≤ b := by
  classical
  have hn' : (Q^2).natDegree≤n := by rwa [natDegree_pow]
  have hh := mobius_boundary_class_average Q A B c hQ hn' b hb' ?_
  · unfold monicAvg
    rw [abs_div,abs_of_pos (pow_pos qK_cast_pos n)]
    exact (div_le_iff₀ (pow_pos qK_cast_pos n)).mpr (by simpa only [mul_comm] using hh)
  · intro r hr
    have hF : r.val.natDegree≤2*h := by
      by_cases hz : r.val=0
      · simp [hz]
      · have hd := mem_degreeLT.mp r.property
        rw [degree_eq_natDegree hz] at hd
        have hd' : r.val.natDegree<(Q^2).natDegree := by exact_mod_cast hd
        exact hd'.le.trans ((natDegree_pow Q 2).trans_le (Nat.mul_le_mul_left _ hq))
    obtain ⟨hA',hnz,hAL,hBC,hCC⟩ := boundary_witness_height Q A B r.val c hQ hA hq ha hb hc hF
    have hp : (2:ℕ)^(d+1)≤2^(d+2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hp' : 1≤(2:ℕ)^(d+2) := Nat.one_le_pow _ _ (by decide)
    refine ⟨_,_,_,boundary_good_class_explicit Q A B r.val c hQ hs hr,?_⟩
    have hh' := hfree _ _ _ hA' hnz (hAL.trans (Nat.mul_le_mul_right _ (by omega))) hBC
      (fun j => (hCC j).trans (Nat.mul_le_mul_right _ (by omega)))
    rw [← show (Q^2).natDegree=2*Q.natDegree from natDegree_pow Q 2] at hh'
    unfold monicAvg at hh'
    rw [abs_div,abs_of_pos (pow_pos qK_cast_pos _)] at hh'
    exact (by simpa only [mul_comm] using (div_le_iff₀ (pow_pos qK_cast_pos _)).mp hh')

open SuperPolyChar2.Part51Schedule

private theorem targetRate_boundary_compare {n k h D : ℕ} (hn : 2 ≤ n)
    (hk : n≤2*k) (hkn : k≤n) (hD : 1≤D) :
    targetRate (D*h+1) k ≤ 2*(D:ℝ)*targetRate (h+1) n := by
  have hkp : (0:ℝ)<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have hnp : (0:ℝ)<(n:ℝ) := by positivity
  have hlogk : 0≤Real.log (k:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤k))
  have hle : Real.sqrt ((k:ℝ)*Real.log k) ≤ Real.sqrt ((n:ℝ)*Real.log n) :=
    Real.sqrt_le_sqrt (mul_le_mul (by exact_mod_cast hkn)
      (Real.log_le_log hkp (by exact_mod_cast hkn)) hlogk (by positivity))
  have hmul : (n:ℝ)≤2*(k:ℝ) := by exact_mod_cast hk
  have hD' : (1:ℝ)≤D := by exact_mod_cast hD
  let x := Real.sqrt ((n:ℝ)*Real.log n)
  let y := Real.sqrt ((k:ℝ)*Real.log k)
  unfold targetRate
  push_cast
  change ((D:ℝ)*h+1+y)/k ≤ 2*D*((h+1+x)/n)
  have hy : y≤(D:ℝ)*x := by
    have hx : 0≤x := Real.sqrt_nonneg _
    have hh := mul_le_mul_of_nonneg_right hD' hx
    rw [one_mul] at hh
    exact hle.trans hh
  rw [← mul_div_assoc,div_le_div_iff₀ hkp hnp]
  calc
    _ ≤ ((D:ℝ)*(h+1)+(D:ℝ)*x)*n := by
      apply mul_le_mul_of_nonneg_right _ hnp.le
      linarith only [hy,hD']
    _ = ((D:ℝ)*(h+1+x))*n := by ring
    _ ≤ ((D:ℝ)*(h+1+x))*(2*(k:ℝ)) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = _ := by ring

/-- A uniform height-dependent boundary-free estimate yields the same
shape of estimate on all squarefree boundaries. Large height is handled
by the trivial mass bound; small height leaves at least half the degree. -/
theorem boundary_mobius_targetRate_bound {d h n : ℕ} (Q A B : K[X]) (c : Fin d → K[X])
    (hQ : Q.Monic) (hs : Squarefree Q) (hA : A≠0) (hn : 2≤n)
    (hq : Q.natDegree≤h) (ha : A.natDegree≤h) (hb : B.natDegree≤h)
    (hc : ∀ j, (c j).natDegree≤h) (C : ℝ) (hC : 0≤C)
    (hfree : ∀ k : ℕ, n≤2*k → k≤n →
      ∀ (A' B' : K[X]) (c' : Fin d → K[X]), A'≠0 →
      (∀ j, c j≠0 → c' j≠0) →
      A'.natDegree≤(4+2^(d+2))*h → B'.natDegree≤(4+2^(d+2))*h →
      (∀ j, (c' j).natDegree≤(4+2^(d+2))*h) →
      |monicAvg k (fun H => (muK (linearized 1 A' B' c' H):ℝ))| ≤
        C*targetRate ((4+2^(d+2))*h+1) k) :
    |monicAvg n (fun F => (muK (linearized Q A B c F):ℝ))| ≤
       (4+2*C*((4+2^(d+2):ℕ):ℝ))*targetRate (h+1) n := by
  by_cases hh : 4*h≤n
  · let k := n-2*Q.natDegree
    have hnk : n≤2*k := by dsimp [k]; omega
    have hkn : k≤n := Nat.sub_le _ _
    have hbound := boundary_mobius_avg_height_bound Q A B c hQ hs hA (by omega)
      hq ha hb hc (C*targetRate ((4+2^(d+2))*h+1) k)
      (mul_nonneg hC (targetRate_nonneg _ _)) (hfree k hnk hkn)
    exact hbound.trans ((mul_le_mul_of_nonneg_left
      (targetRate_boundary_compare hn hnk hkn ((by decide : 1≤4).trans (Nat.le_add_right _ _))) hC).trans (by
        have hr := targetRate_nonneg (h+1) n
        nlinarith only [hr]))
  · refine (abs_monicAvg_le_one n _ (fun F => by exact_mod_cast abs_muK_le_one _)).trans ?_
    have hhn : (n:ℝ)≤4*(h:ℝ) := by exact_mod_cast (by omega : n≤4*h)
    have hnp : (0:ℝ)<(n:ℝ) := by positivity
    have ht : 1≤4*targetRate (h+1) n := by
      unfold targetRate
      rw [← mul_div_assoc,le_div_iff₀ hnp]
      simp only [one_mul,Nat.cast_add,Nat.cast_one]
      nlinarith only [hhn,Real.sqrt_nonneg ((n:ℝ)*Real.log n)]
    exact ht.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (targetRate_nonneg _ _))

end SuperPolyChar2.Part51BoundaryHeight
