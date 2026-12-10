import SuperPolyChar2.Part43dPrimeShiftMeanSquare

/-! # Same-degree slices of the full binary shift box -/
namespace SuperPolyChar2.Part43d
open Filter Finset Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2D
open SuperPolyChar2.Part32d SuperPolyChar2.Part39a
open scoped Classical Topology

noncomputable local instance (n : ℕ) : Fintype (degreeLT F n) := fintypeDegreeLTK F n
noncomputable local instance (n : ℕ) : Fintype (MonicDegK F n) := fintypeMonicDegK F n

private def shell (j : ℕ) (z : F[X]) : Prop := z.Monic ∧ z.natDegree=j

noncomputable def shellMu (j : ℕ) (z : F[X]) : ℝ :=
  if shell j z then (muK z:ℝ) else 0

private theorem mem_box {j D : ℕ} (hj : j<D) (z : MonicDegK F j) : z.1 ∈ degreeLT F D := by
  rw [mem_degreeLT,degree_eq_natDegree z.2.1.ne_zero,z.2.2]
  exact_mod_cast hj

private noncomputable def shellEquiv {j D : ℕ} (hj : j<D) :
    {x : degreeLT F D // shell j x.1} ≃ MonicDegK F j where
  toFun x := ⟨x.1.1,x.2⟩
  invFun z := ⟨⟨z.1,mem_box hj z⟩,z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem sum_shell {j D : ℕ} (hj : j<D) (g : F[X] → ℝ) :
    (∑ x : degreeLT F D, if shell j x.1 then g x.1 else 0) =
      ∑ z : MonicDegK F j, g z.1 := by
  classical
  rw [← Finset.sum_filter]
  calc _ = ∑ x : {x : degreeLT F D // shell j x.1}, g x.1.1 :=
    Finset.sum_subtype _ (by simp) _
  _ = _ := Fintype.sum_equiv (shellEquiv hj) _ _ (fun _ => rfl)

private theorem zmonic (z : F[X]) (hz : z≠0) : z.Monic := by
  exact (show ∀ u : ZMod 2, u≠0 → u=1 by decide) _ (leadingCoeff_ne_zero.mpr hz)

private theorem shell_sum {D : ℕ} (z : degreeLT F D) :
    (∑ j : Fin D, shellMu j z.1) = (muK z.1 : ℝ) := by
  classical
  by_cases hz : z.1=0
  · simp [hz,shellMu,shell]
  have hd := natDegree_lt_of_mem_degreeLTK z.2 hz
  let j : Fin D := ⟨z.1.natDegree,hd⟩
  rw [Finset.sum_eq_single j]
  · simp [shellMu,shell,zmonic _ hz,j]
  · intro i _ hij
    have he : z.1.natDegree≠i := fun h => hij (Fin.ext h.symm)
    simp [shellMu,shell,he]
  · simp

/-- The binary full-height box splits into its monic layers for every
weighted Möbius sum. The zero input has zero Möbius weight. -/
theorem sum_mu_box_by_degree (D : ℕ) (w : F[X]→ℝ) :
    (∑ x : degreeLT F D,w x.1*(muK x.1:ℝ))=
      ∑ j : Fin D,∑ z : MonicDegK F j,w z.1*(muK z.1:ℝ) := by
  simp_rw [←shell_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [←sum_shell j.isLt (fun x => w x*(muK x:ℝ))]
  apply Finset.sum_congr rfl
  intro x _
  unfold shellMu
  split_ifs <;> simp

private theorem shell_invariant {j : ℕ} (z : MonicDegK F j) (d : F[X]) :
    shell j (z.1+d) ↔ d ∈ degreeLT F j := by
  constructor
  · intro h
    let v : MonicDegK F j := ⟨_,h⟩
    let vz := (monicOfDegLT j).symm z
    let vv := (monicOfDegLT j).symm v
    have hh := (vz+vv).2
    change z.1+X^j+(z.1+d+X^j) ∈ degreeLT F j at hh
    rwa [show z.1+X^j+(z.1+d+X^j)=(z.1+z.1)+(X^j+X^j)+d by ring,
      add_self_polyK,add_self_polyK,zero_add,zero_add] at hh
  · intro hd
    let z' := (monicOfDegLT j).symm z
    let v := monicOfDegLT j (z'+⟨d,hd⟩)
    have hh := v.2
    change shell j (X^j+(z.1+X^j+d)) at hh
    rwa [show X^j+(z.1+X^j+d)=(X^j+X^j)+(z.1+d) by ring,
      add_self_polyK,zero_add] at hh

private theorem shell_gram {j D n : ℕ} (hj : j<D) (hn : n<D) (P Q : PrimeSet n)
    (hpq : P≠Q) {E : ℝ} (hE : 0≤E)
    (hc : ∀ h : Fin 2 → F[X], Function.Injective h → (∀ i, (h i).natDegree < j) →
      |fullSpaceCorrK F h j| ≤ E) :
    wAvg (fun x : degreeLT F D => shellMu j (P.1+x.1)*shellMu j (Q.1+x.1)) ≤
      (2:ℝ)^j/(2:ℝ)^D * E := by
  classical
  let p : degreeLT F D := ⟨P.1,mem_box hn ⟨P.1,(mem_monicIrredFinsetK.mp P.2).1,
    (mem_monicIrredFinsetK.mp P.2).2.1⟩⟩
  let d := P.1+Q.1
  have hd0 : d≠0 := by
    intro he
    apply hpq
    apply Subtype.ext
    calc P.1 = P.1+(Q.1+Q.1) := by rw [add_self_polyK,add_zero]
      _ = Q.1 := by rw [← add_assoc,show P.1+Q.1=0 from he,zero_add]
  have he : (∑ x : degreeLT F D, shellMu j (P.1+x.1)*shellMu j (Q.1+x.1)) =
      ∑ z : MonicDegK F j, (muK z.1:ℝ)*shellMu j (d+z.1) := by
    calc
      _ = ∑ x : degreeLT F D, shellMu j x.1*shellMu j (d+x.1) := by
        apply Fintype.sum_equiv (Equiv.addLeft p)
        intro x
        change _ = shellMu j (P.1+x.1) * shellMu j (P.1+Q.1+(P.1+x.1))
        rw [show P.1+Q.1+(P.1+x.1)=(P.1+P.1)+(Q.1+x.1) by ring,add_self_polyK,zero_add]
      _ = _ := by
        simpa only [shellMu,ite_mul,zero_mul] using
          sum_shell hj (fun y => (muK y:ℝ)*shellMu j (d+y))
  rw [wAvg,he,card_degreeLTK,show qK F=2 by decide,Nat.cast_pow,Nat.cast_ofNat]
  by_cases hd : d ∈ degreeLT F j
  · have hpos : 0 < j := Nat.zero_lt_of_lt (natDegree_lt_of_mem_degreeLTK hd hd0)
    have hinj : Function.Injective (![0,d] : Fin 2 → F[X]) := by
      intro i k hik
      fin_cases i <;> fin_cases k <;> simp_all
    have hc' := (le_abs_self _).trans (hc ![0,d] hinj (by
      intro i; fin_cases i
      · simpa using hpos
      · exact natDegree_lt_of_mem_degreeLTK hd hd0))
    have hsum : (∑ z : MonicDegK F j, (muK z.1:ℝ)*shellMu j (d+z.1)) =
        fullSpaceCorrK F ![0,d] j * (2:ℝ)^j := by
      unfold fullSpaceCorrK
      rw [Int.cast_sum,show qK F=2 by decide,Nat.cast_ofNat]
      field_simp
      apply Finset.sum_congr rfl
      intro z _
      have hm : shell j (z.1+d) := (shell_invariant z d).2 hd
      simp [shellMu,add_comm d z.1,hm,Fin.prod_univ_two]
    rw [hsum]
    calc _ = (2:ℝ)^j/(2:ℝ)^D * fullSpaceCorrK F ![0,d] j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc' (by positivity)
  · have hh (z : MonicDegK F j) : shellMu j (d+z.1)=0 := by
      simp [shellMu,add_comm d z.1, (shell_invariant z d).not.mpr hd]
    simp only [hh,mul_zero,Finset.sum_const_zero,zero_div]
    positivity

private theorem shell_diag {j D n : ℕ} (hj : j<D) (hn : n<D) (P : PrimeSet n) :
    wAvg (fun x : degreeLT F D => shellMu j (P.1+x.1) * shellMu j (P.1+x.1)) ≤
      (2:ℝ)^j/2^D := by
  let p : degreeLT F D := ⟨P.1,mem_box hn ⟨P.1,(mem_monicIrredFinsetK.mp P.2).1,
    (mem_monicIrredFinsetK.mp P.2).2.1⟩⟩
  rw [wAvg,card_degreeLTK,show qK F=2 by decide,Nat.cast_pow,Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = ∑ x : degreeLT F D, shellMu j x.1 * shellMu j x.1 :=
      Fintype.sum_equiv (Equiv.addLeft p) _ _ (fun _ => rfl)
    _ ≤ ∑ x : degreeLT F D, if shell j x.1 then (1:ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro x _
      unfold shellMu
      split_ifs
      · have h : |(muK x.1:ℝ)|≤1 := by exact_mod_cast abs_muK_le_one x.1
        simpa [← sq,← sq_abs] using mul_le_mul h h (abs_nonneg _) zero_le_one
      · simp
    _ = _ := by
      rw [sum_shell hj (fun _ => 1)]
      simp [card_monicDegK,show qK F=2 by decide]

private theorem reassemble {D : ℕ} {G : Type*} [Fintype G]
    (S : Fin D → G → ℝ) (a : Fin D → ℝ) (ha : ∀ j, a j ≠ 0)
    (M : Fin D → ℝ) (hm : ∀ j, wAvg (fun x => (S j x)^2) ≤ M j) :
    wAvg (fun x => (∑ j, S j x)^2) ≤
      (∑ j, (a j)^2) * (∑ j, M j/(a j)^2) := by
  classical
  have hp (x : G) : (∑ j, S j x)^2 ≤
      (∑ j,(a j)^2) * (∑ j,(S j x)^2/(a j)^2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun j => S j x/a j)
    simpa [mul_div_cancel₀ _ (ha _),mul_div_cancel_left₀,div_pow,ha] using h
  calc
    _ ≤ wAvg (fun x => (∑ j,(a j)^2) * (∑ j,(S j x)^2/(a j)^2)) := by
      unfold wAvg
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => hp x)) (by positivity)
    _ = (∑ j,(a j)^2) * ∑ j, wAvg (fun x => (S j x)^2)/(a j)^2 := by
      unfold wAvg
      rw [← Finset.mul_sum,mul_div_assoc,Finset.sum_comm]
      congr 1
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_div,div_right_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ =>
      div_le_div_of_nonneg_right (hm j) (sq_nonneg _))) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- The complete height box, including targets whose leading coefficients cancel
against a degree-`n` prime. The supplied two-point rate concerns ordinary monic
layers only. The positive weights can be chosen geometrically. -/
theorem primeShift_full_box_weighted {n D : ℕ} (hn : n<D)
    (a : Fin D → ℝ) (ha : ∀ j, a j ≠ 0) (E : ℕ → ℝ) (hE : ∀ j, 0≤E j)
    (hc : ∀ j : Fin D, ∀ h : Fin 2 → F[X], Function.Injective h →
      (∀ i, (h i).natDegree < j) → |fullSpaceCorrK F h j| ≤ E j) :
    wAvg (fun x : degreeLT F D => (primeShift n x.1)^2) ≤
      (∑ j, (a j)^2) * (∑ j : Fin D, ((2:ℝ)^(j:ℕ)/2^D*((Iq F n:ℝ)⁻¹+E j))/(a j)^2) := by
  classical
  let S (j : Fin D) (x : degreeLT F D) := wAvg (fun P : PrimeSet n => shellMu j (P.1+x.1))
  have he (x : degreeLT F D) : primeShift n x.1 = ∑ j, S j x := by
    unfold primeShift S wAvg
    rw [← Finset.sum_div,Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro P _
    let p : degreeLT F D := ⟨P.1,mem_box hn ⟨P.1,(mem_monicIrredFinsetK.mp P.2).1,
      (mem_monicIrredFinsetK.mp P.2).2.1⟩⟩
    exact (shell_sum (p+x)).symm
  simp_rw [he]
  apply reassemble S a ha
  intro j
  have hcard : Fintype.card (PrimeSet n) = Iq F n := Fintype.card_coe _
  rw [← hcard]
  rw [mul_add]
  apply pair_mean_square_of_gram (fun (x : degreeLT F D) (P : PrimeSet n) => shellMu j (P.1+x.1))
    (mul_nonneg (by positivity) (hE j))
  · exact shell_diag j.2 hn
  · intro P Q h
    exact shell_gram j.2 hn P Q h (hE j) (hc j)

end SuperPolyChar2.Part43d
