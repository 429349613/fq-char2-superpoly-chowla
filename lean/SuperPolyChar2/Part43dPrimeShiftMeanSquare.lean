import SuperPolyChar2.Part39nUniformWalshSqrt

/-! # Mean square of a single shifted-prime Möbius average -/
namespace SuperPolyChar2.Part43d

open Filter Finset Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2D
open SuperPolyChar2.Part32d SuperPolyChar2.Part35 SuperPolyChar2.Part39a
open scoped Classical Topology

abbrev F := ZMod 2
abbrev PrimeSet (n : ℕ) := ↥(monicIrredFinsetK F n)

noncomputable local instance (n : ℕ) : Fintype (degreeLT F n) := fintypeDegreeLTK F n
noncomputable local instance (n : ℕ) : Fintype (MonicDegK F n) := fintypeMonicDegK F n

local instance (n : ℕ) : Nonempty (MonicDegK F n) := ⟨monicOfDegLT n 0⟩

private theorem card_primes (n : ℕ) : Fintype.card (PrimeSet n) = Iq F n :=
  Fintype.card_coe _

/-- Normalized signed Möbius average on the degree-`n` monic irreducibles. -/
noncomputable def primeShift (n : ℕ) (h : F[X]) : ℝ :=
  wAvg (fun P : PrimeSet n => (muK (P.1+h) : ℝ))

private theorem avg_le {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {M : ℝ}
    (h : ∀ x, f x ≤ M) : wAvg f ≤ M := by
  have hc : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [wAvg,div_le_iff₀ hc]
  calc _ ≤ ∑ _ : α, M := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

/-- Expanding the mean square with a separate diagonal moment bound. -/
theorem pair_mean_square_of_gram {X S : Type*} [Fintype X] [Fintype S]
    (f : X → S → ℝ) {E D : ℝ} (hE : 0≤E)
    (hf : ∀ p, wAvg (fun x => f x p*f x p) ≤ D)
    (hcorr : ∀ p q, p≠q → wAvg (fun x => f x p*f x q) ≤ E) :
    wAvg (fun x => (wAvg (f x))^2) ≤ D*(Fintype.card S : ℝ)⁻¹ + E := by
  classical
  by_cases hz : Fintype.card S=0
  · simp [wAvg,hz]; exact hE
  have hc : (0:ℝ) < Fintype.card S := by exact_mod_cast Nat.pos_of_ne_zero hz
  have he (p q : S) : wAvg (fun x => f x p*f x q) ≤ (if p=q then D else 0)+E := by
    by_cases hh : p=q
    · subst q; rw [ite_eq_left rfl]
      exact (hf p).trans (le_add_of_nonneg_right hE)
    · rw [ite_eq_right hh,zero_add]; exact hcorr p q hh
  have hex : wAvg (fun x => (wAvg (f x))^2) =
      (∑ p, ∑ q, wAvg (fun x => f x p*f x q))/(Fintype.card S : ℝ)^2 := by
    unfold wAvg
    simp_rw [div_pow,sq (∑ _, _),Finset.sum_mul,Finset.mul_sum]
    rw [← Finset.sum_div,div_div]
    simp_rw [← Finset.sum_div]
    rw [div_div, mul_comm]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [hex]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun p _ =>
    Finset.sum_le_sum (fun q _ => he p q))) (sq_nonneg _)).trans_eq ?_
  simp [Finset.sum_add_distrib,nsmul_eq_mul]
  field_simp

/-- An exact diagonal cost for the mean square of a finite family of bounded
functions. The off-diagonal input is an upper bound on the signed mean. -/
theorem pair_mean_square {X S : Type*} [Fintype X] [Nonempty X] [Fintype S]
    (f : X → S → ℝ) {E : ℝ} (hE : 0≤E) (hf : ∀ x p, |f x p| ≤ 1)
    (hcorr : ∀ p q, p≠q → wAvg (fun x => f x p*f x q) ≤ E) :
    wAvg (fun x => (wAvg (f x))^2) ≤ (Fintype.card S : ℝ)⁻¹ + E := by
  rw [← one_mul ((Fintype.card S:ℝ)⁻¹)]
  apply pair_mean_square_of_gram f hE _ hcorr
  intro p
  apply avg_le
  intro x
  calc _ ≤ |f x p| * |f x p| := by rw [← abs_mul]; exact le_abs_self _
       _ ≤ 1 := by simpa using mul_le_mul (hf x p) (hf x p) (abs_nonneg _) zero_le_one

private def asMonic {n : ℕ} (P : PrimeSet n) : MonicDegK F n :=
  ⟨P.1,(mem_monicIrredFinsetK_iff.mp P.2).1,(mem_monicIrredFinsetK_iff.mp P.2).2.2⟩

private theorem fin2_injective {α : Type*} {a b : α} (h : a≠b) :
    Function.Injective (![a,b] : Fin 2 → α) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- The off-diagonal correlation of two monic prime translates on the exact
degree layer. The operation on shifts is ordinary addition in the binary ring. -/
private theorem gram_monic {m : ℕ} (a b : F[X]) :
    wAvg (fun x : MonicDegK F m => (muK (a+x.1):ℝ)*(muK (b+x.1):ℝ)) =
      fullSpaceCorrK F ![a,b] m := by
  unfold fullSpaceCorrK wAvg
  rw [card_monicDegK,Int.cast_sum,one_div_mul_eq_div,Nat.cast_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Int.cast_mul]
  rw [add_comm a, add_comm b]

private theorem gram_box {n : ℕ} (P Q : PrimeSet n) :
    let u := (monicOfDegLT n).symm (asMonic P)
    let v := (monicOfDegLT n).symm (asMonic Q)
    wAvg (fun x : degreeLT F n => (muK (P.1+x.1):ℝ)*(muK (Q.1+x.1):ℝ)) =
      fullSpaceCorrK F ![u.1,v.1] n := by
  intro u v
  rw [← gram_monic]
  unfold wAvg
  rw [Fintype.card_congr (monicOfDegLT (K:=F) n)]
  congr 1
  apply Fintype.sum_equiv (monicOfDegLT n)
  intro x
  have ha : u.1+(monicOfDegLT n x).1 = P.1 + x.1 := by
    change P.1+X^n+(X^n+x.1) = _
    rw [show P.1+X^n+(X^n+x.1)=P.1+x.1+(X^n+X^n) by ring,add_self_polyK,add_zero]
  have hb : v.1+(monicOfDegLT n x).1 = Q.1 + x.1 := by
    change Q.1+X^n+(X^n+x.1) = _
    rw [show Q.1+X^n+(X^n+x.1)=Q.1+x.1+(X^n+X^n) by ring,add_self_polyK,add_zero]
  rw [ha,hb]

/-- Mean square for shifts of degree strictly less than the prime degree. -/
theorem primeShift_short_box_le {n : ℕ} (hn : 0<n) {E : ℝ} (hE : 0≤E)
    (hc : ∀ h : Fin 2 → F[X], Function.Injective h → (∀ i,(h i).natDegree<n) →
      |fullSpaceCorrK F h n| ≤ E) :
    wAvg (fun x : degreeLT F n => (primeShift n x.1)^2) ≤ (Iq F n:ℝ)⁻¹ + E := by
  rw [← card_primes n]
  apply pair_mean_square (fun (x : degreeLT F n) (P : PrimeSet n) => (muK (P.1+x.1):ℝ)) hE
    (fun x p => by exact_mod_cast abs_muK_le_one (p.1+x.1))
  intro p q hpq
  rw [gram_box]
  let u := (monicOfDegLT n).symm (asMonic p)
  let v := (monicOfDegLT n).symm (asMonic q)
  have huv : u.1≠v.1 := by
    intro eq
    have hh : asMonic p = asMonic q := (monicOfDegLT n).symm.injective (Subtype.ext eq)
    exact hpq (Subtype.ext (congrArg (fun z : MonicDegK F n => z.1) hh))
  have hdeg (w : degreeLT F n) : w.1.natDegree<n := by
    by_cases hw : w.1=0
    · simpa [hw] using hn
    · exact natDegree_lt_of_mem_degreeLTK w.2 hw
  exact (le_abs_self _).trans (hc ![u.1,v.1] (fin2_injective huv)
    (fun i => by fin_cases i <;> apply hdeg))

/-- The monic target one degree above the prime degree has no leading cancellation. -/
theorem primeShift_upper_layer_le {n : ℕ} {E : ℝ} (hE : 0≤E)
    (hc : ∀ h : Fin 2 → F[X], Function.Injective h → (∀ i,(h i).natDegree<n+1) →
      |fullSpaceCorrK F h (n+1)| ≤ E) :
    wAvg (fun x : MonicDegK F (n+1) => (primeShift n x.1)^2) ≤ (Iq F n:ℝ)⁻¹ + E := by
  rw [← card_primes n]
  apply pair_mean_square (fun (x : MonicDegK F (n+1)) (P : PrimeSet n) => (muK (P.1+x.1):ℝ)) hE
    (fun x p => by exact_mod_cast abs_muK_le_one (p.1+x.1))
  intro p q hpq
  rw [gram_monic]
  apply (le_abs_self _).trans (hc _ (fin2_injective (fun eq => hpq (Subtype.ext eq))) ?_)
  intro i
  have hd (u : PrimeSet n) : u.1.natDegree<n+1 :=
    lt_of_eq_of_lt (asMonic u).2.2 (Nat.lt_succ_self n)
  fin_cases i
  · exact hd p
  · exact hd q

/-- Every eventual two-point rate transfers on both natural noncancelling windows. -/
theorem primeShift_two_windows {E : ℕ → ℝ} (hE : ∀ m,0≤E m)
    (H : ∀ᶠ m : ℕ in atTop, ∀ h : Fin 2 → F[X], Function.Injective h →
      (∀ i, (h i).natDegree < m) → |fullSpaceCorrK F h m| ≤ E m) :
    ∀ᶠ n : ℕ in atTop,
      wAvg (fun x : degreeLT F n => (primeShift n x.1)^2) ≤ (Iq F n:ℝ)⁻¹ + E n ∧
      wAvg (fun x : MonicDegK F (n+1) => (primeShift n x.1)^2) ≤ (Iq F n:ℝ)⁻¹ + E (n+1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
  exact ⟨primeShift_short_box_le (by omega) (hE n) (hN n (by omega)),
    primeShift_upper_layer_le (hE (n+1)) (hN (n+1) (by omega))⟩

/-- The unconditional square-root exponential rate follows from the verified Walsh
theorem at the zero character. -/
theorem primeShift_two_windows_sqrt :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop,
      wAvg (fun x : degreeLT F n => (primeShift n x.1)^2) ≤
        (Iq F n:ℝ)⁻¹ + Real.exp (-c*Real.sqrt n) ∧
      wAvg (fun x : MonicDegK F (n+1) => (primeShift n x.1)^2) ≤
        (Iq F n:ℝ)⁻¹ + Real.exp (-c*Real.sqrt (n+1:ℕ)) := by
  obtain ⟨c,hc,hw⟩ := Part39n.moving_walsh_sqrt_F2 (k:=2) (by decide)
  refine ⟨c,hc,primeShift_two_windows (fun _ => (Real.exp_pos _).le) ?_⟩
  filter_upwards [hw] with n hn
  intro h hinj hdeg
  simpa [Char2Chowla.Part30a.fullSpaceWalshCorrK,Char2Chowla.Part30a.fullSpacePhaseCorrK,
    fullSpaceCorrK,Char2Chowla.Part1.signZ2] using hn h hinj hdeg 0

/-- Exact finite Chebyshev inequality for the exceptional fraction, with threshold
on the absolute value of the shift average. -/
theorem exceptional_fraction_le {α : Type*} [Fintype α] (f : α → ℝ) {t M : ℝ}
    (ht : 0<t) (hm : wAvg (fun x => (f x)^2) ≤ M) :
    wAvg (fun x => if t ≤ |f x| then (1:ℝ) else 0) ≤ M/t^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  apply le_trans _ hm
  unfold wAvg
  rw [div_mul_eq_mul_div,Finset.sum_mul]
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => ?_)) (Nat.cast_nonneg _)
  split_ifs with hx
  · simpa using (sq_le_sq' (by linarith [abs_nonneg (f x)]) hx)
  · simp [sq_nonneg]

end SuperPolyChar2.Part43d
