import SuperPolyChar2.Part42nNarrowPairMoments
import SuperPolyChar2.Part42jPrimeWitnessMoments

/-! # Removing the fixed-slope prime-marker weights on the original monic space -/
namespace SuperPolyChar2.Part42r
open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part32d SuperPolyChar2.Part34
open SuperPolyChar2.Part39a SuperPolyChar2.Part39f SuperPolyChar2.Part39j
open SuperPolyChar2.Part42j SuperPolyChar2.Part42n
open scoped Classical

abbrev F := ZMod 2
noncomputable local instance (n : ℕ) : Fintype (degreeLT F n) := fintypeDegreeLTK F n
noncomputable local instance (n : ℕ) : Fintype (MonicDegK F n) := fintypeMonicDegK F n

noncomputable def rawWeight (t : Fin 2 → ℕ) (π : F[X]) (b h : Fin 2 → F[X]) (G : F[X]) : ℝ :=
  ∏ i, primeWitness (t i) π (b i) (h i) (axisD π G)

theorem rawWeight_eq (t : Fin 2 → ℕ) (π : F[X]) (b h : Fin 2 → F[X]) (G : F[X]) :
    rawWeight t π b h G = conductorWeight t (rows π b (fun i => b i*h i) G) := by
  classical
  rw [conductorWeight_eq_card,Fintype.card_piFinset,Nat.cast_prod]
  unfold rawWeight
  apply Finset.prod_congr rfl
  intro i _
  rw [primeWitness,Finset.sum_coe_sort _ (fun P => if P ∣ b i*axisD π G+axisD π (b i*h i) then (1:ℝ) else 0),
    ← Finset.sum_filter]
  simp [rows,axisD_dil]

private theorem monic_box (A : ℕ) (f : MonicDegK F A → ℝ) :
    wAvg f=wAvg (fun x : degreeLT F A => f (monicOfDegLT A x)) := by
  unfold wAvg
  rw [Fintype.card_congr (monicOfDegLT (K:=F) A),(monicOfDegLT A).sum_comp]

/-- The actual raw witness has the transverse moment identities on the
original monic space, for arbitrary offsets and either parity. -/
theorem raw_moments {A B r d m R : ℕ} (H : Budget A B r d m R)
    {π τ : F[X]} (hp : π ∈ monicIrredFinsetK F r) (ht : τ ∈ monicIrredFinsetK F r)
    (hne : π ≠ τ) (b h : Fin 2 → F[X]) (hn : ∀ i,b i≠0) (hd : ∀ i,(b i).natDegree≤B) :
    let t := markers m
    let u := ((primeTuples F t).card:ℝ)/(qK F:ℝ)^(∑ i,t i)
    let Y (ρ : F[X]) (x : MonicDegK F A) := rawWeight t ρ b h x.1
    wAvg (Y π)=u ∧ wAvg (fun x => Y π x*Y τ x)=u^2 := by
  intro t u Y
  obtain ⟨h₁,h₂⟩ := pair_moments H hp ht hne b (fun i => b i*h i) hn hd
  constructor
  · rw [monic_box]
    simpa only [Y,rawWeight_eq] using h₁
  · rw [monic_box]
    simpa only [Y,rawWeight_eq] using h₂

/-- The normalized signed pair estimate retains the local error at coefficient
one. The exceptional mass and diagonal variance pay only explicit polynomials. -/
theorem narrow_variance {A B r d m R : ℕ} (H : Budget A B r d m R)
    (b h : Fin 2 → F[X]) (hn : ∀ i,b i≠0) (hd : ∀ i,(b i).natDegree≤B)
    (I : Finset F[X]) (hI : I ⊆ monicIrredFinsetK F r) (hI₂ : 1<I.card)
    (ht : ∀ i, 1 ≤ markers m i ∧ markers m i ≤ A)
    (hrow : ∀ π ∈ I, ∀ G : MonicDegK F A, ∀ i, (rows π b (fun j => b j*h j) G.1 i).Monic ∧
      (rows π b (fun j => b j*h j) G.1 i).natDegree ≤ d+B)
    (f : MonicDegK F A → ℝ) (hf : ∀ x, |f x|≤1) {ε P : ℝ} (hP : 0≤P)
    (hs : ∀ π ∈ I, |wAvg (fun x : MonicDegK F A => rawWeight (markers m) π b h x.1*f x)| ≤
      ε*(((primeTuples F (markers m)).card:ℝ)/(qK F:ℝ)^(∑ i,markers m i))+
        ((d+B:ℕ):ℝ)^2*P) :
    |wAvg f| ≤ ε+(2*(A:ℝ))^2*((d+B:ℕ):ℝ)^2*(P+1/Real.sqrt (I.card:ℝ)) := by
  classical
  let Ax := ↥I
  have hcard : Fintype.card Ax=I.card := Fintype.card_coe _
  let _ : Nontrivial Ax := Fintype.one_lt_card_iff_nontrivial.mp (hcard ▸ hI₂)
  let _ : Nonempty (MonicDegK F A) := ⟨monicOfDegLT A 0⟩
  let t := markers m
  let u := ((primeTuples F t).card:ℝ)/(qK F:ℝ)^(∑ i,t i)
  let M : ℝ := ((d+B:ℕ):ℝ)^2
  let Y (j : Ax) (x : MonicDegK F A) := rawWeight t j.1 b h x.1
  have hm (j : Ax) : wAvg (Y j)=u := by
    obtain ⟨l,hl⟩ := exists_ne j
    exact (raw_moments H (hI j.2) (hI l.2) (fun e => hl (Subtype.ext e.symm)) b h hn hd).1
  have hmix (j l : Ax) (hne : j≠l) : wAvg (fun x => Y j x*Y l x)=u^2 :=
    (raw_moments H (hI j.2) (hI l.2) (fun e => hne (Subtype.ext e)) b h hn hd).2
  have hM : 0≤M := sq_nonneg _
  have hdiag (j : Ax) : wAvg (fun x => (Y j x)^2) ≤ M^2 := by
    have hb (x : MonicDegK F A) : |Y j x| ≤ M := by
      dsimp only [Y]
      rw [rawWeight_eq]
      exact abs_conductorWeight_le (d:=d+B) (fun i => (hrow _ j.2 x i).1)
        (fun i => (hrow _ j.2 x i).2)
    rw [wAvg,div_le_iff₀ (show 0<(Fintype.card (MonicDegK F A):ℝ) by exact_mod_cast Fintype.card_pos)]
    calc _ ≤ ∑ _x : MonicDegK F A, M^2 := Finset.sum_le_sum (fun x _ => by
           simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)
         _ = _ := by simp [nsmul_eq_mul,mul_comm]
  have hdens := primeTuple_density_lb (K:=F) (n:=A) (t:=t) (fun i => (ht i).1) (fun i => (ht i).2)
  have hpc : 0<(primeTuples F t).card := by
    by_contra! hz
    rw [Nat.le_zero.mp hz,Nat.mul_zero] at hdens
    exact (not_le_of_gt (Nat.pow_pos qK_pos)) hdens
  have hpr : 0<((primeTuples F t).card:ℝ) := by exact_mod_cast hpc
  have hu : 0<u := div_pos hpr (pow_pos (qK_cast_pos (K:=F)) _)
  have hmul : M/u ≤ (2*(A:ℝ))^2*M := by
    dsimp only [u]
    rw [div_div_eq_mul_div,div_le_iff₀ hpr,mul_comm ((2*(A:ℝ))^2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdens) hM
  have bound := abs_mean_le_of_witness_moments Y f hu hm hmix hdiag hf
    (B:=ε*u+M*P) (fun j => hs _ j.2)
  rw [hcard,Real.sqrt_div (sq_nonneg M),Real.sqrt_sq hM,Real.sqrt_mul (by positivity),Real.sqrt_sq hu.le] at bound
  have hc : 0<(I.card:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hI₂)
  apply bound.trans
  calc _ = ε+(M/u)*(P+1/Real.sqrt (I.card:ℝ)) := by field_simp;ring
       _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hmul (by positivity)) _

end SuperPolyChar2.Part42r
