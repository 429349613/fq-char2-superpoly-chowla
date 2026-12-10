import SuperPolyChar2.Part44iCenteredWitnesses
import SuperPolyChar2.Part44lTraceSingleAxisEnergy

/-! # The one-axis contribution of the centered congruence witnesses -/
namespace SuperPolyChar2.Part44j
open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part39a Part32a Part42a Part44b Part42g Part44i Part44l
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] [CharP F 2]
noncomputable local instance singleBoxFintype (t : ℕ) : Fintype (V F t) := fintypeDegreeLTK F t
noncomputable local instance singleMonicFintype (A : ℕ) : Fintype (MonicDegK F A) := fintypeMonicDegK F A

private theorem single_sieve {A d t : ℕ} (hd : 0<d) {π τ : F[X]}
    (hπ : π.Monic) (hτ : τ.Monic) (iπ : Irreducible π) (iτ : Irreducible τ) (hne : π≠τ)
    (v w : F[X]) (h₁ : ∀ x : MonicDegK F A, (axisD π x.1-v).degree < (↑d:WithBot ℕ))
    (h₂ : ∀ x : MonicDegK F A, (axisD τ x.1-w).degree < (↑d:WithBot ℕ))
    (c : ↥(fractions (F:=F) t)→ℝ) :
    wAvg (fun x : MonicDegK F A =>
      (∑ z : ↥(fractions (F:=F) t), c z*primeSign z.1.1 z.1.2 (axisD π x.1-v))^2) ≤
      ((qK F:ℝ)^(2*d)/(qK F:ℝ)^A)*(qK F:ℝ)^(2*t-d)*∑ z,(c z)^2 := by
  let f (x : MonicDegK F A) : V F d × V F d :=
    (⟨axisD π x.1-v,mem_degreeLT.mpr (h₁ x)⟩,⟨axisD τ x.1-w,mem_degreeLT.mpr (h₂ x)⟩)
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    apply axis_pair_injective hπ hτ iπ iτ hne
    exact Prod.ext (sub_left_inj.mp (congrArg (fun z : V F d × V F d => z.1.1) e))
      (sub_left_inj.mp (congrArg (fun z : V F d × V F d => z.2.1) e))
  let W (x : V F d) := ∑ z : ↥(fractions (F:=F) t), c z*primeSign z.1.1 z.1.2 x.1
  have hs := restrict_second_moment f inj (fun z => W z.1)
  simp only [Fintype.card_prod,card_degreeLTK,card_monicDegK,Nat.cast_mul,Nat.cast_pow] at hs
  rw [←pow_add,←two_mul] at hs
  have hp : wAvg (fun z : V F d × V F d => (W z.1)^2) = wAvg (fun x => (W x)^2) := by
    rw [wAvg,wAvg,Fintype.sum_prod_type,Fintype.card_prod]
    simp only [sum_const,card_univ,nsmul_eq_mul,←Finset.mul_sum,Nat.cast_mul]
    field_simp
  rw [hp] at hs
  refine hs.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (prime_large_sieve (fractions (F:=F) t) hd
    (fun _ h => (mem_fractions h).1) (fun _ h => (mem_fractions h).2.1)
    (fun _ h => (mem_fractions h).2.2.1) (fun _ h => (mem_fractions h).2.2.2.1)
    (fun _ h => (mem_fractions h).2.2.2.2) c) (by positivity)

/-- The normalization is by the full slope count. An arbitrary retained
subset is included by choosing zero weights on its complement. -/
noncomputable def singleError {B : ℕ} (t : ℕ) (c : MonicDegK F B→ℝ) (π h a : F[X]) : ℝ :=
  (∑ i, c i*centered t π i.1 h (axisD π a))/(qK F:ℝ)^B

theorem singleError_second_moment {ε : ℝ} (hε : 0<ε) :
    ∃ C:ℝ, 0<C ∧ ∀ {A d t B r n : ℕ}, 0<d → 1≤B → B<t → ∀ {π τ h : F[X]},
    π.Monic → τ.Monic → Irreducible π → Irreducible τ → π≠τ → π.natDegree≤r → h≠0 → h.natDegree≤n →
    ∀ v w : F[X], (∀ x : MonicDegK F A,(axisD π x.1-v).degree < (↑d:WithBot ℕ)) →
    (∀ x : MonicDegK F A,(axisD τ x.1-w).degree < (↑d:WithBot ℕ)) →
    ∀ c : MonicDegK F B→ℝ, (∀ i,|c i|≤1) →
    let M := ((qK F:ℝ)^(2*d)/(qK F:ℝ)^A)*(qK F:ℝ)^(2*t-d)
    let P := (Iq F t:ℝ)
    let D := (((r+3*B+n)/2/t:ℕ):ℝ)
    wAvg (fun a : MonicDegK F A => (singleError t c π h a.1)^2) ≤
      M/(qK F:ℝ)^t * (P/(qK F:ℝ)^B+C*(qK F:ℝ)^(-(1-ε)*(B:ℝ))*P+D) := by
  classical
  obtain ⟨C,hC,henergy⟩ := single_energy_uniform (F:=F) hε
  refine ⟨C,hC,?_⟩
  intro A d t B r n hd hB hBt π τ h hπ hτ iπ iτ hne dπ hh dh v w h₁ h₂ c hc M P D
  have ht : 0<t := by omega
  let L := (qK F:ℝ)^B
  let Q := (qK F:ℝ)^t
  let f (p u : F[X]) := ∑ i : MonicDegK F B, c i*phase π i.1 h (p,u)
  let g (z : ↥(fractions (F:=F) t)) := f z.1.1 z.1.2*primeSign z.1.1 z.1.2 v
  have hqpos := qK_cast_pos (K:=F)
  have hL : 0<L := by dsimp [L];positivity
  have hQ : 0<Q := by dsimp [Q];positivity
  have hM : 0≤M := by dsimp [M];positivity
  have hpt (a : MonicDegK F A) : (∑ z : ↥(fractions (F:=F) t),g z*primeSign z.1.1 z.1.2 (axisD π a.1-v)) =
      (L*Q)*singleError t c π h a.1 := by
    have hnorm (u:ℝ) : L*Q*(u/L)=Q*u := by field_simp
    rw [singleError,show (qK F:ℝ)^B=L by rfl,hnorm]
    rw [Finset.mul_sum]
    have hi (i : MonicDegK F B) : Q*(c i*centered t π i.1 h (axisD π a.1)) =
        ∑ z : ↥(fractions (F:=F) t), (c i*phase π i.1 h z.1)*primeSign z.1.1 z.1.2 (axisD π a.1) := by
      rw [mul_left_comm,centered_fourier ht _ _ _ _ i.2.1.ne_zero (i.2.2.trans_lt hBt),Finset.mul_sum]
      exact sum_congr rfl fun z _ => by ring
    simp_rw [hi]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro z _
    rw [←Finset.sum_mul]
    dsimp [g,f]
    rw [mul_assoc,←primeSign_add,add_sub_cancel]
  have hs := single_sieve hd hπ hτ iπ iτ hne v w h₁ h₂ g
  change _ ≤ M*∑ z,(g z)^2 at hs
  simp_rw [hpt,mul_pow] at hs
  have scale (k:ℝ) (g' : MonicDegK F A→ℝ) : wAvg (fun x => k*g' x)=k*wAvg g' := by
    simp only [wAvg,←Finset.mul_sum,mul_div_assoc]
  rw [scale] at hs
  have hg (z : ↥(fractions (F:=F) t)) : (g z)^2=(f z.1.1 z.1.2)^2 := by simp [g,mul_pow,primeSign_sq]
  simp_rw [hg] at hs
  rw [sum_fractions (F:=F) t (fun p u => (f p u)^2)] at hs
  have hcq : (Fintype.card (V F t):ℝ)=Q := by
    rw [card_degreeLTK,Nat.cast_pow]
  have hp (p : F[X]) : (∑ u ∈ (univ : Finset (V F t)).erase 0,(f p u.1)^2) ≤
      Q*wAvg (fun u:V F t => (f p u.1)^2) := by
    rw [wAvg,hcq,mul_div_cancel₀ _ hQ.ne']
    exact sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun _ _ _ => sq_nonneg _)
  have he := henergy hB hBt hπ.ne_zero hh dπ dh c hc
  change (∑ p : ↥(monicIrredFinsetK F t), wAvg (fun u : V F t => (f p.1 u.1)^2)) ≤ _ at he
  rw [show (qK F:ℝ)^(2*B)=L^2 by dsimp [L];rw [Nat.mul_comm,pow_mul]] at he
  have hsum := sum_le_sum (s := (univ : Finset ↥(monicIrredFinsetK F t))) (fun p _ => hp p.1)
  rw [←Finset.mul_sum] at hsum
  have H := hs.trans (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left he hQ.le)) hM)
  change L^2*Q^2*_ ≤ M*(Q*(L*P+L^2*(C*(qK F:ℝ)^(-(1-ε)*(B:ℝ)))*P+L^2*D)) at H
  rw [←le_div_iff₀' (show 0<L^2*Q^2 by positivity)] at H
  refine H.trans_eq ?_
  change _ = M/Q*(P/L+C*(qK F:ℝ)^(-(1-ε)*(B:ℝ))*P+D)
  field_simp

end SuperPolyChar2.Part44j
