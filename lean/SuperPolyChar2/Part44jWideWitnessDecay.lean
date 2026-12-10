import SuperPolyChar2.Part44jPrimeWitnessMoments
import SuperPolyChar2.Part44mFieldBandwidth
import SuperPolyChar2.Part44iWitnessGeometry
import SuperPolyChar2.Part42jPrimeWitnessMoments

/-! # Exponential decay of the genuine two-axis prime witness error -/
namespace SuperPolyChar2.Part44j
open Finset Polynomial Char2Chowla.Part27a1
open Part39a Part32a Part42g Part44i Part44v
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] [CharP F 2]
noncomputable local instance wideMonicFintype (n : ℕ) : Fintype (MonicDegK F n) := fintypeMonicDegK F n

/-- The wide-band two-axis witness has exponentially small averaged
error, for both input parities, all shifts up to the stated height, and
every set of retained slopes represented by zero weights. -/
theorem wide_prime_witness_decay :
    ∃ C : ℝ, 0<C ∧ ∀ {S n A B : ℕ} (p : ℕ), 40000≤S → 2*S≤n →
    2000*n≤S*(n-4*B) → n≤A+B+1 → A+B≤n → n≤20*B →
    let r := Part42f.parityRadius S n p
    let t := max ((A+3)/4) (B+160*r)
    let E := C*(qK F:ℝ)^(-(24/(S:ℝ))*(n:ℝ))
    ∀ {π τ h : F[X]}, π.Monic → τ.Monic → Irreducible π → Irreducible τ → π≠τ →
    π.natDegree=r → τ.natDegree=r → h≠0 → h.natDegree≤n →
    ∀ c : MonicDegK F B→ℝ, (∀ i,|c i|≤1) →
    wAvg (fun a : MonicDegK F A => (singleError t c π h a.1)^2) ≤ E ∧
    wAvg (fun a : MonicDegK F A => (mixedError t Subtype.val c π τ h a.1)^2) ≤ E ∧
    wAvg (fun a : MonicDegK F A => (primePairError t c π τ h a.1)^2) ≤ 9*E ∧
    wAvg (fun a : MonicDegK F A => |primePairError t c π τ h a.1|) ≤ Real.sqrt (9*E) := by
  classical
  have hqpos : 0<(qK F:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=F))
  obtain ⟨C,hC,hraw⟩ := singleError_second_moment (F:=F) (by norm_num : 0<(1/8:ℝ))
  refine ⟨51+C,by linarith,?_⟩
  intro S n A B p hS hn hfrac hlo hhi hw r t E π τ h hπ hτ iπ iτ hne dπ dτ hh dh c hc
  let _ : Nonempty (MonicDegK F A) := ⟨⟨X^A,monic_X_pow _,natDegree_X_pow _⟩⟩
  let _ : Nonempty (MonicDegK F B) := ⟨⟨X^B,monic_X_pow _,natDegree_X_pow _⟩⟩
  let d := (A+r)/2
  let Q := (qK F:ℝ)^t
  let D := (r+3*B+n)/2/t
  let P := (Iq F t:ℝ)
  have hr : 1≤r := (Part42f.radius_spec p hS hn hfrac).1
  have hbudget := (Part42f.radius_spec p hS hn hfrac).2.2.2.2
  change 4*B+1000*r ≤ n at hbudget
  have hB : 1≤B := by omega
  have hd : 0<d := by dsimp [d];omega
  have htB : B<t := by dsimp [t];omega
  have ht : 0<t := by omega
  have hbox {ρ : F[X]} (hm : ρ.Monic) (hdeg : ρ.natDegree=r) :=
    axis_box_offset (A:=A) (d:=d) hm (by rw [hdeg];dsimp [d];omega)
  let v := axisD π (X^A)
  let w := axisD τ (X^A)
  have hP : P≤Q := by
    have hq := primeDensity_le_one F ht
    exact (div_le_one (by dsimp [Q];positivity)).mp hq
  have hD (i j : MonicDegK F B) (_ : i≠j) :
      let U := i.1*j.1*(i.1+j.1)*h
      max (axisD π U).natDegree (axisD τ U).natDegree / t ≤ D := by
    intro U
    rcases le_total (axisD π U).natDegree (axisD τ U).natDegree with hle|hle
    · rw [max_eq_right hle]
      exact collision_degree_le dτ.le i.2.2.le j.2.2.le dh
    · rw [max_eq_left hle]
      exact collision_degree_le dπ.le i.2.2.le j.2.2.le dh
  have hcard : (Fintype.card (MonicDegK F B):ℝ)=(qK F:ℝ)^B := by
    rw [card_monicDegK,Nat.cast_pow]
  have hb := Part44m.wide_degree_decay (q:=((qK F):ℝ)) (by exact_mod_cast (Fintype.card_pos (α:=F))) p hS hn hfrac hlo hhi hw
    (by dsimp [P];positivity : 0≤P) hP hC.le
  have h₁ := (hraw hd hB htB hπ hτ iπ iτ hne dπ.le hh dh v w (hbox hπ dπ) (hbox hτ dτ) c hc).trans hb.2
  have h₂ := (hraw hd hB htB hτ hπ iτ iπ hne.symm dτ.le hh dh w v (hbox hτ dτ) (hbox hπ dπ) c hc).trans hb.2
  have h₁₂ := mixedError_second_moment hd ht hπ hτ iπ iτ hne v w (hbox hπ dπ) (hbox hτ dτ) hh
    (fun i : MonicDegK F B => i.1) Subtype.val_injective (fun i => i.2.1.ne_zero)
    (fun i => i.2.2.trans_lt htB) c hc D hD
  dsimp only at h₁₂
  rw [hcard] at h₁₂
  have hsc := h₁₂.trans hb.1
  have hm : wAvg (fun a : MonicDegK F A => (mixedError t Subtype.val c π τ h a.1)^2) ≤ E :=
    hsc.trans (mul_le_mul_of_nonneg_right (by linarith : (51:ℝ)≤51+C) (by positivity))
  have hp := primePairError_second_moment_of_bounds ht c π τ h h₁ h₂ hm
  exact ⟨h₁,hm,hp,Part42j.avg_abs_le_of_second_moment _ hp⟩

/-- The single input required by the complex Gram estimate, expressed with
the original uncentered prime witness and the full monic slope denominator. -/
theorem wide_raw_pair_variance :
    ∃ C : ℝ, 0<C ∧ ∀ {S n A B : ℕ} (p : ℕ), 40000≤S → 2*S≤n →
    2000*n≤S*(n-4*B) → n≤A+B+1 → A+B≤n → n≤20*B →
    let r := Part42f.parityRadius S n p
    let t := max ((A+3)/4) (B+160*r)
    ∀ {π τ h : F[X]}, π.Monic → τ.Monic → Irreducible π → Irreducible τ → π≠τ →
    π.natDegree=r → τ.natDegree=r → h≠0 → h.natDegree≤n →
    ∀ c : MonicDegK F B→ℝ, (∀ i, |c i|≤1) →
    wAvg (fun a : MonicDegK F A => (primePairError t c π τ h a.1)^2) ≤
      9*(C*(qK F:ℝ)^(-(24/(S:ℝ))*(n:ℝ))) := by
  obtain ⟨C,hC,H⟩ := wide_prime_witness_decay (F:=F)
  refine ⟨C,hC,?_⟩
  intro S n A B p hS hn hf hlo hhi hb r t π τ h hp ht ip it hne dp dt hh dh c hc
  exact (H p hS hn hf hlo hhi hb hp ht ip it hne dp dt hh dh c hc).2.2.1

end SuperPolyChar2.Part44j
