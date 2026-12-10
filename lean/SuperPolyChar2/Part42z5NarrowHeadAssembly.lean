import SuperPolyChar2.Part42r7NarrowNormalization
import SuperPolyChar2.Part42z3HeadRate
import SuperPolyChar2.Part42z4NarrowHeadFibres
import SuperPolyChar2.Part42r7bPairParameters

/-! # Binary Liouville narrow-band transfer through the marked head estimate -/
namespace SuperPolyChar2.Part42z
open Finset Polynomial Filter Char2Chowla.Part27a1 Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open Part32a Part32d Part34 Part37k Part39a Part39j Part40d Part42m Part42n Part42q Part42k Part42r
open scoped Classical Topology
noncomputable local instance (n : ℕ) : Fintype (MonicDegK F n) := fintypeMonicDegK F n
noncomputable local instance (n : ℕ) : Fintype (degreeLT F n) := fintypeDegreeLTK F n

private theorem positive_raw_markers (t : Fin 2→ℕ) (b : Fin 2→F[X]) (h π a : F[X])
    (hy : 0 < rawWeight t π b (fun _ => h) a) :
    ∃ p : Fin 2→F[X], (∀i,p i∈monicIrredFinsetK F (t i)) ∧
      (∀i,p i∣b i*axisD π a+axisD π (b i*h)) := by
  classical
  have hit (i : Fin 2) : ∃ p∈monicIrredFinsetK F (t i), p∣b i*axisD π a+axisD π (b i*h) := by
    by_contra! he
    have h0 : Part42j.primeWitness (t i) π (b i) h (axisD π a)=0 := by
      unfold Part42j.primeWitness
      apply Finset.sum_eq_zero
      intro p _
      simp [he p.1 p.2]
    have hz := Finset.prod_eq_zero (s:=univ) (f:=fun j => Part42j.primeWitness (t j) π (b j) h (axisD π a)) (mem_univ i) h0
    exact hy.ne' hz
  choose p hp hd using hit
  exact ⟨p,hp,hd⟩

/-- Convert the physical, two-mark head inequality to an estimate for the
actual fixed-slope Liouville pair uniformly throughout the narrow band. -/
theorem narrow_lambda_pairs_of_terminal (S : ℕ) (hS : 40000≤S)
    (terminal : ∀ {m r j:ℕ} {π a : F[X]} {Z : RetainedInput F} {p : Fin 2→F[X]},
      AxisCertificate m (4*r) π a Z p → Irreducible π → (∀i, ¬π ∣ Z.core i) →
      0<r → 2*j+r≤4*r → (∀i,2*j<(p i).natDegree) →
      |wAvg (fun x : degreeLT F m => headProduct Z j (a+π*x.1^2))| ≤
      (2*(2:ℝ)^j)^2*(2*Real.exp (-(Real.log 2)*(r:ℝ)/2048))) :
    NarrowPairEstimateFor lambdaK 5324 S := by
  classical
  obtain ⟨u,hu,hrate⟩ := narrow_error_eventually S hS
  let a := 1/(131072*(S:ℝ))
  have ha : 0<a := by dsimp [a];positivity
  refine ⟨min u a,lt_min hu ha,?_⟩
  filter_upwards [hrate,head_and_tail_rate S hS] with n hrate hT A B r d m hB hsum hsum' hshort hlarge hsmall hlin hsplit h h₀ dh hcase b c hne hgb hgc
  let bs : Fin 2 → MonicDegK F B := ![b,c]
  have hkeep (i) : ¬exceptSlope h r (bs i).1 := by fin_cases i <;> simp [bs,hgb,hgc]
  obtain ⟨v⟩ := exists_retained_pair h bs r hkeep
  have hpar : 2*d ≤ A+r ∧ A+r ≤ 2*d+1 := by rcases hcase with ⟨ho,_⟩|⟨heq,_⟩ <;> omega
  let N := narrow_parameters hS hB hsum hsum' hshort hlarge hsmall hlin hpar hsplit
  let j := r/32768
  let η := (2*(2:ℝ)^j)^2*(2*Real.exp (-(Real.log 2)*(r:ℝ)/2048))
  have hbc : bs 0≠bs 1 := hne
  have hGram := narrow_lambda_of_fibres (j:=j) N.budget v h₀ hbc hcase hsplit (by omega) (by omega)
    (by omega) (by omega) N.radius (by omega) dh N.marks N.mark_proj N.axes
    (η:=η) (by dsimp [η];positivity) (by
      intro π hπ F₀ hg hy
      have hh := mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hπ).1
      obtain ⟨P,hP,hits⟩ := positive_raw_markers (markers m) v.Z.b h π F₀.1 hy
      obtain ⟨C⟩ := narrow_certificate N v hh.1 hh.2.2 hsplit hcase F₀ hg P hP
        (fun i => by simpa only [v.h_eq] using hits i)
      have hπs (i : Fin 2) : ¬π∣v.Z.core i := by
        intro dv
        have hbc : v.Z.core i ∣ v.Z.b i :=
          ⟨v.Z.g i*(v.Z.root i)^2,by rw [v.Z.b_eq i];ring⟩
        have hi := dvd_trans dv hbc
        apply (Finset.mem_filter.mp hπ).2
        apply Or.inl
        fin_cases i
        · exact dvd_mul_of_dvd_left hi _
        · exact dvd_mul_of_dvd_right hi _
      exact terminal C hh.2.1 hπs N.radius (by dsimp [j];omega) (fun i => by
        rw [(mem_monicIrredFinsetK_iff.mp (hP i)).2.2]
        have hti := N.mark_large i;dsimp [j];omega))
  let t := markers m 0
  let prob := (((r+3*B+n:ℕ):ℝ)*((2:ℝ)^t)⁻¹+2*(squarefullError F d B r+((2:ℝ)^r)⁻¹))
  have hprob : prob ≤ 2*(squarefullError F d B r+1/(2:ℝ)^r)+((r:ℝ)+3*B+n)/(2:ℝ)^t := by
    dsimp [prob]
    push_cast
    rw [one_div,div_eq_mul_inv,add_comm]
  have hE := hrate A B r t d hsum hsum' hshort (by omega) (by dsimp [t];have := N.mark_large 0;omega)
    (by omega) hpar.2 hlin prob hprob
  have htail := hT A B r hsum hsum' hshort hlin hsmall
  have hboth := combine_pair_error (by omega : 1≤n) hGram htail
    (show 0≤(5122*(2:ℝ)^(-(4:ℝ)*r))^(1/(2048:ℝ)) by positivity)
    (by simpa only [prob,t,one_div] using hE)
  simpa only [Fin.prod_univ_two,bs,Matrix.cons_val_zero,Matrix.cons_val_one] using hboth

end SuperPolyChar2.Part42z
