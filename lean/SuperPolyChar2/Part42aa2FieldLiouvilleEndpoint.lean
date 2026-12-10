import SuperPolyChar2.Part42aaFieldLiouville
import SuperPolyChar2.Part42u2cFieldNormalization
import SuperPolyChar2.Part42u2bFieldParameters
import SuperPolyChar2.Part42u0FieldError
import SuperPolyChar2.Part42z3HeadRate
import SuperPolyChar2.Part42s4MarkedLambdaFibre

/-! # Uniform narrow-band Liouville Type II over characteristic-two fields -/
namespace SuperPolyChar2.Part42aa
open Finset Polynomial Filter Char2Chowla.Part27a1 Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A
open Part32a Part37k Part39a Part40d Part42k Part42m Part42n Part42q Part42u Part42y Part42z
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n
noncomputable local instance (n : ℕ) : Fintype (degreeLT K n) := fintypeDegreeLTK K n

theorem narrow_liouville_pairs (S : ℕ) (hS : 40000≤S) :
    Part42u.NarrowPairEstimateFor (lambdaK (K:=K)) 5324 S := by
  classical
  obtain ⟨u,hu,hrate⟩ := field_error_eventually (K:=K) S hS
  have hq : 1≤(qK K:ℝ) := by exact_mod_cast (show 1≤Fintype.card K from Fintype.card_pos)
  let a := 1/(131072*(S:ℝ))
  have ha : 0<a := by dsimp [a];positivity
  refine ⟨min u a,lt_min hu ha,?_⟩
  filter_upwards [hrate,head_and_tail_rate_base (qK K:ℝ) hq S hS] with n hrate hT A B r d m hB hsum hsum' hshort hlarge hsmall hlin hsplit h h₀ dh hcase b c hne hgb hgc
  let bs : Fin 2 → MonicDegK K B := ![b,c]
  have hkeep (i) : ¬exceptSlope h r (bs i).1 := by fin_cases i <;> simp [bs,hgb,hgc]
  obtain ⟨v⟩ := exists_retained_pair h bs r hkeep
  have hpar : 2*d ≤ A+r ∧ A+r ≤ 2*d+1 := by rcases hcase with ⟨ho,_⟩|⟨heq,_⟩ <;> omega
  let N := field_parameters (K:=K) hS hB hsum hsum' hshort hlarge hsmall hlin hpar hsplit
  let j := r/32768
  let η := (2*(qK K:ℝ)^j)^2*(2*Real.exp (-(Real.log (qK K:ℝ))*(r:ℝ)/2048))
  have hbc : bs 0≠bs 1 := hne
  have hGram := narrow_lambda_of_fibres (j:=j) N.budget v h₀ hbc hcase hsplit (by omega) (by omega)
    (by omega) (by omega) N.radius (by omega) dh N.marks N.mark_proj N.axes
    (η:=η) (by dsimp [η];positivity) (by
      intro π hπ K₀ hg hy
      have hh := mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hπ).1
      obtain ⟨P,hP,hits⟩ := fieldWeight_hits hy
      obtain ⟨C⟩ := field_certificate N v hh.1 hh.2.2 hsplit hcase K₀ hg P hP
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
      exact Part42s.marked_lambdaHead_fibre C hh.2.1 hπs N.radius (by dsimp [j];omega) (fun i => by
        rw [(mem_monicIrredFinsetK_iff.mp (hP i)).2.2]
        have hti := N.mark_large i;dsimp [j];omega))
  let t := markers m 0
  let prob := (((r+3*B+n:ℕ):ℝ)*((qK K:ℝ)^t)⁻¹+2*(squarefullError K d B r+((qK K:ℝ)^r)⁻¹))
  have hprob : prob ≤ 2*(squarefullError K d B r+1/(qK K:ℝ)^r)+((r:ℝ)+3*B+n)/(qK K:ℝ)^t := by
    dsimp [prob]
    push_cast
    rw [one_div,div_eq_mul_inv,add_comm]
  have hE := hrate A B r t d hsum hsum' hshort (by omega) (by dsimp [t];have := N.mark_large 0;omega)
    (by omega) hpar.2 hlin prob hprob
  have htail := hT A B r hsum hsum' hshort hlin hsmall
  have hboth := combine_pair_error_base (qK K:ℝ) hq (by omega : 1≤n) hGram htail
    (show 0≤(5122*(qK K:ℝ)^(-(4:ℝ)*r))^(1/(2048:ℝ)) by positivity)
    (by simpa only [prob,t,one_div] using hE)
  simpa only [Fin.prod_univ_two,bs,Matrix.cons_val_zero,Matrix.cons_val_one] using hboth



theorem narrow_liouville_squared (S : ℕ) (hS : 40000≤S) :
    SquaredBranch (lambdaK (K:=K)) lowOrUpper S (fun n B => 20*B≤n) := by
  apply narrow_squared_for lambdaK _ 5324 (by norm_num) S hS (narrow_liouville_pairs (K:=K) S hS)
  intro x
  unfold lambdaK
  split_ifs <;> simp [abs_pow]

theorem narrow_liouville (S : ℕ) (hS : 40000≤S) :
    NormBranch (lambdaK (K:=K)) lowOrUpper S (fun n B => 20*B≤n) :=
  normBranch_of_squared (narrow_liouville_squared (K:=K) S hS)

/-- Arbitrary bounded complex weights on all monic slopes. This includes
all shifts strictly below and all shifts exactly one degree above the product. -/
theorem narrow_liouville_typeII :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B → 20*B≤n →
      ∀ h : K[X], ((A+B=n ∧ h≠0 ∧ h.natDegree<A+B) ∨ (A+B+1=n ∧ h.natDegree=n)) →
      ∀ α β : K[X]→ℂ, (∀ a, ‖α a‖≤1) → (∀ b, ‖β b‖≤1) →
      ‖weightedShift lambdaK h A B α β‖≤(qK K:ℝ)^(-(B:ℝ)/2)+(qK K:ℝ)^(-c*n) :=
  Part42u.field_normalize_upper lambdaK Part40f.lambda_scaleDegree (narrow_liouville (K:=K) 40000 (by decide))

end SuperPolyChar2.Part42aa
