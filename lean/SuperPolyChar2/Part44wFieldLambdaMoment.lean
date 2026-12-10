import SuperPolyChar2.Part42y2FieldAxisBound
import SuperPolyChar2.Part42s5LambdaMarkedTransfer
import SuperPolyChar2.Part42s4MarkedLambdaFibre

/-! # The marked Liouville pair over arbitrary finite fields of characteristic two -/
namespace SuperPolyChar2.Part44w

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part36b2b Part39a Part42k Part42k1 Part42m Part42s Part42y
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n
noncomputable local instance (m : ℕ) : Fintype (degreeLT K m) := fintypeDegreeLTK K m

/-- Explicit unconditional signed bound on each retained pair and good prime axis.
The witness is the count of simultaneous prime divisors on the original two rows. -/
theorem retained_lambda_moment {A B r d m t j n : ℕ} {h π : K[X]} {b : Fin 2→MonicDegK K B}
    (v : RetainedPair h b r) (G : Geometry m (4*r) d B r r (5*r) (fun _ => t))
    (hπ : π.Monic) (hi : Irreducible π) (hr : π.natDegree=r) (hA : 4≤A)
    (hB : 2*B+2≤A) (hsp : d+m=A) (hrd : r≤d) (htd : t≤d) (hmarks : 5*r<t)
    (hcase : (A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1))
    (hh : h.natDegree≤n) (hπb : ¬π∣(b 0).1*(b 1).1)
    (hΔ : (b 1).1*axisD π ((b 0).1*h)+(b 0).1*axisD π ((b 1).1*h)≠0)
    (hj : 2*j+r≤4*r) :
    let Y := fieldWeight (fun _ => t) π (fun i => (b i).1) (fun _ => h)
    let M := ((d+B:ℕ):ℝ)^2
    let η := (2*(qK K:ℝ)^j)^2*(2*Real.exp (-(Real.log (qK K:ℝ))*(r:ℝ)/2048))
    let V := ((r+3*B+n:ℕ):ℝ)*((qK K:ℝ)^t)⁻¹ + 2*(squarefullError K d B r+((qK K:ℝ)^r)⁻¹)
    |wAvg (fun a : MonicDegK K A => Y a.1*
      ((lambdaK ((b 0).1*a.1+h):ℝ)*(lambdaK ((b 1).1*a.1+h):ℝ)))| ≤
      4*M*(2*((qK K:ℝ)^j)⁻¹+2*(qK K:ℝ)^(((A+B+1)/2:ℕ):ℝ)/(qK K:ℝ)^A)+η*M+M*V := by
  classical
  intro Y M η V
  let bs (i : Fin 2) := (b i).1
  let bad (a : MonicDegK K A) := badRows π h bs (fun i => v.Z.core i*v.Z.root i)
    (fun i => v.Z.core i*v.Z.reduced i) t (5*r) a.1
  have hbox : π.natDegree+2*m≤A+1 ∧ h.natDegree≤A+B+1 := by
    rcases hcase with ⟨ho,hl⟩|⟨he,_,ht⟩ <;> omega
  have hBt : B<t := by have := G.primeLarge 0;omega
  have hη : 0≤η := by dsimp only [η];positivity
  have hpt (a : MonicDegK K A) : |Y a.1|≤M :=
    fieldWeight_bound _ bs hπ hr (fun i => (b i).2.1) (fun i => (b i).2.2) hcase a
  have hu (i : Fin 2) : ¬π∣v.Z.core i := by
    intro hv
    have hc : v.Z.core i ∣ (b i).1 :=
      ⟨v.Z.g i*(v.Z.root i)^2,by rw [← v.b_eq i,v.Z.b_eq i];ring⟩
    have hp := hv.trans hc
    fin_cases i
    · exact hπb (dvd_mul_of_dvd_left hp _)
    · exact hπb (dvd_mul_of_dvd_right hp _)
  have hlocal (a : MonicDegK K A) (hg : ¬bad a) (hp : 0<Y a.1) :
      |wAvg (fun x : degreeLT K m => ∏ i, (lambdaHeadK K j
        ((v.Z.core i*(v.Z.root i)^2)*(a.1+π*x.1^2)+v.Z.reduced i):ℝ))|≤η := by
    obtain ⟨p,hP,hits⟩ := fieldWeight_hits hp
    obtain ⟨C⟩ := v.axisCertificate (fun _ => t) G (fun _ => hmarks) hπ hr (by omega)
      hsp hcase a hg p hP hits
    exact marked_lambdaHead_fibre C hi hu (by have := G.gapPos;omega) hj
      (fun i => by rw [(mem_monicIrredFinsetK_iff.mp (hP i)).2.2];omega)
  have hmain := marked_lambda_of_good_heads (j:=j) v hA hB hbox.2 hbox.1 Y
    (sq_nonneg _) hη (fieldWeight_nonneg _ _ _ _) (fieldWeight_invariant _ _ _ _) hpt bad hlocal
  have hbs : v.Z.b=bs := funext v.b_eq
  have hbad := field_bad_cost (cut:=5*r) (n:=n) v.Z (fun _ => t) hπ hi hr hsp (by omega)
    hrd (by omega) htd hBt (fun i => v.b_eq i ▸ (b i).2.1) (fun i => v.b_eq i ▸ (b i).2.2)
    hcase hh (by simpa only [hbs] using hπb) (by simpa only [hbs] using hΔ)
    (v.squarefull hπ hi hr hsp (by omega) (by omega) (by omega) hcase)
  rw [hbs] at hbad
  have hmean : wAvg (fun a : MonicDegK K A => Y a.1) ≤ M := by
    have hq := qK_cast_pos (K:=K)
    rw [wAvg,card_monicDegK,Nat.cast_pow,div_le_iff₀ (pow_pos hq A)]
    apply (Finset.sum_le_sum (fun a _ => (le_abs_self _).trans (hpt a))).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_monicDegK,Nat.cast_pow]
    ring
  simp only [Fin.prod_univ_two] at hmain
  exact hmain.trans (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hmean hη) _) hbad)

end SuperPolyChar2.Part44w
