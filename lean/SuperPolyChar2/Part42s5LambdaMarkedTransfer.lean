import SuperPolyChar2.Part42sLiouvilleHead
import SuperPolyChar2.Part42k3RetainedCertificate
import SuperPolyChar2.Part42k2aMarkedFubini

/-! # From the local marked Liouville head to the original pair on monic inputs -/

namespace SuperPolyChar2.Part42s
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b1A
open Part32a Part36b2b Part39a Part42i Part42j Part42k Part42m
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance outerMonics (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n
noncomputable local instance outerPolys (n : ℕ) : Fintype (degreeLT K n) := fintypeDegreeLTK K n

private theorem bounded_lambda (f : K[X]) : |(lambdaK f:ℝ)| ≤ 1 := by
  exact_mod_cast (show |lambdaK f|≤1 by
    rw [lambdaK_eq_sum_sqDiv_K (N:=f.natDegree/2) le_rfl]
    exact (abs_lambdaHeadK_and_tail_le_one _ _).1)

private theorem avg_diff_scale {X : Type*} [Fintype X] (w f g : X→ℝ) (c : ℝ) (hc : |c|≤1) :
    |wAvg (fun x => w x*f x)| ≤ wAvg (fun x => |w x*(f x-c*g x)|)+|wAvg (fun x => w x*g x)| := by
  have he : wAvg (fun x => w x*f x)=wAvg (fun x => w x*(f x-c*g x))+c*wAvg (fun x => w x*g x) := by
    unfold wAvg;rw [←mul_div_assoc,←add_div,Finset.mul_sum,←Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro x _;ring
  have diff : |wAvg (fun x => w x*(f x-c*g x))| ≤ wAvg (fun x => |w x*(f x-c*g x)|) := by
    unfold wAvg
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg _ : 0≤(Fintype.card X:ℝ))]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  rw [he]
  exact (abs_add_le ..).trans (add_le_add diff (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hc))

/-- The Liouville truncation is paid once on the monic layer. Exceptional
fibres are charged their actual marked weight, independently of the divisor cut. -/
theorem marked_lambda_of_good_heads {A B r m j : ℕ} {h π : K[X]} {b : Fin 2→MonicDegK K B}
    (v : RetainedPair h b r) (hA : 4≤A) (hB : 2*B+2≤A) (dh : h.natDegree≤A+B+1)
    (hm : π.natDegree+2*m≤A+1)
    (Y : K[X]→ℝ) {M η : ℝ} (hM : 0≤M) (hη : 0≤η) (hY : ∀ a,0≤Y a)
    (hYfix : ∀ a u,Y (a+π*u^2)=Y a) (hYbd : ∀ a : MonicDegK K A, |Y a.1|≤M)
    (Bad : MonicDegK K A→Prop) [DecidablePred Bad]
    (hgood : ∀ a : MonicDegK K A, ¬ Bad a → 0<Y a.1 →
      |wAvg (fun u : degreeLT K m => ∏ i, (lambdaHeadK K j
        ((v.Z.core i*(v.Z.root i)^2)*(a.1+π*u.1^2)+v.Z.reduced i):ℝ))| ≤ η) :
    |wAvg (fun a : MonicDegK K A => Y a.1 * ∏ i,(lambdaK ((b i).1*a.1+h):ℝ))| ≤
      4*M*(2*((qK K:ℝ)^j)⁻¹ + 2*(qK K:ℝ)^(((A+B+1)/2:ℕ):ℝ)/(qK K:ℝ)^A) +
      η*wAvg (fun a : MonicDegK K A => Y a.1) + wAvg (fun a => if Bad a then Y a.1 else 0) := by
  classical
  let e i := v.Z.core i*(v.Z.root i)^2
  let z := v.Z.reduced
  let Q (a : K[X]) := ∏ i,(lambdaHeadK K j (e i*a+z i):ℝ)
  let c : ℝ := ∏ i,(lambdaK (v.Z.g i):ℝ)
  have hbd (i) : (e i).natDegree≤B :=
    ((natDegree_le_of_dvd ((v.b_eq i).symm.trans (v.Z.b_eq i) ▸ dvd_mul_left _ _) (b i).2.1.ne_zero)).trans_eq (b i).2.2
  have hdz (i) : (z i).natDegree≤A+B+1 := by
    by_cases he : h=0
    · have hz : z i=0 :=
        (mul_eq_zero.mp ((v.Z.h_eq i).symm.trans ((v.h_eq i).trans he))).resolve_left (v.gm i).ne_zero
      simp [hz]
    · exact (natDegree_le_of_dvd ((v.h_eq i).symm.trans (v.Z.h_eq i) ▸ dvd_mul_left _ _) he).trans dh
  have he := weighted_lambda_truncation (J:=j) (K:=K) (k:=2) hA hB (fun i => (b i).1) (fun _ => h)
    v.Z.g e z (fun i => (v.b_eq i).symm.trans (v.Z.b_eq i)) (fun i => (v.h_eq i).symm.trans (v.Z.h_eq i))
    (fun i => (v.corem i).mul ((v.rootm i).pow 2)) hbd v.Z.coprime hdz (fun a => Y a.1) hM hYbd
  have hc : |c|≤1 := by
    unfold c; rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => bounded_lambda (v.Z.g i))
  have hQ (a) : |Q a|≤1 := by
    unfold Q;rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
      (fun i _ => by exact_mod_cast (abs_lambdaHeadK_and_tail_le_one (K:=K) j (e i*a+z i)).1)
  have hlocal := marked_fubini π hm Y Q hY hYfix hQ Bad hη hgood
  have hh := avg_diff_scale (fun a : MonicDegK K A => Y a.1) (fun a => ∏ i,(lambdaK ((b i).1*a.1+h):ℝ))
    (fun a => Q a.1) c hc
  refine hh.trans ((add_le_add he hlocal).trans_eq ?_)
  push_cast
  ring

end SuperPolyChar2.Part42s
