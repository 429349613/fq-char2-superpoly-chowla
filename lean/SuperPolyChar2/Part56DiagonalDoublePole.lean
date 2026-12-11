import SuperPolyChar2.Part56NativeHasseSharp

/-! # The diagonal two-pole phase reduces exactly to two Kloosterman sums -/
namespace SuperPolyChar2.Part56DiagonalDoublePole

open Finset Filter Char2Chowla.Part1 Char2Chowla.Part27a1 Part56KloostermanCurve
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Fixed-domain sum at h=1, with a=b. When a≠0 this is precisely the
sum over all regular finite places. -/
noncomputable def diagonal (a c : K) : ℤ :=
  ∑ u ∈ (univ : Finset K).filter (fun u => u≠0 ∧ u≠1),
    signZ2 (trK (a/u+a/(u+1)+c*u))

omit [Fintype K] in
private theorem as_nonzero {u : K} (h0 : u≠0) (h1 : u≠1) :
    u^2+u≠0 := by
  intro E
  have H : u*(u+1)=0 := by linear_combination E
  have j := (mul_eq_zero.mp H).resolve_left h0
  exact h1 (by simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left j)

omit [Fintype K] in
private theorem recip_pair (a u : K) (h0 : u≠0) (h1 : u≠1) :
    a/u+a/(u+1)=a/(u^2+u) := by
  have hn := as_nonzero h0 h1
  have h1' : u+1≠0 := fun j => h1 (by simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left j)
  have H : u^2+u=u*(u+1) := by ring
  rw [H]
  field_simp
  linear_combination (CharP.cast_eq_zero K 2)*a*u

private theorem trace_pair (c d u : K) (h : d^2+d=c^2) :
    trK (c*u)=trK (d*(u^2+u)) := by
  have E : (c*u)^2=(d*u)^2+d*u^2 := by rw [mul_pow,←h]; ring
  rw [←trK_sq (c*u), E, map_add, trK_sq]
  rw [show d*(u^2+u)=d*u+d*u^2 by ring,map_add]

/-- For a lift d with d²+d=c², summing over the double-covered
trace-zero t=u²+u gives exactly two genuine native Kloosterman sums. -/
theorem diagonal_eq_two (a c d : K) (h : d^2+d=c^2) :
    diagonal a c = kloosterman d a + kloosterman (d+1) a := by
  let U := (univ : Finset K).filter (fun u => u≠0 ∧ u≠1)
  let T := (univ : Finset K).erase 0
  let t := fun u : K => u^2+u
  let f := fun w : K => signZ2 (trK (d*w+a/w))
  have hf : diagonal a c = ∑ u ∈ U,f (t u) := by
    unfold diagonal
    refine sum_congr rfl (fun u hu => ?_)
    have ⟨h0,h1⟩ := (mem_filter.mp hu).2
    rw [recip_pair a u h0 h1]
    dsimp [f,t]
    rw [map_add, trace_pair c d u h,←map_add,add_comm]
  have m : ∀ u ∈ U, t u∈T := by
    intro u hu
    exact mem_erase.mpr ⟨as_nonzero (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2,mem_univ _⟩
  have fibers (w : K) (hw : w∈T) :
      U.filter (fun u => t u=w) = univ.filter (fun u : K => u^2+u=w) := by
    ext u
    simp only [U,t,mem_filter,mem_univ,true_and]
    refine ⟨And.right,fun e => ⟨⟨?_,?_⟩,e⟩⟩
    · intro h0
      subst u
      exact (mem_erase.mp hw).1 (by simpa using e.symm)
    · intro h1
      subst u
      exact (mem_erase.mp hw).1 (by simpa [CharTwo.add_self_eq_zero] using e.symm)
  rw [hf,←sum_fiberwise_of_maps_to m]
  have W : (∑ w ∈ T, ∑ u ∈ U.filter (fun u => t u=w), f (t u)) =
      ∑ w ∈ T, (if trK w=0 then (2:ℤ) else 0)*f w := by
    refine sum_congr rfl (fun w hw => ?_)
    calc
      _ = ∑ u ∈ U.filter (fun u => t u=w), f w :=
        sum_congr rfl (fun u hu => by rw [(mem_filter.mp hu).2])
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,fibers w hw,as_fibre_card]
        split_ifs <;> norm_num
  rw [W]
  -- Write both Kloosterman sums on the same finite set T.
  have Ksum (v : K) : kloosterman v a = ∑ w∈T, signZ2 (trK (v*w+a/w)) := by
    unfold kloosterman
    symm
    exact Finset.sum_subtype (p:=fun u : K=>u≠0) T (fun u=>by simp [T])
      (fun w=>signZ2 (trK (v*w+a/w)))
  rw [Ksum,Ksum,←sum_add_distrib]
  refine sum_congr rfl (fun w _ => ?_)
  dsimp [f]
  have E : (d+1)*w+a/w=(d*w+a/w)+w := by ring
  rw [E,map_add trK (d*w+a/w) w,signZ2_add]
  rcases (by decide : ∀ q : ZMod 2,q=0 ∨ q=1) (trK w) with H|H
  · rw [H,ite_eq_left rfl,signZ2_zero,mul_one]
    ring
  · rw [H,ite_eq_right (by decide),signZ2_one]
    ring


theorem diagonal_eq_zero (a c : K) (hc : trK c=1) : diagonal a c = 0 := by
  let U := (univ : Finset K).filter (fun u => u≠0 ∧ u≠1)
  let g := fun u : K => signZ2 (trK (a/u+a/(u+1)+c*u))
  have two (u : K) : u+1+1=u := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have stable (u : K) (hu : u∈U) : u+1∈U := by
    have H := (mem_filter.mp hu).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro e
      exact H.2 (by simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left e)
    · intro e
      exact H.1 (add_right_cancel (e.trans (zero_add (1:K)).symm))
  have neg (u : K) : g (u+1)=-g u := by
    dsimp [g]
    rw [two,show a/(u+1)+a/u+c*(u+1) = (a/u+a/(u+1)+c*u)+c by ring,
      map_add, signZ2_add,hc,signZ2_one]
    ring
  have E : (∑ u∈U,g u)=∑ u∈U,g (u+1) := by
    refine sum_bij (fun u _ => u+1) stable ?_ ?_ ?_
    · intro u _ v _ h
      exact add_right_cancel h
    · intro v hv
      exact ⟨v+1,stable v hv,two v⟩
    · intro u _
      rw [two]
  simp_rw [neg,sum_neg_distrib] at E
  change ∑ u∈U,g u = 0
  omega

/-- Unconditional sharp-constant bound on the diagonal three-pole
family, using two native elliptic bounds, not genus-two Hasse. -/
theorem diagonal_bound (a c : K) (ha : a≠0) (hc : c≠0) :
    |(diagonal a c : ℝ)| ≤ 4*Real.sqrt (Fintype.card K : ℝ) := by
  rcases (by decide : ∀ q : ZMod 2,q=0 ∨ q=1) (trK c) with tr0|tr1
  · have H : trK (c^2)=0 := (trK_sq c).trans tr0
    obtain ⟨d,hd⟩ := (Char2Chowla.Part18b2.artin_schreier_surj_ker_tr
      trK trK_sq trK_ne_zero (c^2)).mp H
    have d0 : d≠0 := by
      intro e
      exact (pow_ne_zero 2 hc) (by simpa [e] using hd.symm)
    have d1 : d+1≠0 := by
      intro e
      have E : d=1 := by simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left e
      exact (pow_ne_zero 2 hc) (by simpa [E,CharTwo.add_self_eq_zero] using hd.symm)
    rw [diagonal_eq_two a c d hd,Int.cast_add]
    calc _ ≤ |(kloosterman d a : ℝ)|+|(kloosterman (d+1) a : ℝ)| := abs_add_le _ _
         _ ≤ _ := by
           have H₀ := Part56NativeHasse.sharp d0 ha
           have H₁ := Part56NativeHasse.sharp d1 ha
           linarith only [H₀,H₁]
  · rw [diagonal_eq_zero a c tr1,Int.cast_zero,abs_zero]
    positivity

end SuperPolyChar2.Part56DiagonalDoublePole
#print axioms SuperPolyChar2.Part56DiagonalDoublePole.diagonal_eq_two
#print axioms SuperPolyChar2.Part56DiagonalDoublePole.diagonal_bound
