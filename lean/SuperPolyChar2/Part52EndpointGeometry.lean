import SuperPolyChar2.Part52ConcreteAssembly
import SuperPolyChar2.Part52ConcreteTypeI
import SuperPolyChar2.Part52ConcreteTypeII
import SuperPolyChar2.Part52StripBudget
import SuperPolyChar2.Part51TypeITransfer

/-! # The signed μ/λ endpoint reduced to explicit degree geometry -/
namespace SuperPolyChar2.Part52EndpointGeometry
open Polynomial Filter Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part49c Part52ConcreteTypeI Part52JointBinBound Part52PrimeBudget
open Part52DyadicSigned Part52DyadicDenominator Part52DyadicPrimeGap
open scoped Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

structure Geometry (h : K[X]) (c : ℝ) (z u k b y R l H : ℕ→ℕ) : Prop where
  grows : Tendsto k atTop atTop
  bGrows : Tendsto b atTop atTop
  sub : Tendsto (fun n : ℕ => (((2*(inDegree (u n) (k n)+inDegree (z n) (k n)):ℕ):ℝ)/(n:ℝ))) atTop (𝓝 0)
  width₂ : Tendsto (fun n => ((n/2-y n:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 0)
  width₃ : Tendsto (fun n => ((n-3*b n+1:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 0)
  decay : Tendsto (fun n : ℕ => ((n:ℝ)/(u n:ℝ))*rate 4 (k n)) atTop (𝓝 0)
  sieve : ∀ᶠ n in atTop,
    max 2 (h.natDegree+1)≤z n ∧ z n≤u n ∧ u n+1≤b n ∧
    b n≤y n ∧ n < 3*(y n+1) ∧ n < 4*b n ∧ 3*b n≤n ∧ 2*y n<n ∧ b n+y n≤n ∧
    0<R n ∧ inDegree (z n) (k n)≤R n ∧
    inDegree (u n) (k n)+inDegree (z n) (k n)≤n-y n ∧ 6*R n≤b n
  marks : ∀ᶠ n in atTop,
    2*(inDegree (u n) (k n)+inDegree (z n) (k n))≤l n ∧
    h.natDegree+inDegree (z n) (k n)≤H n ∧ h.natDegree < b n ∧ l n<b n ∧
    y n+l n+bvMargin (qK K) n+H n≤n/2 ∧
    200*l n≤n ∧ 3*n≤500*b n ∧ 1000*bvMargin (qK K) n≤n
  window : ∀ᶠ n in atTop,
    n.sqrt≤n-3*b n ∧ 2*(R n+bvMargin (qK K) n)≤u n+1 ∧
    ((R n+bvMargin (qK K) n:ℕ):ℝ)≤c*(n-3*b n:ℕ)

set_option maxHeartbeats 2100000 in
theorem endpoint {h : K[X]} (h0 : h≠0) (f : K[X]→ℤ) (hf : f=muK ∨ f=lambdaK) :
    ∃ c : ℝ, 0<c ∧ ∀ z u k b y R l H, Geometry h c z u k b y R l H →
      Tendsto (fun n => roughSigned (fun F => (f F:ℝ)) h n (z n) / (roughPrimeCount h n (z n):ℝ))
        atTop (𝓝 0) := by
  have ap : Part46j2.ElementaryAP f := by
    rcases hf with rfl | rfl
    · exact Part46j2.mobius_elementary_ap
    · exact Part46j2.liouville_elementary_ap
  have gap : Part45ah.GapThird f := by
    rcases hf with rfl | rfl
    · exact Part45ah.field_mobius_gap
    · exact Part45ah.field_liouville_gap
  have hf₁ (F : K[X]) : |(f F:ℝ)|≤1 := by
    rcases hf with rfl | rfl
    · exact Part51TypeITransfer.abs_muK_real_le_one F
    · exact Part51TypeITransfer.abs_lambdaK_real_le_one F
  obtain ⟨c,cp,G⟩ := Part52ConcreteTypeII.rapid_rows f gap h0
  refine ⟨c,cp,?_⟩
  intro z u k b y R l H geo
  have room : ∀ᶠ n in atTop, 6*R n≤b n ∧ n≤4*b n ∧ z n≤n := by
    filter_upwards [geo.sieve] with n g
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := g
    exact ⟨by assumption,by omega,by omega⟩
  have tG : Tendsto (fun n => cubeCut (b n)) atTop atTop := by
    unfold cubeCut
    exact ((tendsto_nat_floor_atTop (α:=ℝ)).comp
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop)).comp geo.bGrows
  have gapSmall : ∀ᶠ n in atTop, gapRate (k n)≤1 :=
    ((tendsto_order.mp (gapRate_tendsto.comp geo.grows)).2 1 (by norm_num)).mono (fun _ h => h.le)
  have sched := (by
    filter_upwards [geo.sieve,tG.eventually_ge_atTop 1,gapSmall] with n g Tp Gp
    obtain ⟨hz,zu,ub,by',n3,n4,b3,y2,fit,rp,sup,size,room⟩ := g
    exact ⟨hz,zu,by omega,by',n3,n4,b3,y2,rp,by omega,sup,size,room,Gp⟩ :
    ∀ᶠ n in atTop, max 2 (h.natDegree+1)≤z n ∧ z n≤u n ∧ z n<b n ∧
      b n≤y n ∧ n < 3*(y n+1) ∧ n < 4*b n ∧ 3*b n≤n ∧ 2*y n<n ∧
      0<R n ∧ 0<cubeCut (b n) ∧ 4*(k n+2)*z n≤R n ∧
      4*(k n+2)*u n+4*(k n+2)*z n≤n-y n ∧ 6*R n≤b n ∧ gapRate (k n)≤1)
  have be := Part52StripBudget.uniform (K:=K) R b z geo.bGrows room
  have BE : ∀ᶠ n in atTop, ∀ m∈Icc (b n) n,
      Part52PrimeSieveError.scaledBudget K (R n) (cubeCut (b n)) m≤(qK K:ℝ)^m/(z n:ℝ) := by
    filter_upwards [be,geo.sieve] with n bnd g m hm
    exact (bnd m hm).resolve_right (by have := g.1; omega)
  have M : ∀ᶠ n in atTop, h.natDegree < n ∧ y n≤n ∧
      2*(inDegree (u n) (k n)+inDegree (z n) (k n))≤l n ∧
      h.natDegree+inDegree (z n) (k n)≤H n ∧ h.natDegree < b n ∧ l n<b n ∧
      y n+l n+bvMargin (qK K) n+H n≤n/2 ∧
      200*l n≤n ∧ 3*n≤500*b n ∧ 1000*bvMargin (qK K) n≤n := by
    filter_upwards [geo.sieve,geo.marks] with n s a
    obtain ⟨_,_,_,_,_,_,b3,y2,_,_,_,_,_⟩ := s
    exact ⟨by have := a.2.2.1; omega,by omega,a⟩
  have W := G u b y z k R (by
    filter_upwards [geo.sieve,geo.marks,geo.window,room] with n s m w r
    obtain ⟨_,_,_,_,_,_,b3,_,fit,_,sup,_,r6⟩ := s
    obtain ⟨sq,small,long⟩ := w
    have hb := m.2.2.1
    have mg := m.2.2.2.2.2.2.2
    exact ⟨by omega,fit,r.2.2,sup,by omega,by omega,sq,b3,small,long⟩)
  apply Part52ConcreteAssembly.assemble_concrete h0 (fun P => (f P:ℝ)) hf₁
    u z k k b y R (fun n => cubeCut (b n)) (sched.mono fun _ a => by obtain ⟨_,_,_,_,_,_,b3,_,_,_,_,_,rm,_⟩ := a; omega)
    geo.grows sched BE geo.width₂ geo.width₃ ?_ geo.decay
    (unmarked ap h u k z k (room.mono fun _ a => a.2.2) geo.sub)
    (marked f hf h0 u k z k l H b y (room.mono fun _ a => a.2.2) M) W.1 W.2
  filter_upwards [geo.sieve,geo.window] with n s w
  obtain ⟨_,_,ub,_,_,_,_,_,fit,_,_,_,_⟩ := s
  exact ⟨by have := w.2.1; omega,ub,fit⟩

end SuperPolyChar2.Part52EndpointGeometry
#print axioms SuperPolyChar2.Part52EndpointGeometry.endpoint

