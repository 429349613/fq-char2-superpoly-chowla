import SuperPolyChar2.Part52TypeIRowBridge
import SuperPolyChar2.Part52ConcreteTie
import SuperPolyChar2.Part52SignedAssembly

/-! # Type I on the concrete rows entering the signed numerator -/
namespace SuperPolyChar2.Part52ConcreteTypeI
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46j2 Part49c Part52ConcreteDivisors Part52ConcreteTie Part52DyadicCoefficients
open Part52DyadicBrackets Part52ActualInputRows Part52SignedAssembly
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def inDegree (u k : ℕ) : ℕ := 4*(k+2)*u

omit [CharP K 2] in
theorem pair_card (h : K[X]) (u k z d : ℕ) :
    (inModuli K u k).card*(outModuli h z d).card≤
    (qK K)^(2*(inDegree u k+inDegree z d)) := by
  let a := inDegree u k
  let b := inDegree z d
  have hc : ∀ m : ℕ, m+1≤(qK K)^m := by
    intro m
    have c : 2≤qK K := Fintype.one_lt_card
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      calc
        _ ≤ 2*(m+1) := by omega
        _ ≤ _ := by
          calc
            2*(m+1) ≤ 2*(qK K)^m := Nat.mul_le_mul_left 2 ih
            _ ≤ (qK K)^m*qK K := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ c
  have A := card_moduli_le (inModuli K u k) a (fun M hm => ⟨(in_data u k M hm).1,(in_data u k M hm).2.1⟩)
  have B := card_moduli_le (outModuli h z d) b (fun M hm => ⟨(out_data h z d M hm).1,(out_data h z d M hm).2.2.1⟩)
  calc
    _ ≤ (((qK K)^a)*((qK K)^a))*(((qK K)^b)*((qK K)^b)) :=
      Nat.mul_le_mul (A.trans (Nat.mul_le_mul_right _ (hc a))) (B.trans (Nat.mul_le_mul_right _ (hc b)))
    _ = _ := by simp only [←pow_add]; congr 1; dsimp [a,b]; omega

theorem unmarked {f : K[X]→ℤ} (ap : ElementaryAP f) (h : K[X]) (u k z d : ℕ→ℕ)
    (zn : ∀ᶠ n in atTop,z n≤n)
    (sub : Tendsto (fun n : ℕ => ((2*(inDegree (u n) (k n)+inDegree (z n) (d n)):ℕ):ℝ)/(n:ℝ))
        atTop (𝓝 0)) :
    Tendsto (fun n => |replacedRow (fun F => (f (F+h):ℝ)*actual h (z n) (deep (d n)) (F+h))
      n (u n) (k n)| *scale K (z n) n) atTop (𝓝 0) := by
  let S n := inModuli K (u n) (k n)
  let T n := outModuli h (z n) (d n)
  let c n := coeffOf (inCoeff (K:=K) (u n) (k n))
  let v n := coeffOf (coeff h (z n) (deep (d n)))
  have H := Part52WeightedTypeIAtScale.unmarked_sieve_scale ap S T c v
    (fun n => 2*(inDegree (u n) (k n)+inDegree (z n) (d n))) z h zn sub
    (Eventually.of_forall fun n => pair_card h (u n) (k n) (z n) (d n))
    (Eventually.of_forall fun n D hD C hC => by
      obtain ⟨dm,_,dc⟩ := in_data (u n) (k n) D hD
      obtain ⟨cm,cp,_,cc⟩ := out_data h (z n) (d n) C hC
      refine ⟨dm,cm,cp,?_⟩
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right dc (abs_nonneg _)).trans (by simpa using cc))
  apply H.congr'
  filter_upwards [eventually_ge_atTop (h.natDegree+1)] with n hn
  simp only [Part52SignedAssembly.scale,←mul_div_assoc,out_expansion]
  rw [Part52TypeIRowBridge.unmarked_row _ _ _ _ (by omega : h.natDegree < n)]


set_option maxHeartbeats 1700000 in
theorem marked (f : K[X]→ℤ) (hf : f=muK ∨ f=lambdaK)
    {h : K[X]} (h0 : h≠0) (u k z d l H b y : ℕ→ℕ)
    (zn : ∀ᶠ n in atTop,z n≤n)
    (geo : ∀ᶠ n in atTop, h.natDegree < n ∧ y n≤n ∧
      2*(inDegree (u n) (k n)+inDegree (z n) (d n))≤l n ∧
      h.natDegree+inDegree (z n) (d n)≤H n ∧ h.natDegree < b n ∧ l n<b n ∧
      y n+l n+bvMargin (qK K) n+H n≤n/2 ∧
      200*l n≤n ∧ 3*n≤500*b n ∧ 1000*bvMargin (qK K) n≤n) :
    Tendsto (fun n => |replacedMarkedRow (fun F => (f (F+h):ℝ)*actual h (z n) (deep (d n)) (F+h))
      n (u n) (k n) (b n) (y n)| *scale K (z n) n) atTop (𝓝 0) := by
  let S (n D : ℕ) := inModuli K (u n) (k n)
  let T (n D : ℕ) := outModuli h (z n) (d n)
  let c (n D : ℕ) := coeffOf (inCoeff (K:=K) (u n) (k n))
  let v (n D : ℕ) := coeffOf (coeff h (z n) (deep (d n)))
  let Ds n := Icc (b n) (y n)
  have cop : ∀ᶠ n in atTop, ∀ D∈Ds n,∀ P∈monicIrredFinsetK K D,∀ M∈S n D,
      IsCoprime P M := by
    filter_upwards [geo] with n g
    intro D hD P hP M hM
    obtain ⟨_,pi,pdeg⟩ := mem_monicIrredFinsetK_iff.mp hP
    have ⟨mm,md,_⟩ := in_data (u n) (k n) M hM
    have Dl := (mem_Icc.mp hD).1
    have gm := g.2.2.1
    have gb := g.2.2.2.2.2.1
    apply pi.coprime_iff_not_dvd.mpr
    intro dvd
    have bad := natDegree_le_of_dvd dvd mm.ne_zero
    unfold inDegree at gm
    omega
  have A := Part52WeightedTypeIAtScale.marked_sieve_scale f hf Ds S T c v l H z h0 zn
    (geo.mono fun n g D hD => mem_range.mpr (by have := (mem_Icc.mp hD).2; have := g.2.1; omega))
    (by
      filter_upwards [geo] with n g
      intro D hD
      obtain ⟨_,_,L,_,hb,lb,room,mass,minb,marg⟩ := g
      obtain ⟨Dlo,Dhi⟩ := mem_Icc.mp hD
      have ca := (pair_card h (u n) (k n) (z n) (d n)).trans
        (Nat.pow_le_pow_right (Fintype.card_pos (α:=K)) L)
      exact ⟨by omega,by omega,ca,by omega,mass,by omega,marg⟩)
    (by
      filter_upwards [geo] with n g
      intro D _ a ha b' hb'
      obtain ⟨am,ad,ac⟩ := in_data (u n) (k n) a ha
      obtain ⟨bm,bc,bd,bb⟩ := out_data h (z n) (d n) b' hb'
      have L := g.2.2.1
      have HH := g.2.2.2.1
      unfold inDegree at L HH
      refine ⟨am,bm,bc,by omega,by omega,?_⟩
      change |coeffOf (inCoeff (K:=K) (u n) (k n)) a*coeffOf (coeff h (z n) (deep (d n))) b'|≤1
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right ac (abs_nonneg _)).trans (by simpa using bb)) cop
  apply A.congr'
  filter_upwards [geo,cop] with n g nc
  simp only [Part52SignedAssembly.scale,←mul_div_assoc,out_expansion]
  rw [Part52TypeIRowBridge.marked_row _ _ _ _ _ g.2.1 _ g.1 _ _ _ nc]

end SuperPolyChar2.Part52ConcreteTypeI
#print axioms SuperPolyChar2.Part52ConcreteTypeI.unmarked

#print axioms SuperPolyChar2.Part52ConcreteTypeI.marked
