import SuperPolyChar2.Part44jWideWitnessDecay
import SuperPolyChar2.Part44q5WideAbsorption
import SuperPolyChar2.Part44pFieldGramTransfer
import SuperPolyChar2.Part44v3FieldRetention

/-! # Wide-band transfer from the signed marked Gram estimate -/
namespace SuperPolyChar2.Part44q
open Filter Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part39a Part40d Part42q Part42u Part44v Part44p
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance fieldWideBranchMonic (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

set_option maxHeartbeats 650000 in
theorem wide_branch_of_signed (f : K[X]→ℤ) (hf : ∀ z, |f z|≤1) (S : ℕ)
    (hS : 40000≤S) (hraw : SignedWide f S) :
    SquaredBranch f lowOrUpper S (fun n B => n≤20*B) := by
  classical
  obtain ⟨C,u,hC,hu,P,H⟩ := hraw
  obtain ⟨V,hV,HW⟩ := Part44j.wide_prime_witness_decay (F:=K)
  obtain ⟨δ,hδ,Hrate⟩ := wide_moment_eventually (K:=K) (S:=S) (by omega)
    (show 0<9*V by positivity) hC hu P
  refine ⟨1,δ,one_pos,hδ,0,?_⟩
  filter_upwards [H,Hrate,eventually_ge_atTop (8*S)] with n hh hrate hn A B hB hlo hhi hband hw h hheight α β hα hβ
  let p := if h.natDegree=A+B+1 then A else A+1
  let r := Part42f.parityRadius S n p
  let t := max ((A+3)/4) (B+160*r)
  have h2S : 2*S≤n := by omega
  obtain ⟨hr,hmod,hlin,hsmall,hcut⟩ := Part42f.radius_spec p hS h2S hband
  change n≤2*S*r at hlin
  change r%2=p%2 at hmod
  change 20000*r≤n at hsmall
  change 4*B+1000*r≤n at hcut
  have hmult : (2*S)*4≤(2*S)*r := by rw [show (2*S)*4=8*S by ring];exact hn.trans hlin
  have hr4 : 4≤r := Nat.le_of_mul_le_mul_left hmult (by omega)
  have ht : 0<t := by dsimp [t];omega
  have sep : 2*r<t := by dsimp [t];omega
  have hb : B<t := by dsimp [t];omega
  have ha : A≤4*t := by dsimp [t];omega
  have hrm : r+2*t≤A+1 := by dsimp [t];omega
  have htn : t≤n := by dsimp [t];omega
  have hdata := field_height_parity (r:=r) hheight hmod
  let E := 9*(V*(qK K:ℝ)^(-(24/(S:ℝ))*n))
  have hE : 0≤E := by dsimp [E];positivity
  have hΓ := field_gram_from_moment h hr4 ht ha hb sep hrm hdata.2.2 f hf α β hα hβ hE (fun i j hne => by
    obtain ⟨im,ip,idg⟩ := mem_monicIrredFinsetK_iff.mp i.2
    obtain ⟨jm,jp,jdg⟩ := mem_monicIrredFinsetK_iff.mp j.2
    exact (HW p hS h2S hband hhi hlo hw im jm ip jp (fun e => hne (Subtype.ext e))
      idg jdg hdata.1 hdata.2.1 (fun _ => 1) (fun _ => by norm_num)).2.2.1)
  have hraw' := hh A B hB hlo hhi hband hw h hheight
  have hz := hrate r t hr ht (by omega) htn hlin E (markedGram r t A B f h)
    hE (by dsimp [E];ring_nf;exact le_refl _) hraw'
  rw [pow_zero,mul_one,one_mul]
  exact (hΓ.trans hz).trans (le_add_of_nonneg_left (by positivity))

end SuperPolyChar2.Part44q
