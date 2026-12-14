
import SuperPolyChar2.Part64AxisTwoFixedMMask

/-!
# Part64 P6: uniform native joint Bessel bound on the actual fixed-M box

Only this nonnegative W-1 stage uses the auxiliary prime shift.
The signed W stage must keep the original H and only now may group
the long squarefree pieces by their two actual class labels.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part46f Part46h1 SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J : ℕ}
attribute [local instance] fintypeMonicDegK
set_option maxHeartbeats 1400000

private theorem axisTwo_powers_dominate (hJ : 0 < J) (L : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 16*N/J ≤ r → 8*(N:ℝ)^L ≤ (qK K:ℝ)^r := by
  let q : ℝ := qK K
  have q1 : 1 < q := by linarith [qK_cast_ge_two (K:=K)]
  have q0 := zero_lt_one.trans q1
  let c := Real.log q/(J:ℝ)
  have cj : 0 < (J:ℝ) := by positivity
  have c0 : 0 < c := div_pos (Real.log_pos q1) cj
  have H := (isLittleO_pow_exp_pos_mul_atTop L c0).bound (show (0:ℝ) < 1/8 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually H,
    eventually_ge_atTop J] with N hN jN
  intro r hr
  have m := Nat.mod_add_div (16*N) J
  have l := Nat.mod_lt (16*N) hJ
  have rr := Nat.mul_le_mul_left J hr
  have RR : N ≤ J*r := by omega
  have hRR : (N:ℝ) ≤ (J:ℝ)*r := by exact_mod_cast RR
  have hN0 : 0 ≤ (N:ℝ) := by positivity
  change ‖(N:ℝ)^L‖ ≤ (1/8:ℝ)*‖Real.exp (c*(N:ℝ))‖ at hN
  rw [Real.norm_of_nonneg (pow_nonneg hN0 _),Real.norm_of_nonneg (Real.exp_pos _).le] at hN
  change 8*(N:ℝ)^L ≤ q^r
  refine le_trans (show 8*(N:ℝ)^L ≤ Real.exp (c*(N:ℝ)) by linarith) ?_
  rw [←Real.rpow_natCast,Real.rpow_def_of_pos q0]
  apply Real.exp_le_exp.mpr
  unfold c
  rw [div_mul_eq_mul_div,div_le_iff₀ cj]
  nlinarith only [mul_le_mul_of_nonneg_left hRR (Real.log_pos q1).le]

/-- For every fixed n, the cutoff a=N-e-d is the genuine lower-side
degree. The full M layer is not yet regrouped or averaged out. -/
theorem axisTwo_fixedM_w_uniform (δ : ℝ) (hδ : 0 < δ) (hJ : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ e d v : ℕ,
      d ≤ e → 68*N ≤ J*(N-2*e) → J*v ≤ N →
      (e:ℝ) ≤ (1/2-δ)*((N:ℝ)+1) →
      let z := 16*N/J
      let a := N-e-d
      ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k+1=r+m ∧ e+d+a=N ∧
        r+2*m=a+1 ∧ r+a=2*k+1 ∧
      let ρ := witnessDegree J (e+r+v)
      StrictMono ρ ∧ (∑ i,ρ i)=e+r+v ∧
        (∀ i,0 < ρ i ∧ e+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r) ∧
      ∀ (s Q H : K[X]), s.Monic → Q.Monic → Squarefree Q →
        IsCoprime (s^2*Q) H → H.Monic → H.natDegree=N+1 →
        Q.natDegree+2*s.natDegree=e → s.natDegree ≤ (Nat.clog 2 N)^2 →
        1 ≤ compactWitnessDensity ρ (s^2*Q)*(N:ℝ)^(2*J) ∧
        axisTwoWError ρ r s Q H d a/((qK K:ℝ)^a*(qK K:ℝ)^d) ≤ C/(N:ℝ)^A := by
  obtain ⟨C,c0,w⟩ := compact_axis_weight_uniform (hayesSqrtRoots_charTwo K) hJ
  let q : ℝ := qK K
  have q0 : 0 < q := qK_cast_pos
  obtain ⟨Np,HP⟩ := eventually_atTop.mp (axisTwo_auxiliary_prime_uniform (K:=K) δ hδ)
  refine ⟨2*C+2,by positivity,?_⟩
  intro A
  obtain ⟨Nw,HW⟩ := w A
  obtain ⟨Ng,HG⟩ := eventually_atTop.mp (axisTwo_powers_dominate (K:=K) hJ (3*J+2+A))
  refine ⟨max Np (max Nw (max Ng (max (J+3) 10))),?_⟩
  intro N hN e d v de half hv eh z a
  have hNp : Np ≤ N := by omega
  have hNw : Nw ≤ N := by omega
  have hNg : Ng ≤ N := by omega
  have hNJ : J ≤ N := by omega
  have N3 : 3 ≤ N := by omega
  have N0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ez : e ≤ N/2 := by
    by_contra! nt
    have ee : N-2*e=0 := by omega
    rw [ee,mul_zero] at half
    omega
  obtain ⟨r,k,m,hr,hm,hkm,hd,hrm,hkr,hmon,hρsum,hρ,HB⟩ := HW N hNw e d v de half hv
  let ρ := witnessDegree J (e+r+v)
  refine ⟨r,k,m,hr,hm,hkm,hd,hrm,hkr,hmon,hρsum,hρ,?_⟩
  intro s Q H hs hQ sqf cop hmH dH dM ds
  let M := s^2*Q
  let p := compactWitnessDensity ρ M
  have MM : M.Monic := (hs.pow 2).mul hQ
  have dm : M.natDegree=e := by rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow];omega
  have hroom : (M.natDegree:ℝ) ≤ (1/2-δ)*((N+1:ℕ):ℝ) := by rwa [dm,Nat.cast_add,Nat.cast_one]
  obtain ⟨h,hM,hi,dh,hmod⟩ := HP (N+1) (by omega) M H MM cop.symm hroom
  have hdegh : h.natDegree=N-1 := by omega
  have degh : h.degree < (N:WithBot ℕ) := by
    rw [degree_eq_natDegree hM.ne_zero,hdegh]
    exact_mod_cast (show N-1 < N by omega)
  have qm : IsCoprime Q h :=
    axisTwo_small_coprime_prime hi hQ.ne_zero (by omega)
  obtain ⟨lo,ow⟩ := HB s Q h hs hQ sqf qm hM.ne_zero degh dM ds
  have plo : 1 ≤ p*(N:ℝ)^(2*J) := lo
  have hp : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le plo) (by positivity)
  have hdet : 1 ≤ z := by
    unfold z
    exact (Nat.le_div_iff_mul_le hJ).mpr (by omega)
  have rpos : 0 < r := by omega
  have I0 : 0 < (Iq K r:ℝ) := axisTwo_Iq_pos rpos
  have kn : k ≤ a := by omega
  have cap (F : K[X]) (mF : IsMonicOfDegree F (M.natDegree+a))
      (π : K[X]) (hπ : π∈monicIrredFinsetK K r) :
      ‖axisDivisorCount ρ M (axisD (π*Q) F)‖ ≤ (N:ℝ)^J := by
    obtain ⟨pm,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hπ
    have L : ((π*Q)*F).natDegree=2*(s.natDegree+Q.natDegree+k)+1 := by
      rw [(pm.mul hQ).natDegree_mul mF.monic,pm.natDegree_mul hQ,pd,mF.natDegree_eq,dm]
      omega
    have ⟨cm,cd,_⟩ := axisD_monic_and_deg_of_odd_prod (pm.mul hQ) mF.monic L
    exact compact_axis_divisor_mass ⟨cd,cm⟩ (fun i=> (hρ i).1)
      (fun i=> (Nat.div_le_self ..).trans (by omega)) M
  have W := axisTwo_w_fixedM_compare (d:=d) (a:=a) hs hQ rpos hmH.ne_zero hi hmod
    (by omega) (by omega : M.natDegree < h.natDegree)
    (by rw [dm,hd]; exact degh) hp (by positivity : 0 ≤ (N:ℝ)^J) cap
  let b := axisTwoMaskBudget ρ r s Q H h ((N:ℝ)^J)
  have b0 : 0 ≤ b := by unfold b axisTwoMaskBudget; positivity
  have sh : ((H.natDegree+h.natDegree:ℕ):ℝ)=2*(N:ℝ) := by
    rw [dH,hdegh,show N+1+(N-1)=2*N by omega,Nat.cast_mul]
    norm_num
  have ip : 1/(Iq K r:ℝ) ≤ (2*(N:ℝ))/q^r := by
    refine (div_le_div_iff₀ I0 (pow_pos q0 _)).mpr ?_
    rw [one_mul]
    have bl : q^r ≤ 2*(r:ℝ)*(Iq K r:ℝ) := by
      dsimp only [q]
      exact_mod_cast (show qK K^r≤2*r*Iq K r by simpa only [mul_assoc] using Iq_lower_bound (K:=K) rpos)
    exact bl.trans (by gcongr; exact_mod_cast (show r ≤ N by omega))
  have pinv : 1/p ≤ (N:ℝ)^(2*J) := (div_le_iff₀ hp).mpr (by rwa [mul_comm])
  have hb : b ≤ 1/(N:ℝ)^A := by
    unfold b axisTwoMaskBudget
    rw [sh]
    calc
      _ = (2*(N:ℝ)*(N:ℝ)^J)*(1/(Iq K r:ℝ))*(1/p) := by ring
      _ ≤ (2*(N:ℝ)*(N:ℝ)^J)*(2*(N:ℝ)/q^r)*(N:ℝ)^(2*J) := by gcongr
      _ = 4*(N:ℝ)^(3*J+2)/q^r := by
        rw [show 3*J+2=J+2*J+2 by omega,pow_add,pow_add]
        ring
      _ ≤ 1/(N:ℝ)^A := by
        rw [div_le_div_iff₀ (pow_pos q0 _) (pow_pos N0 _),one_mul,mul_assoc,←pow_add]
        have hh := HG N hNg r hr
        exact (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ)≤8) (by positivity)).trans hh
  have b2 : b^2 ≤ 1/(N:ℝ)^A := by
    have o : 1 ≤ (N:ℝ)^A := one_le_pow₀ (by exact_mod_cast (show 1 ≤ N by omega))
    have u : 1/(N:ℝ)^A ≤ 1 := (div_le_one (pow_pos N0 _)).mpr o
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_right (hb.trans u) b0).trans (by simpa only [one_mul] using hb)
  refine ⟨lo,?_⟩
  have div0 : 0 < (qK K:ℝ)^a*(qK K:ℝ)^d := by positivity
  apply (div_le_div_of_nonneg_right W div0.le).trans
  change (2*compactWError ρ s Q h d a r+2*((qK K:ℝ)^a*(qK K:ℝ)^d)*b^2) /
    ((qK K:ℝ)^a*(qK K:ℝ)^d) ≤ _
  rw [add_div,mul_div_assoc 2,show 2*((qK K:ℝ)^a*(qK K:ℝ)^d)*b^2 /
    ((qK K:ℝ)^a*(qK K:ℝ)^d)=2*b^2 by
      rw [mul_assoc,mul_div_assoc,mul_div_cancel_left₀ _ div0.ne']]
  have b2' := mul_le_mul_of_nonneg_left b2 (show (0:ℝ) ≤ 2 by norm_num)
  exact (add_le_add (mul_le_mul_of_nonneg_left ow (by norm_num)) b2').trans_eq (by ring)

end
end SuperPolyChar2.Part64
#print axioms SuperPolyChar2.Part64.axisTwo_fixedM_w_uniform
