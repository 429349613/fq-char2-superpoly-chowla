import SuperPolyChar2.Part52EndpointGeometry
import SuperPolyChar2.Part52SlowGeometry

/-! # A simultaneous schedule for every diverging sublinear cutoff -/
namespace SuperPolyChar2.Part52ScheduleGeometry
open Polynomial Filter Real Char2Chowla.Part27a1 Part49c
open Part52ConcreteTypeI Part52JointBinBound Part52EndpointGeometry
open scoped Topology
variable {K : Type*} [Field K] [Fintype K]

private theorem ratio_zero (a t : ℕ→ℕ) (tg : Tendsto t atTop atTop) (C : ℕ)
    (cap : ∀ᶠ n in atTop,t n*a n≤C*n) :
    Tendsto (fun n : ℕ => (a n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have T : Tendsto (fun n => (t n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp tg
  have V := (tendsto_inv_atTop_zero.comp T).const_mul (C:ℝ)
  simp only [mul_zero] at V
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ V
  filter_upwards [cap,tg.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with n hc ht nn
  have tp : (0:ℝ)<t n := by exact_mod_cast (show 0<t n by omega)
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  change (a n:ℝ)/(n:ℝ)≤(C:ℝ)*(t n:ℝ)⁻¹
  rw [←div_eq_mul_inv]
  exact (div_le_div_iff₀ np tp).mpr (by
    have ht' : (t n:ℝ)*(a n:ℝ)≤(C:ℝ)*n := by exact_mod_cast hc
    linarith only [ht'])

private theorem ratio_le_const (a t : ℕ→ℕ)
    (A : Tendsto (fun n : ℕ => (a n:ℝ)/(n:ℝ)) atTop (𝓝 0)) (C : ℕ)
    (hC : ∀ᶠ n in atTop, t n≤C*a n) :
    Tendsto (fun n : ℕ => (t n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have T := A.const_mul (C:ℝ)
  simp only [mul_zero] at T
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ T
  filter_upwards [hC] with n h
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

private theorem k_rate : Tendsto (fun k : ℕ => ((k:ℝ)+2)^2*rate 4 k) atTop (𝓝 0) := by
  let D := (4/3:ℝ)*Real.exp 16
  let t (k : ℕ) : ℝ := (k:ℝ)+2
  have T : Tendsto t atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop a] with k hk
    dsimp [t]
    linarith
  have E (k : ℕ) : D*(1/2:ℝ)^(2*k+2) = (4*D)*Real.exp (-Real.log 4*t k) := by
    have eq : Real.exp (-Real.log 4*t k)=(1/4:ℝ)^(k+2) := by
      rw [show -Real.log 4*t k=(k+2:ℕ)*(-Real.log 4) from by dsimp [t]; push_cast; ring,
        Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<4)]
      norm_num
    rw [eq,show (1/4:ℝ)=(1/2:ℝ)^2 by norm_num,←pow_mul,
        show 2*(k+2)=2*k+2+2 by omega,pow_add]
    ring
  have F := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (Real.log 4)
    (Real.log_pos (by norm_num))).comp T).const_mul (4*D)
  simp only [mul_zero] at F
  have G : Tendsto (fun k => D*(1/2:ℝ)^(2*k+2)) atTop (𝓝 0) := by
    have g := tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)
    have J := (g.mul g).const_mul (D*(1/2:ℝ)^2)
    simp only [mul_zero] at J
    convert J using 1
    ext k
    rw [show 2*k+2=k+k+2 by omega,pow_add,pow_add]
    ring
  have E' : Tendsto (fun k => t k^2*(D*(1/2:ℝ)^(2*k+2))) atTop (𝓝 0) := by
    convert F using 1
    ext k
    rw [E]
    change t k^2*(4*D*Real.exp (-Real.log 4*t k)) =
      4*D*(t k^(2:ℝ)*Real.exp (-Real.log 4*t k))
    rw [Real.rpow_two]
    ring
  have J := (Real.continuous_exp.continuousAt.tendsto.comp G).mul E'
  simp only [mul_zero] at J
  convert J using 1
  ext k
  unfold rate t D
  simp only [Function.comp_apply]
  norm_num [show (4:ℝ)*4=16 by norm_num]
  ring

set_option maxRecDepth 1600 in
set_option maxHeartbeats 4300000 in
theorem exists_geometry {h : K[X]} {c : ℝ} (cp : 0<c) (z : ℕ→ℕ)
    (zg : Tendsto z atTop atTop)
    (subz : Tendsto (fun n : ℕ => (z n:ℝ)/(n:ℝ)) atTop (𝓝 0)) :
    ∃ u k b y R l H, Geometry h c z u k b y R l H := by
  obtain ⟨k,kg,small⟩ := Part52SlowGeometry.choices (q:=qK K) Fintype.one_lt_card z subz
  obtain ⟨C,hC⟩ := exists_nat_gt (1/c)
  have C1 : 1≤C := by
    by_contra! a
    rw [show C=0 by omega,Nat.cast_zero] at hC
    exact (not_lt_of_ge (by positivity : (0:ℝ)≤1/c)) hC
  have CC : (1:ℝ)≤c*C := by
    have := (div_lt_iff₀ cp).mp hC
    linarith
  let t (n : ℕ) := k n+2
  let u (n : ℕ) := n/(t n)^2
  let R (n : ℕ) := 4*t n*z n
  let l (n : ℕ) := 2*(4*t n*u n+R n)
  let H (n : ℕ) := h.natDegree+R n
  let M (n : ℕ) := bvMargin (qK K) n
  let L (n : ℕ) := l n+H n+M n+n.sqrt+1
  let b (n : ℕ) := (n-C*L n)/3
  let y (n : ℕ) := n/2-L n
  have tg : Tendsto t atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [kg.eventually_ge_atTop a] with n hn
    dsimp [t]
    omega
  have loc : ∀ᶠ n in atTop,
      t n*L n≤25*n ∧ z n≤u n ∧ n≤2*(t n)^2*u n ∧ 2*(R n+M n)≤u n := by
    filter_upwards [small,tg.eventually_ge_atTop (max 20 h.natDegree)] with n s T
    obtain ⟨Z,S,B⟩ := s
    change (t n)^4*(z n+1)≤n at Z
    change (t n)^3*(n.sqrt+1)≤n at S
    change (t n)^3*(M n+1)≤n at B
    have t2 : 0<(t n)^2 := by dsimp [t]; positivity
    have t20 : 20≤t n := (le_max_left _ _).trans T
    have ht : h.natDegree≤t n := (le_max_right _ _).trans T
    have powm {a b : ℕ} (hab : a≤b) : (t n)^a≤(t n)^b :=
      Nat.pow_le_pow_right (by omega) hab
    have t3 : (t n)^3≤n :=
      (Nat.le_mul_of_pos_right _ (by omega : 0<n.sqrt+1)).trans S
    have t2n := (powm (by decide : 2≤3)).trans t3
    have zu : z n≤u n := by
      apply (Nat.le_div_iff_mul_le t2).mpr
      exact ((Nat.mul_le_mul (Nat.le_succ _) (powm (by decide : 2≤4))).trans
        (by simpa only [mul_comm] using Z))
    have up : 1≤u n := (Nat.le_div_iff_mul_le t2).mpr (by simpa using t2n)
    have low : n≤2*(t n)^2*u n := by
      have D := (Nat.lt_mul_div_succ n t2).le
      change n≤(t n)^2*(u n+1) at D
      exact D.trans ((Nat.mul_le_mul_left ((t n)^2) (show u n+1≤2*u n by omega)).trans_eq (by ring))
    have U : (t n)^2*u n≤n := Nat.mul_div_le _ _
    have Z₂ : (t n)^2*z n≤n :=
      (Nat.mul_le_mul (powm (by decide : 2≤4)) (Nat.le_succ _)).trans Z
    have R₃ : (t n)^3*R n≤4*n := by
      have A : (t n)^4*z n≤n := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans Z
      exact (show (t n)^3*R n=4*((t n)^4*z n) by dsimp [R]; ring).le.trans
        (Nat.mul_le_mul_left 4 A)
    have M₃ : (t n)^3*M n≤n := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans B
    have X : t n*(R n+M n)≤10*u n := by
      apply Nat.le_of_mul_le_mul_left (c:=(t n)^2) _ t2
      calc
        _ = (t n)^3*R n+(t n)^3*M n := by ring
        _ ≤ 5*n := by omega
        _ ≤ _ := (Nat.mul_le_mul_left 5 low).trans_eq (by ring)
    have Y : 2*(R n+M n)≤u n := by
      have e := (Nat.mul_le_mul_right (R n+M n) t20).trans X
      omega
    have hpart : t n*h.natDegree≤n :=
      (Nat.mul_le_mul_left _ ht).trans (by simpa only [pow_two] using t2n)
    have SQ : t n*(n.sqrt+1)≤n :=
      (Nat.mul_le_mul_right _ (by simpa only [pow_one] using powm (by decide : 1≤3))).trans S
    have MB : t n*M n≤n :=
      (Nat.mul_le_mul_right _ (by simpa only [pow_one] using powm (by decide : 1≤3))).trans M₃
    have RR : t n*R n=4*((t n)^2*z n) := by dsimp [R]; ring
    have LL : t n*l n=8*((t n)^2*u n)+2*(t n*R n) := by dsimp [l]; ring
    have eq : t n*L n=t n*l n+(t n*h.natDegree+t n*R n)+t n*M n+t n*(n.sqrt+1) := by dsimp [L,H]; ring
    exact ⟨by omega,zu,low,Y⟩
  have Ln := ratio_zero L t tg 25 (loc.mono fun _ e => e.1)
  have Lcap : ∀ᶠ n in atTop, 1000*(C+1)*L n≤n := by
    let J := 1000*(C+1)
    have jp : (0:ℝ)<J := by dsimp [J]; positivity
    filter_upwards [(tendsto_order.mp Ln).2 (1/(J:ℝ)) (by positivity),eventually_ge_atTop (1:ℕ)] with n z nn
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have U := (div_lt_div_iff₀ np jp).mp z
    exact_mod_cast (show (J:ℝ)*(L n:ℝ)≤n by linarith only [U])
  have simple : ∀ᶠ n in atTop,
      max 2 (h.natDegree+1)≤z n ∧ z n≤u n ∧ u n+1≤b n ∧ b n≤y n ∧
      n < 3*(y n+1) ∧ n < 4*b n ∧ 3*b n≤n ∧ 2*y n<n ∧ b n+y n≤n ∧
      inDegree (u n) (k n)+inDegree (z n) (k n)≤n-y n ∧ 6*R n≤b n ∧
      h.natDegree < b n ∧ l n < b n ∧ y n+l n+M n+H n≤n/2 ∧
      200*l n≤n ∧ 3*n≤500*b n ∧ 1000*M n≤n ∧ n.sqrt≤n-3*b n ∧
      C*L n≤n-3*b n ∧ n/2-y n≤L n ∧ n-3*b n+1≤(C+3)*L n := by
    filter_upwards [Lcap,loc,zg.eventually_ge_atTop (max 2 (h.natDegree+1))] with n hc ⟨_,zu,_,_⟩ hz
    have pos : 1≤L n := by dsimp [L]; omega
    have CL : 1000*(C*L n)+1000*L n≤n := by
      calc
        _ = 1000*(C*L n+1*L n) := by
          simpa only [one_mul] using (Nat.mul_add 1000 (C*L n) (L n)).symm
        _ = 1000*(C+1)*L n := by rw [←Nat.add_mul,Nat.mul_assoc]
        _ ≤ _ := hc
    have C' : L n≤C*L n := by
      simpa only [one_mul] using Nat.mul_le_mul_right (L n) C1
    have iu : u n≤4*t n*u n := by
      simpa only [one_mul] using Nat.mul_le_mul_right (u n) (show 1≤4*t n by dsimp [t]; omega)
    have IN : inDegree (u n) (k n)+inDegree (z n) (k n)≤l n := by
      dsimp [inDegree,l,R,t]
      omega
    have bw : 3*b n + C*L n≤n ∧ n < 3*b n+C*L n+3 := by dsimp [b]; omega
    have Y : y n+L n=n/2 := by dsimp [y]; omega
    have LZ : l n+H n+M n+n.sqrt+1=L n := rfl
    have Hd : H n=h.natDegree+R n := rfl
    have Ld : l n=2*(4*t n*u n+R n) := rfl
    have rest : n-3*b n+1≤(C+3)*L n := by
      rw [Nat.add_mul]
      omega
    exact ⟨hz,zu,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
      by omega,by omega,rest⟩
  refine ⟨u,k,b,y,R,l,H,⟨kg,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · apply tendsto_atTop.mpr
    intro x
    filter_upwards [simple,eventually_ge_atTop (4*x)] with n s N
    have := s.2.2.2.2.2.1
    omega
  · apply ratio_le_const L _ Ln 1
    exact Eventually.of_forall fun n => by
      simp only [one_mul]
      change l n≤L n
      dsimp [L]
      omega
  · exact ratio_le_const L _ Ln 1 (simple.mono fun _ s => by simpa only [one_mul] using s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · exact ratio_le_const L _ Ln (C+3) (simple.mono fun _ s => s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  · have D := ((k_rate.comp kg).const_mul 2)
    simp only [mul_zero] at D
    have r0 (k : ℕ) : 0≤rate 4 k := by unfold rate; positivity
    apply squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity) (r0 (k n))) _ D
    filter_upwards [loc,zg.eventually_ge_atTop 1] with n ⟨_,zu,low,_⟩ zn
    have up : (0:ℝ)<u n := by exact_mod_cast (show 0<u n by omega)
    have J : (n:ℝ)≤2*((k n:ℝ)+2)^2*(u n:ℝ) := by
      dsimp only [t] at low
      exact_mod_cast low
    simpa only [Function.comp_apply,mul_assoc] using mul_le_mul_of_nonneg_right ((div_le_iff₀ up).mpr J) (r0 _)
  · filter_upwards [simple] with n s
    obtain ⟨hz,zu,ub,by',n3,n4,b3,y2,fit,size,room,_⟩ := s
    exact ⟨hz,zu,ub,by',n3,n4,b3,y2,fit,by
      have zp : 0<z n := by omega
      dsimp [R,t]
      positivity,le_rfl,size,room⟩
  · filter_upwards [simple] with n s
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hb,lb,yH,lN,bN,mN,_⟩ := s
    exact ⟨le_rfl,le_rfl,hb,lb,yH,lN,bN,mN⟩
  · filter_upwards [simple,loc] with n s A
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sg,cl,_,_⟩ := s
    have m : R n+M n≤L n := by dsimp [L,H]; omega
    have mc : (R n+M n:ℕ) ≤ C*L n := m.trans (by
      simpa only [one_mul] using Nat.mul_le_mul_right (L n) C1)
    have L' : (R n+M n:ℕ)≤L n := m
    have Lz : ((L n:ℕ):ℝ)≤(c*C)*(L n:ℝ) :=
      by simpa only [one_mul] using mul_le_mul_of_nonneg_right CC (Nat.cast_nonneg (L n))
    have cl' : (C:ℝ)*(L n:ℝ)≤(n-3*b n:ℕ) := by exact_mod_cast cl
    exact ⟨sg,A.2.2.2.trans (Nat.le_succ _),
      (by exact_mod_cast L' : ((R n+M n:ℕ):ℝ)≤L n).trans
        (Lz.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left cl' cp.le))⟩

end SuperPolyChar2.Part52ScheduleGeometry
#print axioms SuperPolyChar2.Part52ScheduleGeometry.exists_geometry

