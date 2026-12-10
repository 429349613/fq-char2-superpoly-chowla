import SuperPolyChar2.Part42dBandwidthBudgets
import SuperPolyChar2.Part42fParityRadius

/-! # Exponential compression of the one- and two-axis coefficient estimates -/
namespace SuperPolyChar2.Part42m
open Real

/-- The determinant-free divisor bound stays uniformly bounded on the wide
band; all bounds remain valid for the two admissible input parities. -/
theorem divisor_budget_le {r B n T : ℕ} (hr : r≤n) (hband : n≤20*B)
    (hT : B≤T) (ht : 0<T) : (r+3*B+n)/2/T ≤ 50 := by
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul ht]
  omega

/-- The actual prime-count, degree, bin and rare-square factors in the
spectral estimates leave a uniform exponential margin. -/
theorem bandwidth_errors {A B d T r : ℕ} (ha : 2*d-A≤r) (hT : B≤T)
    (hgap : (2*d-A)+2*(2*T-d)+100*r≤B) {P C D : ℝ} (hP0 : 0≤P)
    (hP : P≤(2:ℝ)^T) (hC : 0≤C) (hD : 0≤D) :
    let Q := (2:ℝ)^T
    let L := (2:ℝ)^B
    let M₁ := ((2:ℝ)^(2*d)/(2:ℝ)^A)*((2:ℝ)^(2*T-d))
    let M₂ := ((2:ℝ)^(2*d)/(2:ℝ)^A)*((2:ℝ)^(2*T-d))^2
    let E := (2:ℝ)^(-(48:ℝ)*r)
    M₂/Q^2*(P^2/L+P*D) ≤ (1+D)*E ∧
      M₁/Q*(P/L+C*(2:ℝ)^(-(1-(1/8:ℝ))*(B:ℝ))*P+D) ≤ (1+C+D)*E := by
  intro Q L M₁ M₂ E
  let a := 2*d-A
  let g := 2*T-d
  have hd : (2:ℝ)^(2*d)/(2:ℝ)^A ≤ 2^a := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [←pow_add]
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
    dsimp [a]; omega
  have m₁ : M₁ ≤ (2:ℝ)^(a+g) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right hd (by positivity)
  have m₂ : M₂ ≤ (2:ℝ)^(a+2*g) := by
    rw [pow_add,Nat.mul_comm 2 g,pow_mul]
    exact mul_le_mul_of_nonneg_right hd (by positivity)
  have hg : a+2*g+100*r≤B := hgap
  have har : a≤r := ha
  have hlq : L≤Q := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hT
  have lpos : 0<L := by dsimp [L];positivity
  have qpos : 0<Q := by dsimp [Q];positivity
  have epos : 0≤E := by dsimp [E];positivity
  have hmul : (2:ℝ)^(a+2*g)≤E*L := by
    dsimp [E,L]
    rw [←Real.rpow_natCast,←Real.rpow_natCast (2:ℝ) B,←Real.rpow_add (by norm_num : (0:ℝ)<2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hh : (a:ℝ)+2*g+48*r≤(B:ℝ) := by exact_mod_cast (show a+2*g+48*r≤B by omega)
    push_cast
    linarith
  have m₂L : M₂/L≤E := (div_le_iff₀ lpos).mpr (m₂.trans hmul)
  have m₂Q : M₂/Q≤E := (div_le_iff₀ qpos).mpr ((m₂.trans hmul).trans (mul_le_mul_of_nonneg_left hlq epos))
  have m₁raw : M₁ ≤ (2:ℝ)^(a+2*g) := m₁.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have m₁L : M₁/L≤E := (div_le_iff₀ lpos).mpr (m₁raw.trans hmul)
  have m₁Q : M₁/Q≤E := (div_le_iff₀ qpos).mpr ((m₁raw.trans hmul).trans (mul_le_mul_of_nonneg_left hlq epos))
  let V := (2:ℝ)^(-(1-(1/8:ℝ))*(B:ℝ))
  have vpos : 0≤V := by dsimp [V];positivity
  have hv : M₁*V≤E := by
    refine (mul_le_mul_of_nonneg_right m₁ vpos).trans ?_
    dsimp [V,E]
    rw [←Real.rpow_natCast (2:ℝ) (a+g),←Real.rpow_add (by norm_num : (0:ℝ)<2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hc : (a:ℝ)+2*g+100*r≤(B:ℝ) := by exact_mod_cast hg
    have hr : (a:ℝ)≤(r:ℝ) := by exact_mod_cast har
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) B]
  let p := P/Q
  have hp0 : 0≤p := div_nonneg hP0 qpos.le
  have hp1 : p≤1 := (div_le_one qpos).mpr hP
  have hp2 : p^2≤1 := by nlinarith [mul_le_mul_of_nonneg_left hp1 hp0]
  have hs (x : ℝ) (hx : x≤E) : x*p≤E := (mul_le_mul_of_nonneg_right hx hp0).trans (by simpa using mul_le_mul_of_nonneg_left hp1 epos)
  have h₂ : (M₂/L)*p^2≤E := (mul_le_mul_of_nonneg_right m₂L (sq_nonneg _)).trans (by simpa using mul_le_mul_of_nonneg_left hp2 epos)
  constructor
  · calc M₂/Q^2*(P^2/L+P*D) = (M₂/L)*p^2+D*((M₂/Q)*p) := by dsimp [p];field_simp
         _ ≤ E+D*E := add_le_add h₂ (mul_le_mul_of_nonneg_left (hs _ m₂Q) hD)
         _ = _ := by ring
  · change M₁/Q*(P/L+C*V*P+D) ≤ _
    calc M₁/Q*(P/L+C*V*P+D) = (M₁/L)*p+C*((M₁*V)*p)+D*(M₁/Q) := by dsimp [p];field_simp
         _ ≤ E+C*E+D*E := add_le_add (add_le_add (hs _ m₁L) (mul_le_mul_of_nonneg_left (hs _ hv) hC))
           (mul_le_mul_of_nonneg_left m₁Q hD)
         _ = _ := by ring

/-- A fixed rational interior band gives an explicit common exponential rate
in n for the two moment estimates, uniformly in the required axis parity. -/
theorem wide_degree_decay {S n A B : ℕ} (p : ℕ) (hS : 40000≤S) (hn : 2*S≤n)
    (hfrac : 2000*n≤S*(n-4*B)) (hlo : n≤A+B+1) (hhi : A+B≤n) (hw : n≤20*B) :
    let r := Part42f.parityRadius S n p
    let d := (A+r)/2
    let T := max ((A+3)/4) (B+160*r)
    let Q := (2:ℝ)^T
    let L := (2:ℝ)^B
    let D : ℝ := ((r+3*B+n)/2/T:ℕ)
    let M₁ := ((2:ℝ)^(2*d)/(2:ℝ)^A)*((2:ℝ)^(2*T-d))
    let M₂ := ((2:ℝ)^(2*d)/(2:ℝ)^A)*((2:ℝ)^(2*T-d))^2
    let E := (2:ℝ)^(-(24/(S:ℝ))*(n:ℝ))
    ∀ {P C : ℝ}, 0≤P → P≤Q → 0≤C →
      M₂/Q^2*(P^2/L+P*D) ≤ 51*E ∧
      M₁/Q*(P/L+C*(2:ℝ)^(-(1-(1/8:ℝ))*(B:ℝ))*P+D) ≤ (51+C)*E := by
  intro r d T Q L D M₁ M₂ E P C hp₀ hp hc
  obtain ⟨hr,_,hrlin,hrsmall,hband⟩ := Part42f.radius_spec p hS hn hfrac
  change 1≤r at hr
  change n≤2*S*r at hrlin
  change 20000*r≤n at hrsmall
  change 4*B+1000*r≤n at hband
  have hpar : 2*d≤A+r ∧ A+r≤2*d+1 := by dsimp [d];omega
  have hsplit : d+(A-d)=A := by omega
  have hh := Part42d.wide_band_budget hr hrsmall hlo hhi hband hw hpar hsplit (R:=0) (by omega)
  have hgap : (2*d-A)+2*(2*T-d)+100*r≤B := hh.2.2.2.2
  have hT : B≤T := (by omega : B≤B+160*r).trans (Nat.le_max_right ..)
  have hpos : 0<T := by have := Nat.le_max_right ((A+3)/4) (B+160*r);dsimp [T];omega
  have hD : D≤50 := by dsimp only [D];exact_mod_cast divisor_budget_le (by omega : r≤n) hw hT hpos
  have he := bandwidth_errors (by omega : 2*d-A≤r) hT hgap hp₀ hp hc (by dsimp [D];positivity : 0≤D)
  have hSc : 0<(S:ℝ) := by exact_mod_cast (by omega : 0<S)
  have hrc : (n:ℝ)≤2*(S:ℝ)*(r:ℝ) := by exact_mod_cast hrlin
  have hrate : (2:ℝ)^(-(48:ℝ)*r)≤E := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hrec : (24/(S:ℝ))*(n:ℝ)≤48*r := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hSc).mpr
      nlinarith only [hrc]
    linarith only [hrec]
  exact ⟨he.1.trans (mul_le_mul (by linarith) hrate (by positivity) (by norm_num)),
    he.2.trans (mul_le_mul (by linarith) hrate (by positivity) (by linarith))⟩

/-- Convert a real quarter-band margin into the fixed denominator used by
the integer witness schedule. -/
theorem interior_band {ε : ℝ} (he : 0<ε) : ∃ S : ℕ, 40000≤S ∧
    ∀ {n B : ℕ}, (B:ℝ)≤(1/4-ε)*(n:ℝ) → 2000*n ≤ S*(n-4*B) := by
  obtain ⟨J,hJ⟩ := exists_nat_ge (500/ε)
  let S := max 40000 J
  refine ⟨S,Nat.le_max_left ..,?_⟩
  intro n B hb
  have hS : 500/ε≤(S:ℝ) := hJ.trans (by exact_mod_cast (Nat.le_max_right 40000 J))
  have hJ' : (500:ℝ)≤(S:ℝ)*ε := (div_le_iff₀ he).mp hS
  have hn : 0≤(n:ℝ) := Nat.cast_nonneg _
  have hnB : 4*(B:ℝ)≤(n:ℝ) := by nlinarith [mul_nonneg he.le hn]
  have hsub : 4*B≤n := by exact_mod_cast hnB
  have hε : 4*ε*(n:ℝ)≤(n:ℝ)-4*(B:ℝ) := by nlinarith only [hb]
  have h₁ := mul_le_mul_of_nonneg_left hε (show (0:ℝ)≤S by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hJ' hn
  have hout : (2000:ℝ)*n≤(S:ℝ)*((n:ℝ)-4*(B:ℝ)) := by nlinarith only [h₁,h₂]
  exact_mod_cast (show (2000:ℝ)*n≤(S:ℝ)*((n-4*B:ℕ):ℝ) by simpa [Nat.cast_sub hsub] using hout)

end SuperPolyChar2.Part42m
