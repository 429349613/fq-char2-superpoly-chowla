import SuperPolyChar2.Part42mNumericalBandwidth

/-! # Wide-band error bounds with a general field-size base -/
namespace SuperPolyChar2.Part44m
open Real

/-- The actual prime-count, degree, bin and rare-square factors in the
spectral estimates leave a uniform exponential margin. -/
theorem bandwidth_errors {q : ℝ} (hq : 1≤q) {A B d T r : ℕ} (ha : 2*d-A≤r) (hT : B≤T)
    (hgap : (2*d-A)+2*(2*T-d)+100*r≤B) {P C D : ℝ} (hP0 : 0≤P)
    (hP : P≤q^T) (hC : 0≤C) (hD : 0≤D) :
    let Q := q^T
    let L := q^B
    let M₁ := (q^(2*d)/q^A)*(q^(2*T-d))
    let M₂ := (q^(2*d)/q^A)*(q^(2*T-d))^2
    let E := q^(-(48:ℝ)*r)
    M₂/Q^2*(P^2/L+P*D) ≤ (1+D)*E ∧
      M₁/Q*(P/L+C*q^(-(1-(1/8:ℝ))*(B:ℝ))*P+D) ≤ (1+C+D)*E := by
  have hqpos : 0<q := zero_lt_one.trans_le hq
  intro Q L M₁ M₂ E
  let a := 2*d-A
  let g := 2*T-d
  have hd : q^(2*d)/q^A ≤ q^a := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [←pow_add]
    apply pow_le_pow_right₀ hq
    dsimp [a]; omega
  have m₁ : M₁ ≤ q^(a+g) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right hd (by positivity)
  have m₂ : M₂ ≤ q^(a+2*g) := by
    rw [pow_add,Nat.mul_comm 2 g,pow_mul]
    exact mul_le_mul_of_nonneg_right hd (by positivity)
  have hg : a+2*g+100*r≤B := hgap
  have har : a≤r := ha
  have hlq : L≤Q := pow_le_pow_right₀ hq hT
  have lpos : 0<L := by dsimp [L];positivity
  have qpos : 0<Q := by dsimp [Q];positivity
  have epos : 0≤E := by dsimp [E];positivity
  have hmul : q^(a+2*g)≤E*L := by
    dsimp [E,L]
    rw [←Real.rpow_natCast,←Real.rpow_natCast q B,←Real.rpow_add hqpos]
    apply Real.rpow_le_rpow_of_exponent_le hq
    have hh : (a:ℝ)+2*g+48*r≤(B:ℝ) := by exact_mod_cast (show a+2*g+48*r≤B by omega)
    push_cast
    linarith
  have m₂L : M₂/L≤E := (div_le_iff₀ lpos).mpr (m₂.trans hmul)
  have m₂Q : M₂/Q≤E := (div_le_iff₀ qpos).mpr ((m₂.trans hmul).trans (mul_le_mul_of_nonneg_left hlq epos))
  have m₁raw : M₁ ≤ q^(a+2*g) := m₁.trans (pow_le_pow_right₀ hq (by omega))
  have m₁L : M₁/L≤E := (div_le_iff₀ lpos).mpr (m₁raw.trans hmul)
  have m₁Q : M₁/Q≤E := (div_le_iff₀ qpos).mpr ((m₁raw.trans hmul).trans (mul_le_mul_of_nonneg_left hlq epos))
  let V := q^(-(1-(1/8:ℝ))*(B:ℝ))
  have vpos : 0≤V := by dsimp [V];positivity
  have hv : M₁*V≤E := by
    refine (mul_le_mul_of_nonneg_right m₁ vpos).trans ?_
    dsimp [V,E]
    rw [←Real.rpow_natCast q (a+g),←Real.rpow_add hqpos]
    apply Real.rpow_le_rpow_of_exponent_le hq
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
theorem wide_degree_decay {q : ℝ} (hq : 1≤q) {S n A B : ℕ} (p : ℕ) (hS : 40000≤S) (hn : 2*S≤n)
    (hfrac : 2000*n≤S*(n-4*B)) (hlo : n≤A+B+1) (hhi : A+B≤n) (hw : n≤20*B) :
    let r := Part42f.parityRadius S n p
    let d := (A+r)/2
    let T := max ((A+3)/4) (B+160*r)
    let Q := q^T
    let L := q^B
    let D : ℝ := ((r+3*B+n)/2/T:ℕ)
    let M₁ := (q^(2*d)/q^A)*(q^(2*T-d))
    let M₂ := (q^(2*d)/q^A)*(q^(2*T-d))^2
    let E := q^(-(24/(S:ℝ))*(n:ℝ))
    ∀ {P C : ℝ}, 0≤P → P≤Q → 0≤C →
      M₂/Q^2*(P^2/L+P*D) ≤ 51*E ∧
      M₁/Q*(P/L+C*q^(-(1-(1/8:ℝ))*(B:ℝ))*P+D) ≤ (51+C)*E := by
  have hqpos : 0<q := zero_lt_one.trans_le hq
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
  have hD : D≤50 := by dsimp only [D];exact_mod_cast Part42m.divisor_budget_le (by omega : r≤n) hw hT hpos
  have he := bandwidth_errors hq (by omega : 2*d-A≤r) hT hgap hp₀ hp hc (by dsimp [D];positivity : 0≤D)
  have hSc : 0<(S:ℝ) := by exact_mod_cast (by omega : 0<S)
  have hrc : (n:ℝ)≤2*(S:ℝ)*(r:ℝ) := by exact_mod_cast hrlin
  have hrate : q^(-(48:ℝ)*r)≤E := by
    apply Real.rpow_le_rpow_of_exponent_le hq
    have hrec : (24/(S:ℝ))*(n:ℝ)≤48*r := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hSc).mpr
      nlinarith only [hrc]
    linarith only [hrec]
  exact ⟨he.1.trans (mul_le_mul (by linarith) hrate (by positivity) (by norm_num)),
    he.2.trans (mul_le_mul (by linarith) hrate (by positivity) (by linarith))⟩

end SuperPolyChar2.Part44m
