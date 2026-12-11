import SuperPolyChar2.Part53FiniteGaussBinary

/-! # Repeated principal primes cannot occur at primitive additive frequencies -/
namespace SuperPolyChar2.Part53PrincipalGauss
open Polynomial Finset Part53FiniteGaussBinary
open scoped Classical
noncomputable section
abbrev F := ZMod 2

private theorem coprime_add_supported {m d a : F[X]} (hm : m≠0)
    (support : ∀ p : F[X], Irreducible p → p∣m → p∣d) :
    IsCoprime (a+d) m ↔ IsCoprime a m := by
  constructor
  · intro h
    apply isCoprime_of_irreducible_dvd (fun z => hm z.2)
    intro p hp ha hpd
    apply (hp.coprime_iff_not_dvd.mp (h.symm.of_isCoprime_of_dvd_left hpd))
    exact dvd_add ha (support p hp hpd)
  · intro h
    apply isCoprime_of_irreducible_dvd (fun z => hm z.2)
    intro p hp had hpd
    apply (hp.coprime_iff_not_dvd.mp (h.symm.of_isCoprime_of_dvd_left hpd))
    have E : (a+d)-d=a := by ring
    rw [←E]
    exact dvd_sub had (support p hp hpd)

private theorem units_translate {m d : F[X]} (hm : m.Monic)
    (support : ∀ p : F[X], Irreducible p → p∣m → p∣d) (x : AdjoinRoot m) :
    IsUnit (x+AdjoinRoot.mk m d) ↔ IsUnit x := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [←map_add,Part46l4.unit_mk_iff,Part46l4.unit_mk_iff]
  exact coprime_add_supported hm.ne_zero support

def principalTransform {m : F[X]} [Fintype (AdjoinRoot m)] (a : AdjoinRoot m) : ℝ :=
  ∑ x, if IsUnit x then phase (a*x) else 0

/-- If the modulus contains a square prime factor, its principal
Ramanujan coefficient is exactly zero at every unit additive
frequency. Proof uses a translate supported on all prime factors. -/
theorem vanish_of_square_divisor {m : F[X]} [Fintype (AdjoinRoot m)] (hm : m.Monic)
    {p : F[X]} (hp : Irreducible p) (sq : p^2∣m) {a : AdjoinRoot m} (au : IsUnit a) :
    principalTransform a=0 := by
  classical
  obtain ⟨v,hv⟩ := sq
  let d := p*v
  have md : m=p*d := by rw [hv]; dsimp [d]; ring
  have dn : d≠0 := fun z => hm.ne_zero (by rw [md,z,mul_zero])
  have dm : ¬m∣d := by
    intro dv
    have deg := natDegree_le_of_dvd dv dn
    rw [md,natDegree_mul hp.ne_zero dn] at deg
    have pp := hp.natDegree_pos
    omega
  have dn' : AdjoinRoot.mk m d≠0 := fun z=>dm (AdjoinRoot.mk_eq_zero.mp z)
  have non : a*AdjoinRoot.mk m d≠0 := by
    intro eq
    exact dn' (au.mul_left_cancel (eq.trans (mul_zero a).symm))
  have dpos : 0 < m.natDegree := by
    rw [md,natDegree_mul hp.ne_zero dn]
    have pp := hp.natDegree_pos
    omega
  obtain ⟨z,zs⟩ := phase_detect hm dpos _ non
  obtain ⟨Z,rfl⟩ := AdjoinRoot.mk_surjective z
  let t := AdjoinRoot.mk m (d*Z)
  have ts : phase (a*t)= -1 := by
    dsimp only [t]; rw [map_mul]; convert zs using 2; ring
  have us (x : AdjoinRoot m) : IsUnit (x+t) ↔ IsUnit x := by
    apply units_translate hm _ x
    intro r ri rd
    rw [md] at rd
    rcases ri.prime.dvd_mul.mp rd with h|h
    · exact (h.trans (dvd_mul_right p v)).trans (dvd_mul_right d Z)
    · exact h.trans (dvd_mul_right d Z)
  let f (x : AdjoinRoot m) := if IsUnit x then phase (a*x) else 0
  have shift (x : AdjoinRoot m) : f (x+t) = -(f x) := by
    dsimp [f]
    by_cases H : IsUnit x
    · rw [ite_eq_left ((us x).mpr H),ite_eq_left H,mul_add,phase_add hm,ts,mul_neg,mul_one]
    · rw [ite_eq_right H,ite_eq_right (fun v => H ((us x).mp v)),neg_zero]
  have E : (∑ x,f (x+t))=∑ x,f x := Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)
  simp only [shift,sum_neg_distrib] at E
  change (∑ x,f x)=0
  linarith only [E]

/-- The principal residue sum at one irreducible factor is -1 at
every nonzero additive frequency. -/
theorem prime_principal {m : F[X]} [Fact (Irreducible m)] [Fintype (AdjoinRoot m)]
    (hm : m.Monic) {a : AdjoinRoot m} (an : a≠0) :
    principalTransform a = -1 := by
  classical
  have mp := (Fact.out : Irreducible m).natDegree_pos
  obtain ⟨t,ht⟩ := phase_detect hm mp a an
  have shift (x : AdjoinRoot m) : phase (a*(x+t))= -(phase (a*x)) := by
    rw [mul_add,phase_add hm,mul_comm a t,ht,mul_neg,mul_one]
  have E : (∑ x : AdjoinRoot m,phase (a*(x+t))) = ∑ x : AdjoinRoot m,phase (a*x) :=
    Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)
  simp only [shift,sum_neg_distrib] at E
  have allzero : (∑ x : AdjoinRoot m,phase (a*x))=0 := by linarith only [E]
  have f₀ : phase (a*0)=1 := by rw [mul_zero,phase_zero hm]
  have spl := sum_erase_add (univ : Finset (AdjoinRoot m)) (fun x => phase (a*x)) (mem_univ 0)
  rw [allzero,f₀] at spl
  unfold principalTransform
  simp only [isUnit_iff_ne_zero,←sum_filter]
  rw [show (univ.filter fun z : AdjoinRoot m => z≠0) = univ.erase 0 by ext x; simp]
  linarith only [spl]

/-- If an imprimitive character's unit values already descend to
m/p at a repeated prime p, every primitive additive coefficient is
zero. This includes nonprincipal characters at the other factors. -/
theorem vanished_lift {m : F[X]} [Fintype (AdjoinRoot m)] (hm : m.Monic)
    {p v : F[X]} (hp : Irreducible p) (hv : m=p^2*v)
    (chi : Part47c.PolynomialCharacter m)
    (lift : ∀ x y : F[X], IsCoprime x m → IsCoprime y m →
      (p*v)∣x-y → chi.value x=chi.value y)
    {a : AdjoinRoot m} (au : IsUnit a) :
    Part53FiniteGaussSupport.transform (Part53FiniteGaussSupport.residueCharacter chi)
      (fun x => (phase x:ℂ)) a=0 := by
  classical
  let d := p*v
  have md : m=p*d := by rw [hv]; dsimp [d]; ring
  have dn : d≠0 := fun z => hm.ne_zero (by rw [md,z,mul_zero])
  have dm : ¬m∣d := by
    intro dv
    have deg := natDegree_le_of_dvd dv dn
    rw [md,natDegree_mul hp.ne_zero dn] at deg
    have pp := hp.natDegree_pos
    omega
  have dn' : AdjoinRoot.mk m d≠0 := fun z=>dm (AdjoinRoot.mk_eq_zero.mp z)
  have non : a*AdjoinRoot.mk m d≠0 := by
    intro eq
    exact dn' (au.mul_left_cancel (eq.trans (mul_zero a).symm))
  have dpos : 0 < m.natDegree := by
    rw [md,natDegree_mul hp.ne_zero dn]
    have pp := hp.natDegree_pos
    omega
  obtain ⟨z,zs⟩ := phase_detect hm dpos _ non
  obtain ⟨Z,rfl⟩ := AdjoinRoot.mk_surjective z
  let t := AdjoinRoot.mk m (d*Z)
  have ts : phase (a*t)= -1 := by
    dsimp only [t]; rw [map_mul]; convert zs using 2; ring
  have supp (r : F[X]) (ri : Irreducible r) (rd : r∣m) : r∣d*Z := by
    rw [md] at rd
    rcases ri.prime.dvd_mul.mp rd with h|h
    · exact (h.trans (dvd_mul_right p v)).trans (dvd_mul_right d Z)
    · exact h.trans (dvd_mul_right d Z)
  let c := Part53FiniteGaussSupport.residueCharacter chi
  have ct (x : AdjoinRoot m) : c (x+t)=c x := by
    obtain ⟨x,rfl⟩ := AdjoinRoot.mk_surjective x
    have H := coprime_add_supported hm.ne_zero (a:=x) supp
    change Part53FiniteGaussSupport.val chi (AdjoinRoot.mk m x+t) =
      Part53FiniteGaussSupport.val chi (AdjoinRoot.mk m x)
    have et : AdjoinRoot.mk m x + t=AdjoinRoot.mk m (x+d*Z) := by simp [t]
    rw [et,Part53FiniteGaussSupport.val_mk,Part53FiniteGaussSupport.val_mk]
    by_cases hc : IsCoprime x m
    · apply lift _ _ (H.mpr hc) hc
      exact ⟨Z,by dsimp [d]; ring⟩
    · have hnot : ¬IsCoprime (x+d*Z) m := fun h => hc (H.mp h)
      have xz : chi.value x=0 := norm_eq_zero.mp (by rw [chi.norm_eq,ite_eq_right hc])
      have yz : chi.value (x+d*Z)=0 := norm_eq_zero.mp (by rw [chi.norm_eq,ite_eq_right hnot])
      rw [xz,yz]
  let f (x : AdjoinRoot m) : ℂ := c x*(phase (a*x):ℂ)
  have shift (x : AdjoinRoot m) : f (x+t)= -(f x) := by
    dsimp only [f]
    rw [ct,mul_add,phase_add hm,ts,mul_neg,mul_one,Complex.ofReal_neg,mul_neg]
  have E : (∑ x,f (x+t))=∑ x,f x := Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)
  simp only [shift,sum_neg_distrib] at E
  change (∑ x,f x)=0
  linear_combination (-(1/2:ℂ))*E

end
end SuperPolyChar2.Part53PrincipalGauss
#print axioms SuperPolyChar2.Part53PrincipalGauss.vanish_of_square_divisor
#print axioms SuperPolyChar2.Part53PrincipalGauss.prime_principal
#print axioms SuperPolyChar2.Part53PrincipalGauss.vanished_lift
