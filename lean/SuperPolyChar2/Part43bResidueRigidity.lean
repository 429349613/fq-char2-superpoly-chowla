import SuperPolyChar2.Part43aTwinSquarefree
import SuperPolyChar2.Part43bIrreducibleParity

/-! # Modulo-four rigidity of the twin-squarefree residue count -/
namespace SuperPolyChar2.Part43b
open Finset Polynomial Char2Chowla.Part27a1 SuperPolyChar2.Part32a SuperPolyChar2.Part43a
open scoped Classical
local notation "K" => ZMod 2
local notation "A" => Polynomial K
local notation "V" => degreeLT K
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

private theorem monic_binary {p : A} (hp : p≠0) : p.Monic := by
  have hz := leadingCoeff_ne_zero.mpr hp
  have he : ∀ z : K, z=0 ∨ z=1 := by decide
  exact (he p.leadingCoeff).resolve_left hz

private noncomputable def lowOne {m : ℕ} (hm : 0 < m) : V m :=
  ⟨1,by rw [Polynomial.mem_degreeLT,Polynomial.degree_one]; exact_mod_cast hm⟩

private theorem weight_step (D E : A) : residueWeight D (E+1)=residueWeight D E := by
  have h : E+1+1=E := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  simp only [residueWeight,h,and_comm]

theorem two_dvd_residueMass {D : A} (hd : 0<D.natDegree) : (2:ℤ) ∣ residueMass D := by
  classical
  let one := lowOne hd
  let f (x : V D.natDegree) := if x.1.coeff 0 = 0 then residueWeight D x.1 else 0
  have hpt (x : V D.natDegree) : residueWeight D x.1=f x+f (x+one) := by
    dsimp only [f,one,lowOne,Submodule.coe_add]
    simp only [weight_step,coeff_add]
    by_cases h : x.1.coeff 0=0
    · simp [h]
    · have he : ∀ z : K, z=0 ∨ z=1 := by decide
      simp [(he (x.1.coeff 0)).resolve_left h,CharTwo.add_self_eq_zero]
  use ∑ x, f x
  unfold residueMass
  calc _ = ∑ x, (f x+f (x+one)) := Finset.sum_congr rfl (fun x _ => hpt x)
       _ = _ := by
         rw [Finset.sum_add_distrib,show (∑ x, f (x+one))=∑ x,f x from Equiv.sum_comp (Equiv.addRight one) f]
         ring

private theorem weight_mul (P Q x : A) :
    residueWeight (P*Q) x = residueWeight P x * residueWeight Q x := by
  simp only [residueWeight,IsCoprime.mul_right_iff]
  split_ifs <;> simp_all

theorem residueMass_coprime_mul {P Q : A} (hp : P.Monic) (hq : Q.Monic)
    (hc : IsCoprime P Q) : residueMass (P*Q)=residueMass P*residueMass Q := by
  classical
  let D := P*Q
  let R := V P.natDegree × V Q.natDegree
  let split (x : V D.natDegree) : R :=
    (⟨x.1 %ₘ P,modByMonic_mem_degreeLTK hp _⟩,⟨x.1 %ₘ Q,modByMonic_mem_degreeLTK hq _⟩)
  have hi : Function.Injective split := by
    intro x y he
    have hdiv (M u v : A) (h : u%ₘM=v%ₘM) : M ∣ u-v := by
      rw [modByMonic_eq_sub_mul_div,modByMonic_eq_sub_mul_div] at h
      exact ⟨u/ₘM-v/ₘM,by linear_combination h⟩
    have hP := hdiv P x.1 y.1 (congrArg (fun s : R => s.1.1) he)
    have hQ := hdiv Q x.1 y.1 (congrArg (fun s : R => s.2.1) he)
    apply Subtype.ext
    by_contra hh
    have hn := sub_ne_zero.mpr hh
    have H := Polynomial.natDegree_le_of_dvd (hc.mul_dvd hP hQ) hn
    exact (not_le_of_gt (natDegree_lt_of_mem_degreeLTK (x-y).2 hn)) H
  have hcard : Fintype.card (V D.natDegree) = Fintype.card R := by
    dsimp only [R,D]
    rw [Fintype.card_prod,card_degreeLTK,card_degreeLTK,card_degreeLTK,
      Polynomial.natDegree_mul hp.ne_zero hq.ne_zero,pow_add]
  let e := Equiv.ofBijective split ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,hcard⟩)
  have he := e.sum_comp (fun s : R => residueWeight P s.1.1 * residueWeight Q s.2.1)
  change (∑ x : V D.natDegree, residueWeight P (x.1%ₘP)*residueWeight Q (x.1%ₘQ)) = _ at he
  simp_rw [residueWeight_mod,←weight_mul] at he
  unfold residueMass
  rw [he,Fintype.sum_prod_type]
  simp_rw [←Finset.mul_sum]
  rw [←Finset.sum_mul]

private theorem residueMass_irred {D : A} (hi : Irreducible D) :
    residueMass D=(2:ℤ)^D.natDegree-2 := by
  classical
  have hd := hi.natDegree_pos
  let one := lowOne hd
  have hne : one ≠ (0:V D.natDegree) := fun he => by
    have h : (1:A)=0 := congrArg Subtype.val he; exact one_ne_zero h
  have hcop (x : V D.natDegree) : IsCoprime x.1 D ↔ x≠0 := by
    rw [isCoprime_comm,hi.coprime_iff_not_dvd]
    constructor
    · rintro h rfl; exact h (dvd_zero _)
    · intro h hdvd
      have hz : x.1≠0 := fun he => h (Subtype.ext he)
      exact (not_le_of_gt (natDegree_lt_of_mem_degreeLTK x.2 hz)) (Polynomial.natDegree_le_of_dvd hdvd hz)
  have hpt (x : V D.natDegree) :
      residueWeight D x.1=1-(if x=0 then 1 else 0)-(if x=one then 1 else 0) := by
    have he : x+one=0 ↔ x=one := by
      have ho : one+one=0 := Subtype.ext (CharTwo.add_self_eq_zero (1:A))
      constructor
      · intro h
        calc x = x+(one+one) := by rw [ho,add_zero]
             _ = one := by rw [←add_assoc,h,zero_add]
      · rintro rfl; exact ho
    unfold residueWeight
    change (if IsCoprime x.1 D ∧ IsCoprime (x+one).1 D then _ else _) = _
    simp only [hcop,ne_eq,he]
    split_ifs <;> simp_all
  simp_rw [residueMass,hpt,Finset.sum_sub_distrib]
  simp [card_degreeLTK,qK,ZMod.card]
  ring

theorem residueMass_mod_four {D : A} (hm : D.Monic) (hd : 2≤D.natDegree) :
    (4:ℤ) ∣ residueMass D - (if Irreducible D then 2 else 0) := by
  classical
  by_cases hi : Irreducible D
  · rw [ite_eq_left hi, residueMass_irred hi]
    obtain ⟨z,hz⟩ := pow_dvd_pow (2:ℤ) hd
    exact ⟨z-1,by norm_num at hz; linarith⟩
  rw [ite_eq_right hi,sub_zero]
  have hnu : ¬IsUnit D := fun h => by have := natDegree_eq_zero_of_isUnit h; omega
  obtain ⟨P,hP,Q,hPQ⟩ := WfDvdMonoid.exists_irreducible_factor hnu hm.ne_zero
  have hp := monic_binary hP.ne_zero
  have hq := monic_binary (show Q≠0 by rintro rfl; simp_all)
  have hqu : ¬IsUnit Q := fun hu => hi (hPQ ▸ (irreducible_mul_isUnit hu).mpr hP)
  have hqd := hq.natDegree_pos_of_not_isUnit hqu
  have hpd := hP.natDegree_pos
  rcases two_dvd_residueMass hqd with ⟨z,hz⟩
  rw [hPQ]
  by_cases hpc : IsCoprime P Q
  · rw [residueMass_coprime_mul hp hq hpc,hz]
    obtain ⟨u,hu⟩ := two_dvd_residueMass hpd
    exact ⟨u*z,by rw [hu];ring⟩
  · have hdiv : P∣Q := not_not.mp (fun hn => hpc (hP.coprime_iff_not_dvd.mpr hn))
    have hw (x : A) : residueWeight (P*Q) x=residueWeight Q x := by
      unfold residueWeight
      simp only [IsCoprime.mul_right_iff]
      have h1 (a : A) (h : IsCoprime a Q) : IsCoprime a P := h.of_isCoprime_of_dvd_right hdiv
      by_cases he : IsCoprime x Q ∧ IsCoprime (x+1) Q
      · simp [he.1,he.2,h1 x he.1,h1 _ he.2]
      · rw [ite_eq_right he,ite_eq_right (fun h => he ⟨h.1.2,h.2.2⟩)]
    have hsize := Polynomial.natDegree_mul hp.ne_zero hq.ne_zero
    change (4:ℤ) ∣ ∑ x : V (P*Q).natDegree, residueWeight (P*Q) x.1
    simp_rw [hw]
    rw [box_fibre_sum hq (by omega),hsize,Nat.add_sub_cancel,hz]
    obtain ⟨a,ha⟩ := dvd_pow_self (2:ℤ) hpd.ne'
    exact ⟨a*z,by rw [ha];ring⟩

private theorem sum_irred_indicator (m : ℕ) :
    (∑ D : MonicDegK K m, if Irreducible D.1 then (2:ℤ) else 0) = 2*Iq K m := by
  classical
  let s := (univ : Finset (MonicDegK K m)).filter (fun D => Irreducible D.1)
  have hi : s.image Subtype.val = monicIrredFinsetK K m := by
    ext p
    simp only [s,mem_image,mem_filter,mem_univ,true_and,mem_monicIrredFinsetK]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.2.1,a.2.2,ha⟩
    · rintro ⟨hp,hd,hir⟩
      exact ⟨⟨p,hp,hd⟩,hir,rfl⟩
  have hc : s.card=Iq K m := by
    unfold Iq
    rw [←hi,card_image_of_injective _ Subtype.val_injective]
  rw [←Finset.sum_filter]
  change (∑ _D ∈ s, (2:ℤ))=_
  simp [hc,mul_comm]

theorem twin_odd_mod_eight {m : ℕ} (hm : 2 ≤ m) :
    (8:ℤ) ∣ twinSquarefreeCount (2*m+1)-4*Iq K m := by
  classical
  have h := Finset.dvd_sum (s := (univ : Finset (MonicDegK K m)))
    (fun (D : MonicDegK K m) _ => residueMass_mod_four D.2.1 (by simpa only [D.2.2] using hm))
  rw [Finset.sum_sub_distrib,sum_irred_indicator] at h
  rw [odd_count_residueMass]
  omega

theorem four_dvd_twin_odd {m : ℕ} (hm : 0 < m) : (4:ℤ) ∣ twinSquarefreeCount (2*m+1) := by
  classical
  have h := Finset.dvd_sum (s := (univ : Finset (MonicDegK K m)))
    (fun (D : MonicDegK K m) _ => two_dvd_residueMass (D := D.1) (by simpa only [D.2.2] using hm))
  rw [odd_count_residueMass]
  omega

theorem four_dvd_twin_even {m : ℕ} (hm : 2 ≤ m) : (4:ℤ) ∣ twinSquarefreeCount (2*m) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  have ho := four_dvd_twin_odd (m := k) (by omega)
  have he := two_dvd_twinSquarefreeCount (n := 2*k) (by omega)
  rw [show 2*(k+1)=2*k+2 by omega,twinSquarefreeCount_recurrence]
  omega

theorem twin_mod_eight {n : ℕ} (hn : 5 ≤ n) :
    (8:ℤ) ∣ twinSquarefreeCount n-4*Iq K ((n-1)/2) := by
  let m := (n-1)/2
  have hm : 2 ≤ m := by dsimp [m]; omega
  change (8:ℤ) ∣ twinSquarefreeCount n-4*Iq K m
  have he : n=2*m+1 ∨ n=2*m+2 := by dsimp [m]; omega
  rcases he with he|he
  · rw [he]
    exact twin_odd_mod_eight hm
  · rw [he,twinSquarefreeCount_recurrence]
    have ho := twin_odd_mod_eight hm
    have hd := four_dvd_twin_even hm
    omega

end SuperPolyChar2.Part43b
