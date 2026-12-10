import SuperPolyChar2.Part43gHighShiftPrime
import SuperPolyChar2.Part43aTranslationOrbits

/-! # The common modulus and the height forced by derivative-gcd preservation -/

namespace SuperPolyChar2.Part43g

open Polynomial Finset Char2Chowla.Part27a1 SuperPolyChar2.Part43a
open scoped Classical

local notation "𝔽" => ZMod 2
local notation "A" => Polynomial 𝔽

/-- The lcm of the entire degree layer is invariant under binary translation. -/
theorem translate_layerLCM (d : ℕ) : translating (layerLCM d) = layerLCM d := by
  have hdeg (F : A) : (translating F).natDegree = F.natDegree := by
    have h1 : (X+1:A).natDegree=1 := by compute_degree!
    simp only [translating,natDegree_comp,h1,mul_one]
  have htrans (F : A) : translating (translating F) = F := by
    simp only [translating,comp_assoc,add_comp,X_comp,one_comp,add_assoc,CharTwo.add_self_eq_zero,
      add_zero,comp_X]
  have hmon {F : A} (hm : F.Monic) : (translating F).Monic := by
    simpa only [C_1,translating] using hm.comp_X_add_C (1:𝔽)
  apply eq_of_monic_of_dvd_of_natDegree_le (layerLCM_monic d) (hmon (layerLCM_monic d)) _ (hdeg _).le
  apply Finset.lcm_dvd
  intro G _
  let F : MonicDegK 𝔽 d := ⟨translating G.1,hmon G.2.1,(hdeg G.1).trans G.2.2⟩
  have h := map_dvd (compRingHom (X+1:A)) (dvd_layerLCM F)
  change translating (translating G.1) ∣ translating (layerLCM d) at h
  rwa [htrans] at h

theorem even_degree_layerLCM (d : ℕ) : Even (layerLCM d).natDegree := by
  obtain ⟨G,h⟩ := (translation_fixed_iff _).mp (translate_layerLCM d)
  have hL : asCoordinate.natDegree = 2 := by unfold asCoordinate; compute_degree!
  rw [h,natDegree_comp,hL]
  exact ⟨G.natDegree,by omega⟩

/-- The fourth power yields the same explicit sign as the eighth power. -/
theorem fourth_power_sign {d : ℕ} (hd : 1 ≤ d) (F : MonicDegK 𝔽 (2*d+1)) :
    muK (F.1+layerLCM d^4) = oddLayerSign (2*d+1) * muK F.1 := by
  have h := fourth_power_on_monic_layer hd F (layerLCM_monic d) dvd_rfl
  obtain ⟨a,ha⟩ := even_degree_layerLCM d
  rw [show 2*(layerLCM d).natDegree = 4*a by omega,large_sign_four,one_mul,odd_sign_residues] at h
  exact h

/-- Any nonzero shift preserving the actual derivative gcd on the entire odd layer has
exponentially large degree. -/
theorem derivative_gcd_shift_height {d : ℕ} (hd : 1 ≤ d) {H : A} (hn : H ≠ 0)
    (h : ∀ F : MonicDegK 𝔽 (2*d+1), gcd F.1 F.1.derivative = gcd (F.1+H) (F.1+H).derivative) :
    2^d ≤ H.natDegree := by
  let I := monicIrredFinsetK 𝔽 d
  have hdiv (P : A) (hp : P ∈ I) : P^2 ∣ H := by
    obtain ⟨hm,hD,_⟩ := mem_monicIrredFinsetK.mp hp
    let F : MonicDegK 𝔽 (2*d+1) := ⟨X*P^2,monic_X.mul (hm.pow 2),by
      rw [natDegree_mul X_ne_zero (hm.pow 2).ne_zero,natDegree_X,hm.natDegree_pow,hD];omega⟩
    have he : F.1.derivative = P^2 := by
      change derivative (X*P^2) = _
      rw [derivative_mul,derivative_X,one_mul,derivative_pow]
      simp
      exact Or.inl (Or.inl (CharP.cast_eq_zero _ 2))
    have h0 : P^2 ∣ F.1 := dvd_mul_left _ _
    have hg := dvd_gcd h0 (show P^2 ∣ F.1.derivative from he ▸ dvd_rfl)
    rw [h F] at hg
    exact (dvd_add_right h0).mp (hg.trans (gcd_dvd_left _ _))
  have hall : (∏ P ∈ I, P^2) ∣ H := by
    apply Finset.prod_dvd_of_coprime _ hdiv
    intro P hp Q hq hn
    obtain ⟨hm,_,hi⟩ := mem_monicIrredFinsetK.mp hp
    obtain ⟨hm',_,hi'⟩ := mem_monicIrredFinsetK.mp hq
    have hc := hi.coprime_iff_not_dvd.mpr
      (fun he => hn (monic_prime_dvd_prime_eq hm hm' hi.prime hi'.prime he))
    exact hc.pow_left.pow_right
  have hdeg := natDegree_le_of_dvd hall hn
  rw [natDegree_prod_of_monic I (fun P => P^2) (fun P hp => (mem_monicIrredFinsetK.mp hp).1.pow 2)] at hdeg
  have heq : (∑ P ∈ I, (P^2).natDegree) = I.card*(2*d) := by
    calc
      _ = ∑ _P ∈ I, (2*d) := Finset.sum_congr rfl (fun P hp => by
        obtain ⟨hm,hP,_⟩ := mem_monicIrredFinsetK.mp hp
        rw [hm.natDegree_pow,hP])
      _ = _ := by simp
  rw [heq] at hdeg
  have hl := Iq_lower_bound (K := 𝔽) hd
  simpa only [qK,ZMod.card,Iq, mul_left_comm,mul_comm,mul_assoc] using
    hl.trans (by simpa only [I,Iq,mul_left_comm,mul_comm,mul_assoc] using hdeg)

end SuperPolyChar2.Part43g
