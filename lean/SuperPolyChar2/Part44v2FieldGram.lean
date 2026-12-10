import SuperPolyChar2.Part44vFieldWitness
import SuperPolyChar2.Part42l2WitnessGram
import SuperPolyChar2.Part42m3SharedTargets
import SuperPolyChar2.Part41kExponentialAbsorption

/-! # Restoring the original all-field signed Gram average from regular cells -/
namespace SuperPolyChar2.Part44v
open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part32d Part37k Part39a
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance fieldGramMonic (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n
abbrev Axis (K : Type*) [Field K] [Fintype K] (r : ℕ) := ↥(monicIrredFinsetK K r)

noncomputable def slopeWitness {A B r : ℕ} (t : ℕ) (h : K[X]) (π : Axis K r)
    (a : MonicDegK K A) (b : MonicDegK K B) : ℝ :=
  primeWitness t π.1 b.1 h (axisD π.1 a.1)

noncomputable def kernel {A B : ℕ} (f : K[X] → ℤ) (h : K[X])
    (a : MonicDegK K A) (b : MonicDegK K B) : ℝ := f (b.1*a.1+h)

/-- Weighted absolute pair means with all monic slopes and all prime axes. -/
noncomputable def markedGram (r t A B : ℕ) (f : K[X] → ℤ) (h : K[X]) : ℝ :=
  wAvg (fun i : Axis K r => wAvg (fun b : MonicDegK K B × MonicDegK K B =>
    |wAvg (fun x : MonicDegK K A => (slopeWitness t h i x b.1*slopeWitness t h i x b.2)*
      (kernel f h x b.1*kernel f h x b.2))|))

noncomputable def markedPair {r A B : ℕ} (t : ℕ) (f : K[X] → ℤ) (h : K[X])
    (i : Axis K r) (b c : MonicDegK K B) : ℝ :=
  |wAvg (fun a : MonicDegK K A => (slopeWitness t h i a b*slopeWitness t h i a c)*
    (kernel f h a b*kernel f h a c))|

private theorem mean_const {X : Type*} [Fintype X] [Nonempty X] (z : ℝ) :
    wAvg (fun _ : X => z)=z := by
  have h : (Fintype.card X:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp [wAvg,nsmul_eq_mul,h]

private theorem mean_add {X : Type*} [Fintype X] (f g : X→ℝ) :
    wAvg (fun x => f x+g x)=wAvg f+wAvg g := by simp [wAvg,sum_add_distrib,add_div]

private theorem mean_swap {X Y : Type*} [Fintype X] [Fintype Y] (f : X→Y→ℝ) :
    wAvg (fun x => wAvg (f x))=wAvg (fun y => wAvg (fun x => f x y)) := by
  simp only [wAvg,←sum_div,div_div]
  rw [sum_comm,mul_comm (Fintype.card Y:ℝ)]

private theorem mean_prod {X Y : Type*} [Fintype X] [Fintype Y] (f : X→Y→ℝ) :
    wAvg (fun p : X×Y => f p.1 p.2)=wAvg (fun b => wAvg (f b)) := by
  simp only [wAvg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,←Finset.sum_div,div_div]
  rw [mul_comm (Fintype.card Y:ℝ)]

private theorem mean_indicator {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] (z : ℝ) :
    wAvg (fun x => if P x then z else 0)=z*((univ.filter P).card:ℝ)/Fintype.card X := by
  simp only [wAvg,←Finset.sum_filter,sum_const,nsmul_eq_mul,mul_comm z]

private theorem absmean_le {X : Type*} [Fintype X] [Nonempty X] (f : X→ℝ) (M : ℝ)
    (h : ∀ x, |f x|≤M) : |wAvg f|≤M := by
  have hc : 0<(Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [wAvg,abs_div,abs_of_pos hc,div_le_iff₀ hc]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun x _ => h x)).trans_eq (by simp [mul_comm]))

private def badAxis (h b c π : K[X]) : Prop :=
  π∣b*c ∨ c*axisD π (b*h)+b*axisD π (c*h)=0

private theorem markedPair_le_sixteen {A B r t : ℕ} (f : K[X]→ℤ) (hf : ∀ x, |f x|≤1)
    (h : K[X]) (hT : 0<t) (hA : A≤4*t) (hB : B≤t) (hrt : r≤t)
    (hh : (h.natDegree<A+B ∧ (A+r)%2=1) ∨ (h.Monic ∧ h.natDegree=A+B+1 ∧ (A+r)%2=0))
    (π : Axis K r) (b c : MonicDegK K B) : markedPair (A:=A) t f h π b c ≤ 16 := by
  let _ : Nonempty (MonicDegK K A) := ⟨⟨X^A,monic_X_pow _,natDegree_X_pow _⟩⟩
  apply absmean_le
  intro a
  have hd := mem_monicIrredFinsetK_iff.mp π.2
  have hu (z : MonicDegK K B) : |slopeWitness t h π a z|≤4 := by
    have hc := actual_witness_le_four hd.1 hd.2.2 hT hA hB hrt a z hh
    exact (abs_of_nonneg hc.1).le.trans hc.2
  have hv (z : MonicDegK K B) : |kernel f h a z|≤1 := by dsimp [kernel];exact_mod_cast hf _
  simp only [abs_mul]
  have h₁ := mul_le_mul (hu b) (hu c) (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (hv b) (hv c) (abs_nonneg _) (by norm_num)
  exact (mul_le_mul h₁ h₂ (by positivity) (by norm_num)).trans_eq (by norm_num)

/-- Isolate the analytic estimate on distinct retained slopes and good axes.
The other coordinates are integrated with their original denominators. -/
theorem markedGram_retained {A B r t J : ℕ} (f : K[X]→ℤ) (hf : ∀ x, |f x|≤1)
    (h : K[X]) (hh : h≠0) (hT : 0<t) (hA : A≤4*t) (hB : B≤t) (hrt : r≤t)
    (hr : 4≤r)
    (hpar : (h.natDegree<A+B ∧ (A+r)%2=1) ∨ (h.Monic ∧ h.natDegree=A+B+1 ∧ (A+r)%2=0))
    {G : ℝ} (hG : 0≤G)
    (loc : ∀ (b c : MonicDegK K B), b≠c → ¬exceptSlope h J b.1 → ¬exceptSlope h J c.1 →
      ∀ i : Axis K r, ¬i.1∣b.1*c.1 → c.1*axisD i.1 (b.1*h)+b.1*axisD i.1 (c.1*h)≠0 →
        markedPair (A:=A) t f h i b c ≤ G) :
    markedGram r t A B f h ≤ G+
      16*(((B+B)/r+1:ℕ):ℝ)/(Iq K r:ℝ)+16/(qK K:ℝ)^B+
      2*(16*(((univ : Finset (MonicDegK K B)).filter (fun b => exceptSlope h J b.1)).card:ℝ)/(qK K:ℝ)^B) := by
  classical
  let _ : Nonempty (MonicDegK K B) := ⟨⟨X^B,monic_X_pow _,natDegree_X_pow _⟩⟩
  have many := Part41k.Iq_le_from_degree (K:=K) 2 r hr (by omega)
  have cardI : Fintype.card (Axis K r) = Iq K r := by simp only [Axis,Fintype.card_coe,Iq]
  let _ : Nonempty (Axis K r) := Fintype.card_pos_iff.mp (by omega)
  let L := 16*(((B+B)/r+1:ℕ):ℝ)/(Iq K r:ℝ)
  let bad (b : MonicDegK K B) := exceptSlope h J b.1
  let T (b : MonicDegK K B) := if bad b then (16:ℝ) else 0
  have allmean (b c : MonicDegK K B) : wAvg (fun i : Axis K r => markedPair (A:=A) t f h i b c) ≤ 16 :=
    (Part41a.mean_mono (fun i => markedPair_le_sixteen f hf h hT hA hB hrt hpar i b c)).trans_eq (mean_const 16)
  have hL : 0≤L := by dsimp [L]; positivity
  have keep (b c : MonicDegK K B) (hne : b≠c) (hb : ¬bad b) (hc : ¬bad c) :
      wAvg (fun i : Axis K r => markedPair (A:=A) t f h i b c) ≤ G+L := by
    let P (i : Axis K r) := badAxis h b.1 c.1 i.1
    have hp (i : Axis K r) : markedPair (A:=A) t f h i b c ≤ G+(if P i then 16 else 0) := by
      by_cases hi : P i
      · rw [ite_eq_left hi]
        linarith [markedPair_le_sixteen f hf h hT hA hB hrt hpar i b c]
      · rw [ite_eq_right hi,add_zero]
        exact loc b c hne hb hc i (fun hv => hi (Or.inl hv)) (fun hv => hi (Or.inr hv))
    have cnt := Part42m.bad_raw_axes_card b.2.1.ne_zero c.2.1.ne_zero (fun e => hne (Subtype.ext e)) hh (r:=r) (by omega)
    rw [b.2.2,c.2.2] at cnt
    have cardP : (univ.filter P).card ≤ (B+B)/r+1 := by
      dsimp only [P,Axis]
      rw [Finset.univ_eq_attach,Finset.filter_attach (badAxis h b.1 c.1),
        Finset.card_map,Finset.card_attach]
      convert! cnt using 1
      congr 2
    apply (Part41a.mean_mono hp).trans
    rw [mean_add,mean_const,mean_indicator,cardI]
    exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast cardP) (by norm_num)) (by positivity)) _
  have per (b c : MonicDegK K B) : wAvg (fun i : Axis K r => markedPair (A:=A) t f h i b c) ≤
      (G+L+T b)+(if b=c then 16 else 0)+T c := by
    have ht (z : MonicDegK K B) : 0≤T z := by dsimp [T];split <;> norm_num
    by_cases hb : bad b
    · have hv : T b=16 := ite_eq_left hb
      rw [hv]
      split <;> linarith [allmean b c,ht c]
    by_cases hc : bad c
    · have hv : T c=16 := ite_eq_left hc
      rw [hv]
      split <;> linarith [allmean b c,ht b]
    by_cases he : b=c
    · rw [ite_eq_left he]
      linarith [allmean b c,ht b,ht c]
    · rw [ite_eq_right he,add_zero]
      linarith [keep b c he hb hc,ht b,ht c]
  have cardB : (Fintype.card (MonicDegK K B):ℝ)=(qK K:ℝ)^B := by
    rw [card_monicDegK,Nat.cast_pow]
  have row (b : MonicDegK K B) : wAvg (fun c => wAvg (fun i : Axis K r => markedPair (A:=A) t f h i b c)) ≤
      G+L+T b + 16/(qK K:ℝ)^B + wAvg T := by
    apply (Part41a.mean_mono (per b)).trans_eq
    rw [mean_add,mean_add,mean_const,mean_indicator,cardB]
    simp only [show (univ.filter (Eq b))={b} by ext x; simp [eq_comm],card_singleton,Nat.cast_one,mul_one]
  change wAvg (fun i : Axis K r => wAvg (fun p : MonicDegK K B × MonicDegK K B => markedPair (A:=A) t f h i p.1 p.2)) ≤ _
  rw [mean_swap,mean_prod (fun b c => wAvg (fun i : Axis K r => markedPair (A:=A) t f h i b c))]
  apply (Part41a.mean_mono row).trans_eq
  rw [mean_add,mean_const,mean_add,mean_const,mean_add,mean_const]
  simp only [T,mean_indicator,cardB,bad,L]
  ring

end SuperPolyChar2.Part44v
