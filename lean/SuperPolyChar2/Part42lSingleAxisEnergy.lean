import SuperPolyChar2.Part42hCoefficientEnergy
import SuperPolyChar2.Part36b1bRarePairsAndDivisors

/-! # Fixed-axis coefficient energy, uniformly in the moving shift -/
set_option maxHeartbeats 1000000
namespace SuperPolyChar2.Part42l
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part39a SuperPolyChar2.Part42c
open SuperPolyChar2.Part42g SuperPolyChar2.Part42h
open scoped Classical

private abbrev F := ZMod 2
noncomputable local instance (t : ℕ) : Fintype (degreeLT F t) := fintypeDegreeLTK F t
noncomputable local instance (t : ℕ) : Fintype (MonicDegK F t) := fintypeMonicDegK F t
private abbrev Sl (B : ℕ) := MonicDegK F B

noncomputable def rare (B : ℕ) (H : F[X]) := (univ : Finset (Sl B × Sl B)).filter
  (fun x => x.1≠x.2 ∧ ∃ u : F[X], x.1.1*x.2.1*(x.1.1+x.2.1)*H=u^2)

/-- The single-axis numerator energy includes a separate term for the rare
off-diagonal square conductors. The estimate is uniform in all slope
weights, including restriction to an arbitrary subset. -/
theorem single_energy {t B r n : ℕ} (hB : B<t) {π h : F[X]} (dπ : π.natDegree≤r)
    (dh : h.natDegree≤n) (c : Sl B→ℝ) (hc : ∀ i,|c i|≤1) :
    let P := monicIrredFinsetK F t
    let R (p : F[X]) (i:Sl B) := residue p i.1 (axisD π (i.1*h))
    (∑ p : ↥P, wAvg (fun u : degreeLT F t => (∑ i,c i*primeSign p.1 u.1 (R p.1 i))^2)) ≤
      (2:ℝ)^B*P.card + ((rare B (π*h)).card:ℝ)*P.card + (2:ℝ)^(2*B)*(((r+3*B+n)/2/t:ℕ):ℝ) := by
  classical
  intro P R
  let I := Sl B
  let bad := rare B (π*h)
  let D := (r+3*B+n)/2/t
  let hits (i j:I) := (P.filter (fun p => p∣R p i+R p j)).card
  have pos : 0<t := by omega
  have hp (p:↥P) := mem_monicIrredFinsetK_iff.mp p.2
  have hcount {i j:I} (hd : i≠j) (hb : (i,j)∉bad) : hits i j≤D := by
    let U := i.1*j.1*(i.1+j.1)*h
    have hh : axisD π U≠0 := by
      intro hzero
      apply hb
      refine mem_filter.mpr ⟨mem_univ _,hd,axisE π U,?_⟩
      calc i.1*j.1*(i.1+j.1)*(π*h) = π*U := by dsimp [U]; ring
           _ = _ := by simpa [hzero] using axis_frob_identity π U
    have di : i.1.natDegree=B := i.2.2
    have dj : j.1.natDegree=B := j.2.2
    exact (single_prime_count pos i.2.1.ne_zero j.2.1.ne_zero (di.trans_lt hB) (dj.trans_lt hB) hh).trans
      (collision_degree_le dπ di.le dj.le dh)
  have term (i j:I) : (c i*c j)*(hits i j:ℝ) ≤
      (if i=j then (P.card:ℝ) else 0)+(if (i,j)∈bad then (P.card:ℝ) else 0)+D := by
    have hcc : c i*c j≤1 := (le_abs_self _).trans (by rw [abs_mul]; simpa using mul_le_mul (hc i) (hc j) (abs_nonneg _) (by norm_num))
    refine (mul_le_mul_of_nonneg_right hcc (Nat.cast_nonneg _)).trans ?_
    rw [one_mul]
    have hall : (hits i j:ℝ) ≤ P.card := by exact_mod_cast (card_le_card (filter_subset _ _) : hits i j≤P.card)
    split_ifs with e b b
    · linarith [(show (0:ℝ) ≤ P.card by positivity),(show (0:ℝ)≤D by positivity)]
    · linarith [(show (0:ℝ)≤D by positivity)]
    · linarith [(show (0:ℝ)≤D by positivity)]
    · simpa using (show (hits i j:ℝ)≤D by exact_mod_cast hcount e b)
  have expand (p:↥P) := residue_parseval (hp p).1 (hp p).2.2 pos (R p.1) c
  simp_rw [expand]
  calc _ = ∑ i:I,∑ j:I,(c i*c j)*(hits i j:ℝ) := by
             rw [sum_comm]
             apply sum_congr rfl
             intro i _
             rw [sum_comm]
             apply sum_congr rfl
             intro j _
             rw [←Finset.mul_sum,prime_hits P (fun p => p∣R p i+R p j)]
       _ ≤ _ := (sum_le_sum fun i _ => sum_le_sum fun j _ => term i j).trans_eq (by
         have hb : (∑ i:I,∑ j:I, if (i,j)∈bad then (P.card:ℝ) else 0) = (bad.card:ℝ)*P.card := by
           rw [← Fintype.sum_prod_type' (f:= fun i j:I => if (i,j)∈bad then (P.card:ℝ) else 0)]
           simp [Finset.sum_ite_mem]
         have hi : Fintype.card I=2^B := by
           change Fintype.card (MonicDegK F B)=_
           rw [card_monicDegK]
           rfl
         simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,hb,Finset.sum_const,
           Finset.card_univ,nsmul_eq_mul,hi,Nat.cast_pow,Nat.cast_ofNat]
         dsimp only [D,bad]
         rw [Nat.mul_comm 2 B,pow_mul]
         ring)

theorem single_energy_uniform {ε : ℝ} (hε : 0<ε) :
    ∃ C:ℝ, 0<C ∧ ∀ {t B r n : ℕ}, 1≤B → B<t → ∀ {π h : F[X]}, π≠0 → h≠0 →
    π.natDegree≤r → h.natDegree≤n → ∀ (c : Sl B→ℝ), (∀ i,|c i|≤1) →
    let P := monicIrredFinsetK F t
    let R (p : F[X]) (i:Sl B) := residue p i.1 (axisD π (i.1*h))
    (∑ p : ↥P,wAvg (fun u : degreeLT F t => (∑ i,c i*primeSign p.1 u.1 (R p.1 i))^2)) ≤
      (2:ℝ)^B*P.card + (2:ℝ)^(2*B)*(C*(2:ℝ)^(-(1-ε)*(B:ℝ)))*P.card +
        (2:ℝ)^(2*B)*(((r+3*B+n)/2/t:ℕ):ℝ) := by
  obtain ⟨C,hC,hrare⟩ := Part36b1b.card_rare_sq_pairs_le (K:=F) hε
  refine ⟨C,hC,?_⟩
  intro t B r n hb ht π h hπ hh dπ dh c hc
  have he := hrare B hb (π*h) (mul_ne_zero hπ hh)
  have hq : qK F=2 := by decide
  have he' : ((rare B (π*h)).card:ℝ)/(qK F:ℝ)^(2*B)≤C*(qK F:ℝ)^(-(1-ε)*(B:ℝ)) := by
    convert he using 2
    congr 2
    ext x
    simp [rare]
  rw [hq,Nat.cast_ofNat] at he'
  have hn := (div_le_iff₀ (show (0:ℝ)<2^(2*B) by positivity)).mp he'
  rw [mul_comm (C*(2:ℝ)^(-(1-ε)*(B:ℝ))) ((2:ℝ)^(2*B))] at hn
  refine (single_energy ht dπ dh c hc).trans ?_
  gcongr

end SuperPolyChar2.Part42l
