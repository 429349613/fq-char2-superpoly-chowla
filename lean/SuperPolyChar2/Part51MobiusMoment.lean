import SuperPolyChar2.Part51Mobius
import SuperPolyChar2.Part51PivotMoment

/-! # Frontier 10A: evaluation of the actual anchored Mobius moment -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace SuperPolyChar2.Part51Mobius

open Polynomial Finset
open scoped Classical
open Part51 Part51VdC Part39a Part41a Part50SwanBridge
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A

section ActualSum

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

attribute [local instance] SuperPolyChar2.Part51PivotBoxes.boxFintype

noncomputable def polyBoxIncl (n : ℕ) : degreeLT K n →+ K[X] :=
  (degreeLT K n).subtype.toAddMonoidHom

/-- Additive subgroup of actual allowable multiples in a degree box. -/
noncomputable def polynomialDirections (n : ℕ) (M : K[X]) : AddSubgroup (degreeLT K n) where
  carrier := {x | M ∣ x.1}
  zero_mem' := dvd_zero M
  add_mem' := dvd_add
  neg_mem' := fun h => dvd_neg.mpr h

omit [Fintype K] [CharP K 2] in
private theorem polynomialDirections_one (n : ℕ) :
    polynomialDirections (K := K) n 1 = ⊤ := by ext x; simp [polynomialDirections]

private noncomputable def directionCoordinates {n : ℕ} {M : K[X]} (hM : M.Monic) :
    degreeLT K (n-M.natDegree) ≃ polynomialDirections n M :=
  Part51PivotBoxes.multiplesBox M hM n

omit [Fintype K] [CharP K 2] in
private theorem twoBin_coordinate_data {n L : ℕ} (k : ℕ)
    (b₁ b₂ : Bin (degreeLT K n)) (M₁ M₂ P : K[X])
    (hb₁ : b₁.subgroup = polynomialDirections n M₁)
    (hb₂ : b₂.subgroup = polynomialDirections n M₂)
    (hm₁ : M₁.Monic) (hm₂ : M₂.Monic) (hmp₁ : IsCoprime M₁ P) (hmp₂ : IsCoprime M₂ P)
    (hw₁ : L ≤ n-M₁.natDegree) (hw₂ : L ≤ n-M₂.natDegree)
    (hn : L ≤ n) :
    let hs := [b₁.subgroup,b₁.subgroup,b₁.subgroup,b₂.subgroup,b₂.subgroup,b₂.subgroup] ++
      List.replicate k (⊤ : AddSubgroup (degreeLT K n))
    ∃ (width : Fin hs.length → ℕ) (M : Fin hs.length → K[X]),
      (∀ i, L ≤ width i) ∧ (∀ i, IsCoprime (M i) P) ∧
      ∃ e : ∀ i, degreeLT K (width i) ≃ hs[i],
        ∀ i (w : degreeLT K (width i)), ((e i w).1).1 = M i*w.1 := by
  classical
  dsimp only
  let Ms := [M₁,M₁,M₁,M₂,M₂,M₂] ++ List.replicate k (1:K[X])
  let hs := ([b₁.subgroup,b₁.subgroup,b₁.subgroup,b₂.subgroup,b₂.subgroup,b₂.subgroup] ++
    List.replicate k (⊤ : AddSubgroup (degreeLT K n)))
  have hms : Ms.map (polynomialDirections n) = hs := by
    simp [Ms,hs,hb₁,hb₂,polynomialDirections_one]
  let M (i : Fin hs.length) := Ms[i.1]'(by simpa [Ms,hs] using i.2)
  have hMi (i : Fin hs.length) : M i = M₁ ∨ M i = M₂ ∨ M i = 1 := by
    have hi : M i ∈ Ms := List.getElem_mem _
    have hdec : M i = M₁ ∨ M i = M₂ ∨ (k ≠ 0 ∧ M i = 1) := by simpa [Ms] using hi
    rcases hdec with h|h|⟨_,h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hm (i : Fin hs.length) : (M i).Monic := by
    rcases hMi i with h|h|h
    · rw [h]; exact hm₁
    · rw [h]; exact hm₂
    · rw [h]; exact monic_one
  let width (i : Fin hs.length) := n-(M i).natDegree
  have hw (i : Fin hs.length) : L ≤ width i := by
    rcases hMi i with h|h|h
    · simpa only [width,h] using hw₁
    · simpa only [width,h] using hw₂
    · have hn' : L ≤ n := by omega
      simpa only [width,h,natDegree_one,Nat.sub_zero] using hn'
  have hmp (i : Fin hs.length) : IsCoprime (M i) P := by
    rcases hMi i with h|h|h
    · rw [h]; exact hmp₁
    · rw [h]; exact hmp₂
    · rw [h]; exact isCoprime_one_left
  have hget (i : Fin hs.length) : hs[i] = polynomialDirections n (M i) := by
    obtain h := congrArg (fun xs => xs[i.1]?) hms
    change hs[i.1]'i.2 = polynomialDirections n (M i)
    unfold M
    simpa only [List.getElem?_map,List.getElem?_eq_getElem (l := hs) i.2,
      List.getElem?_eq_getElem (l := Ms) (by simpa [Ms,hs] using i.2),Option.map_some,
      Option.some.injEq] using h.symm
  let e (i : Fin hs.length) : degreeLT K (width i) ≃ hs[i] :=
    (directionCoordinates (hm i)).trans (Equiv.subtypeEquiv (Equiv.refl _)
      (fun x => by rw [hget i]; rfl))
  have hev (i : Fin hs.length) (w : degreeLT K (width i)) :
      ((e i w).1).1 = M i*w.1 := rfl

  exact ⟨width,M,hw,hmp,e,hev⟩

private theorem pivot_row_with_coordinates {n N d : ℕ}
    (S Q B F U R D P : K[X]) (c : Fin d → K[X])
    (hp : P ∈ irredSuppK D) (hPs : multK D P = 1)
    (u : Fin N → degreeLT K n) (z : Fin N → K[X]) (hz : ∀ i, (u i).1 = z i)
    (x : degreeLT K n) :
    deltaListR (List.ofFn u)
      (fun y => maskedPrimePower D P (evenDriver (polyBoxIncl n) S Q B F U R c y)) x =
      ∏ t : Finset (Fin N), Part51PivotMoment.pivotSign D P
        (split0K (linearized 1 (S^2*Q) B c
          (F+Q*(U+R*(x.1+∑ i ∈ t, z i))^2))) := by
  rw [deltaListR_ofFn]
  apply Fintype.prod_equiv (Equiv.refl _)
  intro t
  rw [maskedPrimePower_simple hp hPs]
  unfold Part51PivotMoment.pivotSign
  have hadd : polyBoxIncl n (x + ∑ i ∈ t, u i) = x.1 + ∑ i ∈ t, z i := by
    rw [map_add,map_sum]
    exact congrArg (x.1 + ·) (sum_congr rfl fun i _ => hz i)
  simp only [evenDriver,hadd,Equiv.refl_apply]

private noncomputable def physicalPivot {ι : Type*} [Fintype ι] {d : ℕ}
    (S Q B F U R D P : K[X]) (c : Fin d → K[X])
    (z : ι → K[X]) (x : K[X]) : ℝ :=
  ∏ t : Finset ι, Part51PivotMoment.pivotSign D P
    (split0K (linearized 1 (S^2*Q) B c (F+Q*(U+R*(x+∑ i ∈ t,z i))^2)))

private theorem post_eq_physical {n d : ℕ} (S Q B F U R D P : K[X])
    (c : Fin d → K[X]) (hp : P ∈ irredSuppK D) (hPs : multK D P = 1)
    (hs : List (AddSubgroup (degreeLT K n))) (width : Fin hs.length → ℕ)
    (M : Fin hs.length → K[X]) (e : ∀ i, degreeLT K (width i) ≃ hs[i])
    (hev : ∀ i (w : degreeLT K (width i)), ((e i w).1).1 = M i*w.1) :
    (directionPostMean hs [] (fun ts => |wAvg (deltaListR ts (fun x =>
        maskedPrimePower D P (evenDriver (polyBoxIncl n) S Q B F U R c x)))|)) =
      wAvg (fun w : ∀ i, degreeLT K (width i) => |wAvg (fun x : degreeLT K n =>
        physicalPivot S Q B F U R D P c (fun i => M i*(w i).1) x.1)|) := by
  rw [directionPost_pi_transport hs [] e]
  refine congrArg (fun f => wAvg f) (funext fun w => ?_)
  refine congrArg abs (congrArg (fun f => wAvg f) (funext fun x => ?_))
  exact pivot_row_with_coordinates S Q B F U R D P c hp hPs
    (fun i => (e i (w i)).1) (fun i => M i*(w i).1) (fun i => hev i (w i)) x

/-- Extracted finite average is independent of the enumeration witness
used to build the finite type. -/
private theorem avg_enum_congr {A : Type*} (I J : Fintype A) (f g : A → ℝ)
    (h : ∀ a, f a = g a) : @wAvg A I f = @wAvg A J g := by
  have hIJ : I = J := Subsingleton.elim _ _
  subst J
  exact congrArg (fun k => @wAvg A I k) (funext h)

private theorem avg_double_enum_transfer {A B : Type*}
    {I I' : Fintype A} {J J' : Fintype B} {f g : A → B → ℝ} {T : ℝ}
    (hfg : ∀ a b, f a b = g a b)
    (h : @wAvg A I' (fun a => |@wAvg B J' (g a)|) ≤ T) :
    @wAvg A I (fun a => |@wAvg B J (f a)|) ≤ T :=
  (le_of_eq (avg_enum_congr I I' _ _ fun a =>
    congrArg abs (avg_enum_congr J J' _ _ (hfg a)))).trans h

/-- The actual combined collision and incomplete cubic average, transported
from independent polynomial boxes to the nested bin VdC average. -/
theorem actual_post_pivot_moment {d n L : ℕ} (hd : 0 < d) (k : ℕ)
    (b₁ b₂ : Bin (degreeLT K n))
    (M₁ M₂ S Q B F U R D P : K[X]) (c : Fin d → K[X])
    (hb₁ : b₁.subgroup = polynomialDirections n M₁)
    (hb₂ : b₂.subgroup = polynomialDirections n M₂)
    (hm₁ : M₁.Monic) (hm₂ : M₂.Monic) (hmp₁ : IsCoprime M₁ P) (hmp₂ : IsCoprime M₂ P)
    (hw₁ : L ≤ n-M₁.natDegree) (hw₂ : L ≤ n-M₂.natDegree)
    (hPL : L ≤ P.natDegree) (hn : P.natDegree+L ≤ n)
    (hD : D.Monic) (hp : P ∈ irredSuppK D) (hPs : multK D P = 1)
    (hPsq : P ∈ irredSuppK (sqfreePartK D)) (hPm : P.Monic)
    [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] [CharP (AdjoinRoot P) 2]
    (hS : ¬P ∣ S*Q*R) (hDloc : dLocalK P D ≠ 0)
    (hQ : ¬P ∣ Q) (hR : ¬P ∣ R) (hc : ¬P ∣ c ⟨d-1,by omega⟩) :
    (binPostMean [b₁,b₂] [] fun ds => fullPostMean k ds fun ts =>
      |wAvg (deltaListR ts (fun x =>
        maskedPrimePower D P (evenDriver (polyBoxIncl n) S Q B F U R c x)))|) ≤
      (2:ℝ)^d*2^(6+k)/(qK K : ℝ)^L +
        Real.sqrt ((1+2*(2:ℝ)^d*2^(6+k))/(qK K : ℝ)^L) := by
  classical
  let hs := ([b₁.subgroup,b₁.subgroup,b₁.subgroup,b₂.subgroup,b₂.subgroup,b₂.subgroup] ++
    List.replicate k (⊤ : AddSubgroup (degreeLT K n)))
  obtain ⟨width,M,hw,hmp,e,hev⟩ := twoBin_coordinate_data k b₁ b₂ M₁ M₂ P
    hb₁ hb₂ hm₁ hm₂ hmp₁ hmp₂ hw₁ hw₂ (by omega : L ≤ n)
  let f := fun ts => |wAvg (deltaListR ts (fun x =>
    maskedPrimePower D P (evenDriver (polyBoxIncl n) S Q B F U R c x)))|
  have hb : (binPostMean [b₁,b₂] [] fun ds => fullPostMean k ds f) =
      directionPostMean hs [] f := bin_extra_directions b₁ b₂ k f
  have hphys := post_eq_physical S Q B F U R D P c hp hPs hs width M e hev
  let _ : Module (ZMod 2) (AdjoinRoot P) := AddCommGroup.zmodModule
    (fun x => by rw [two_nsmul,CharTwo.add_self_eq_zero])
  have he := Part51PivotMoment.actual_cube_box_average_le (P := P) hd width M hmp hw hPL hn
    S Q B F U R D c hD hPsq hPm hS hDloc hQ hR hc
  have hcFin : Fintype.card (Fin hs.length) = 6+k := by
    rw [Fintype.card_fin]
    simp [hs]
    omega
  rw [hcFin] at he
  refine (le_of_eq (hb.trans hphys)).trans ?_
  let outer : Fintype (∀ i, degreeLT K (width i)) :=
    @Pi.instFintype (Fin hs.length) (fun i => degreeLT K (width i))
      (fun a b => Classical.propDecidable (a=b)) (inferInstance : Fintype (Fin hs.length))
      (fun i => Part51PivotBoxes.boxFintype (K := K) (width i))
  let inner : Fintype (degreeLT K n) := Part51PivotBoxes.boxFintype (K := K) n
  exact avg_double_enum_transfer (I' := outer) (J' := inner) (g := fun w x =>
    physicalPivot S Q B F U R D P c (fun i => M i*(w i).1) x.1) (fun _ _ => rfl) he

/-- A fully evaluated good anchored box (no Weyl or collision estimate
is a premise). The remaining premises are degree and prime conditions. -/
theorem actual_anchored_good_box_decay {d m ell : ℕ} (hd : 0 < d)
    (k : ℕ) (M₁ M₂ S Q B F U R D P : K[X]) (c : Fin d → K[X])
    (s₁ s₂ s₀ : Finset K[X]) (hD : D ≠ 0)
    (h₁ : ∀ p ∈ s₁, p ∈ irredSuppK (oddModulus D))
    (h₂ : ∀ p ∈ s₂, p ∈ irredSuppK (oddModulus D))
    (h₀ : ∀ p ∈ s₀, p ∈ irredSuppK (oddModulus D))
    (hS₁ : ∀ p ∈ s₁, multK (oddModulus D) p = 1)
    (hS₂ : ∀ p ∈ s₂, multK (oddModulus D) p = 1)
    (hM₁ : ∀ p ∈ s₁, p ∣ M₁) (hM₂ : ∀ p ∈ s₂, p ∣ M₂)
    (hR : ∀ p ∈ s₀, (crtFactor2K (oddModulus D) p)^2 ∣ R)
    (hd₁₂ : Disjoint s₁ s₂) (hd₁₂₀ : Disjoint (s₁ ∪ s₂) s₀)
    (hp : P ∉ (s₁ ∪ s₂) ∪ s₀)
    (hcover : irredSuppK (oddModulus D) = insert P ((s₁ ∪ s₂) ∪ s₀))
    (hm₁ : M₁.Monic) (hm₂ : M₂.Monic) (hmp₁ : IsCoprime M₁ P) (hmp₂ : IsCoprime M₂ P)
    (hw₁ : ell ≤ m-M₁.natDegree) (hw₂ : ell ≤ m-M₂.natDegree)
    (hPL : ell ≤ P.natDegree) (hm : P.natDegree+ell ≤ m)
    (hPs : multK (oddModulus D) P = 1)
    (hPsq : P ∈ irredSuppK (sqfreePartK (oddModulus D))) (hPm : P.Monic)
    [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] [CharP (AdjoinRoot P) 2]
    (hN : ¬P ∣ (C D.leadingCoeff⁻¹*S)*Q*R) (hDloc : dLocalK P (oddModulus D) ≠ 0)
    (hQ : ¬P ∣ Q) (hRp : ¬P ∣ R) (hc : ¬P ∣ C D.leadingCoeff⁻¹*c ⟨d-1,by omega⟩)
    (e v : ℕ) (hv : 0 < v)
    (hdeg : ∀ x : degreeLT K m, D.natDegree <
      (evenDriver (polyBoxIncl m) S Q B F U R c x).natDegree)
    (hrel : (evenDriver (polyBoxIncl m) S Q B F U R c 0).natDegree = D.natDegree + e + 1)
    (hgap : ∀ h : degreeLT K m, (evenDriver (polyBoxIncl m) S Q B F U R c h -
      evenDriver (polyBoxIncl m) S Q B F U R c 0).natDegree + v ≤
        (evenDriver (polyBoxIncl m) S Q B F U R c 0).natDegree)
    (hlen : Nat.log2 ((2*e-1)/v)+3 < 6+k)
    (N : ℝ) (hq : 2 ≤ (qK K : ℝ)) (hl : 1 ≤ (ell:ℝ))
    (hn : 1+32*(2:ℝ)^d ≤ N) (hk : (2:ℝ)^(6+k) ≤ 16*N/ell)
    (hl2 : 144*N*(Real.log N/Real.log (qK K : ℝ)) ≤ (ell:ℝ)^2) :
    |wAvg (fun x : degreeLT K m =>
      (muK ((evenDriver (polyBoxIncl m) S Q B F U R c x)^2 + X*D^2) : ℝ))| ≤
      2*N^(-(9:ℝ)/4) := by
  let H₁ := polynomialDirections m M₁
  let H₂ := polynomialDirections m M₂
  have hW₁ (p : K[X]) (hp : p ∈ s₁) (z : H₁) : p ∣ polyBoxIncl m z.val :=
    (hM₁ p hp).trans z.2
  have hW₂ (p : K[X]) (hp : p ∈ s₂) (z : H₂) : p ∣ polyBoxIncl m z.val :=
    (hM₂ p hp).trans z.2
  let q : ℝ := qK K
  let err : ℝ := (2:ℝ)^d*2^(6+k)/q^ell
  let W : ℝ := Real.sqrt ((1+2*(2:ℝ)^d*2^(6+k))/q^ell)
  have hq0 : (0:ℝ) ≤ q := (by norm_num : (0:ℝ) ≤ 2).trans hq
  have hpow : q^(-(ell:ℝ)) = (q^ell)⁻¹ := by
    rw [Real.rpow_neg hq0,Real.rpow_natCast]
  have herr : err ≤ (2:ℝ)^d * (2:ℝ)^(6+k) * q^(-(ell:ℝ)) := by
    rw [hpow, ← div_eq_mul_inv]
  have hW : W^2 ≤ (1+2*(2:ℝ)^d*(2:ℝ)^(6+k))*q^(-(ell:ℝ)) := by
    rw [hpow, ← div_eq_mul_inv]
    exact le_of_eq (Real.sq_sqrt (by positivity))
  apply actual_fibre_from_post_pivot (polyBoxIncl m) H₁ H₂ s₁ s₂ s₀ S Q B F U R D P c
    hD h₁ h₂ h₀ hS₁ hS₂ hW₁ hW₂ hR hd₁₂ hd₁₂₀ hp hcover hdeg e v k hv hrel hgap hlen
    q ell N err W hq hl hn hk hl2 herr hW
  let E := oddModulus D
  let u := C D.leadingCoeff⁻¹
  let b₁ := arithmeticBin (polyBoxIncl m) H₁ s₁ (u*S) Q (u^2*B) F U R E (fun j => u*c j) h₁ hW₁
  let b₂ := arithmeticBin (polyBoxIncl m) H₂ s₂ (u*S) Q (u^2*B) F U R E (fun j => u*c j) h₂ hW₂
  have hp' : P ∈ irredSuppK E := by rw [show irredSuppK E = _ from hcover]; exact mem_insert_self _ _
  exact actual_post_pivot_moment hd k b₁ b₂ M₁ M₂ (u*S) Q (u^2*B) F U R E P
    (fun j => u*c j) rfl rfl hm₁ hm₂ hmp₁ hmp₂ hw₁ hw₂ hPL hm (oddModulus_monic hD)
    hp' hPs hPsq hPm hN hDloc hQ hRp hc



end ActualSum

end SuperPolyChar2.Part51Mobius
