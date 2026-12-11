import SuperPolyChar2.Part56DegreeInterface
import Mathlib.Data.Int.Basic

/-! # From the degree parallelogram to the required Hasse quadratic form -/
namespace SuperPolyChar2.Part56DegreeParallelogram

private theorem natural_quadratic (f : ℤ → ℤ) (c : ℤ)
    (step : ∀ i : ℤ, f (i+1)+f (i-1)=2*f i+2*c) (n : ℕ) :
    f n = c*(n:ℤ)^2+(f 1-f 0-c)*n+f 0 := by
  let g (i : ℤ) := c*i^2+(f 1-f 0-c)*i+f 0
  have gst (i : ℤ) : g (i+1)+g (i-1)=2*g i+2*c := by dsimp [g]; ring
  have H (k : ℕ) : f k=g k ∧ f ((k:ℤ)+1)=g ((k:ℤ)+1) := by
    induction k with
    | zero => constructor <;> simp [g]
    | succ k ih =>
      rw [Nat.cast_succ]
      refine ⟨ih.2,?_⟩
      have a := step ((k:ℤ)+1)
      have b := gst ((k:ℤ)+1)
      rw [add_sub_cancel_right,ih.1,ih.2] at a
      rw [add_sub_cancel_right] at b
      linarith
  exact (H n).1

/-- Exact discrete quadratic form from the one-dimensional degree
recurrence, including negative multipliers. -/
theorem integer_quadratic (f : ℤ → ℤ) (c : ℤ)
    (step : ∀ i : ℤ, f (i+1)+f (i-1)=2*f i+2*c) (n : ℤ) :
    f n = c*n^2+(f 1-f 0-c)*n+f 0 := by
  obtain ⟨j,rfl|rfl⟩ := Int.eq_nat_or_neg n
  · exact natural_quadratic f c step j
  · have rev (i : ℤ) :
      f (-(i+1))+f (-(i-1))=2*f (-i)+2*c := by
      rw [show -(i+1)=(-i)-1 by ring, show -(i-1)=(-i)+1 by ring,add_comm]
      exact step (-i)
    have H := natural_quadratic (fun i => f (-i)) c rev j
    rw [neg_zero] at H
    have e : f (-1)=2*f 0+2*c-f 1 := by
      have L := step 0
      norm_num only [zero_add,zero_sub] at L
      omega
    rw [e] at H
    rw [H]
    ring

/-- No additional estimate or identification of a degree is hidden here:
the two coordinate step cases of the actual degree parallelogram suffice
to recover the form from the identity, Frobenius, and Frobenius−1 degrees. -/
theorem degree_form_of_steps (D : ℤ → ℤ → ℤ) (q N : ℤ)
    (d0 : D 0 0=0) (d1 : D 1 0=1) (dq : D 0 1=q) (dm : D 1 (-1)=N)
    (row : ∀ m n : ℤ, D (m+1) n + D (m-1) n = 2*D m n+2)
    (col : ∀ m n : ℤ, D m (n+1) + D m (n-1) = 2*D m n+2*q) :
    ∀ m n : ℤ, D m n=m^2+(q+1-N)*m*n+q*n^2 := by
  have B (m : ℤ) : D m 0=m^2 := by
    have h := integer_quadratic (fun m => D m 0) 1
      (by simpa using fun i => row i 0) m
    simpa [d0,d1] using h
  have t : D 1 1=2+2*q-N := by
    have h := col 1 0
    norm_num only [zero_add,zero_sub,d1,dm] at h
    omega
  have C (m : ℤ) : D m 1=m^2+(q+1-N)*m+q := by
    have h := integer_quadratic (fun m => D m 1) 1
      (by simpa using fun i => row i 1) m
    rw [h,dq,t]
    ring
  intro m n
  have h := integer_quadratic (D m) q (col m) n
  rw [h,B,C]
  ring

open Part56KloostermanCurve in
/-- Analytic discriminant export from a genuine nonnegative degree
function, once its two parallelogram steps have been constructed. -/
theorem kloosterman_bound_of_degree_steps {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {a : K} (ha : a≠0) (b : K) (D : ℤ → ℤ → ℤ) (nn : ∀ m n, 0≤D m n)
    (d0 : D 0 0=0) (d1 : D 1 0=1) (dq : D 0 1=Fintype.card K)
    (dm : D 1 (-1)=ellipticCount (a*b))
    (row : ∀ m n : ℤ, D (m+1) n+D (m-1) n=2*D m n+2)
    (col : ∀ m n : ℤ, D m (n+1)+D m (n-1)=2*D m n+2*(Fintype.card K:ℤ)) :
    |(kloosterman a b:ℝ)|≤2*Real.sqrt (Fintype.card K:ℝ) :=
  Part56DegreeInterface.kloosterman_bound_of_degree_form ha b D nn
    (degree_form_of_steps D _ _ d0 d1 dq dm row col)

end SuperPolyChar2.Part56DegreeParallelogram
#print axioms SuperPolyChar2.Part56DegreeParallelogram.degree_form_of_steps
#print axioms SuperPolyChar2.Part56DegreeParallelogram.kloosterman_bound_of_degree_steps
