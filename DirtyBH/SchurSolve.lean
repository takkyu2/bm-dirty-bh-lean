module

public import DirtyBH.FullSusc
public import DirtyBH.Geometry

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Barrier

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {D E : Finset I} {x y : I} {u w f b c : I → ℝ} {n : ℕ}

/-- Schur elimination on the indicated sites. Nonpositive pivots
are discarded. The fuel bounds the number of nested eliminations. -/
def solve (J : I → I → ℝ) (u : I → ℝ) : ℕ → Finset I → (I → ℝ) → I → ℝ
  | 0, _, _, _ => 0
  | n+1, D, b, x =>
    if x ∈ D then
      let C := D.erase x
      let h := u x - ∑ j, J x j * solve J u n C (fun i => J i x) j
      (b x + ∑ j, J x j * solve J u n C b j) / max h 0
    else 0

def pivot (J : I → I → ℝ) (u : I → ℝ) (n : ℕ) (D : Finset I) (x : I) :=
  u x - ∑ j, J x j * solve J u n (D.erase x) (fun i => J i x) j

def feed (J : I → I → ℝ) (u : I → ℝ) (n : ℕ) (D : Finset I) (b : I → ℝ) (x : I) :=
  b x + ∑ j, J x j * solve J u n (D.erase x) b j

theorem solve_in (hx : x ∈ D) :
    solve J u (n+1) D b x = feed J u n D b x / max (pivot J u n D x) 0 := by
  rw [solve,ite_eq_left hx]; rfl

theorem solve_out (hx : x ∉ D) : solve J u n D b x = 0 := by
  cases n <;> simp [solve,hx]

theorem solve_nn (hJ : ∀ i j, 0 ≤ J i j) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ solve J u n D b x := by
  induction n generalizing D b x with
  | zero => simp [solve]
  | succ n ih =>
    by_cases hx : x ∈ D
    · rw [solve_in hx,feed]
      exact div_nonneg (add_nonneg (hb x)
        (sum_nonneg fun j _ => mul_nonneg (hJ x j) (ih hb))) (le_max_right _ _)
    rw [solve_out hx]

theorem feed_nn (hJ : ∀ i j, 0 ≤ J i j) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ feed J u n D b x := add_nonneg (hb x)
      (sum_nonneg fun j _ => mul_nonneg (hJ x j) (solve_nn hJ hb))

theorem solve_add (r : ℝ) :
    solve J u n D (fun i => b i + c i*r) x =
      solve J u n D b x + solve J u n D c x * r := by
  induction n generalizing D x with
  | zero => simp [solve]
  | succ n ih =>
    by_cases hx : x ∈ D
    · simp only [solve_in hx,feed,ih,mul_add,← mul_assoc,sum_add_distrib,← sum_mul]
      ring
    simp [solve_out hx]

theorem solve_congr {u' : I → ℝ} (h : ∀ i ∈ D, u i = u' i) :
    solve J u n D b x = solve J u' n D b x := by
  induction n generalizing D b x with
  | zero => rfl
  | succ n ih =>
    by_cases hx : x ∈ D
    · have he : ∀ i ∈ D.erase x, u i = u' i := fun i hi => h i (mem_of_mem_erase hi)
      simp only [solve_in hx,feed,pivot,h x hx,ih he]
    simp [solve_out hx]

@[fun_prop]
theorem solve_meas (J : I → I → ℝ) (n : ℕ) (D : Finset I) (b : I → ℝ) (x : I) :
    Measurable (fun u => solve J u n D b x) := by
  induction n generalizing D b x with
  | zero => exact measurable_const
  | succ n ih =>
    by_cases hx : x ∈ D
    · simp only [solve_in hx,feed,pivot]
      fun_prop
    simp only [solve_out hx]
    exact measurable_const

end DirtyBH.Barrier
