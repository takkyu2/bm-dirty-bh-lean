module

public import DirtyBH.AxisPoint

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {n k m R A L : ℕ} {x : Patch n} {a : Bool} {τ : ℝ}

def points (a : Bool) (n R L : ℕ) : Fin (L+1) → Patch (n+1) :=
  sample (axisPoint a (n+1)) (8*R)

def rowCells (a : Bool) (n R L A : ℕ) :=
  cellsAt (localD _) (points a n R L) A

def rowBuffer (a : Bool) (n R L A : ℕ) :=
  halo (localD _) (points a n R L) A

structure Fit (n R L A k : ℕ) : Prop where
  thick : k < A
  short : A ≤ R
  pos : 0 < L
  inner : L*(8*R)+2*A < len n

variable (f : Fit n R L A k)

include f in
theorem Fit.room (i : Fin (L+1)) : i.val*(8*R)+2*A < len n := by
  have he := Nat.mul_le_mul_right (8*R) (Nat.le_of_lt_succ i.isLt)
  have hh := f.inner
  omega

include f in
theorem Fit.space : L*(8*R) < len (n+1) :=
  lt_of_lt_of_le ((Nat.le_add_right _ _).trans_lt f.inner) (len_mono n)

include f in
theorem Fit.onRay (a : Bool) : onRay (localD _) (root _) (points a n R L) R := by
  intro i
  exact axis_rad ((Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)).trans_lt f.space) _

include f in
theorem Fit.positions (a : Bool) :
    ∃ l, (∀ i ∈ rowCells a n R L A 0, lever a n i ≤ l) ∧
      ∀ j, j ≠ 0 → ∀ i ∈ rowCells a n R L A j, l+1 ≤ lever a n i := by
  refine ⟨2*A,?_,?_⟩
  · intro i hi
    simpa using (lever_range a (f.room 0) i (mem_ball.mp hi)).2
  intro j hj i hi
  have hh := (lever_range a (f.room j) i (mem_ball.mp hi)).1
  have hz : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr (fun he => hj (Fin.ext he))
  have he := Nat.mul_le_mul_right (8*R) hz
  apply le_trans _ hh
  have hm : (4:ℝ)*A+1 ≤ ((j.val*(8*R):ℕ):ℝ) := by
    have := f.thick
    have := f.short
    exact_mod_cast (show 4*A+1 ≤ j.val*(8*R) by omega)
  linarith

end DirtyBH.Res
