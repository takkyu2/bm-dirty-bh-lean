module

public import DirtyBH.DefectSwap

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {E G N : ℝ} {B : Basis H}

theorem trace_cell (A : Mat I) (m n : Conf I) : trace (A * cell m n) = A n m := by
  simp [trace,Matrix.mul_apply,cell,mul_ite]

theorem cell_trace (A : Mat I) (m n : Conf I) :
    trace (A * cell n m * A * cell m n) = A n n * A m m := by
  rw [trace_cell,Matrix.mul_apply]
  simp [Matrix.mul_apply,cell,mul_ite,ite_mul]

theorem defect_cell (H : Mat I) (m n : Conf I) (u : ℝ) :
    defect H (cell m n) (cell n m) u =
      heat H u n n * heat H u m m * part H (u+u) - heat H (u+u) m n * heat H (u+u) n m := by
  rw [defect,tr2,cell_trace,trace_cell,trace_cell]

theorem charged.entry (h : charged B E N G) (hh : ∀ u, 0 ≤ u → Apply univ (hot H H u) 0)
    (m n : Conf I) :
    dominated (4*E+G) (defect H (cell m n) (cell n m)) := by
  rcases le_total (mass n) (mass m) with hn|hm
  · exact h.defect_le hh (word.cellOp m n) (word.cellOp n m) (by simp [cell]) hn
  have he : defect H (cell m n) (cell n m) = defect H (cell n m) (cell m n) := by
    funext u
    rw [defect_cell,defect_cell,mul_comm (heat H u n n),mul_comm (heat H (u+u) m n)]
  rw [he]
  exact h.defect_le hh (word.cellOp n m) (word.cellOp m n) (by simp [cell]) hm

def remainder (H : Mat I) (u : ℝ) :=
  part H u * part H u * part H (u+u) - part H ((u+u)+(u+u))

theorem charged.remainder_le (h : charged B E N G) (hh : ∀ u, 0 ≤ u → Apply univ (hot H H u) 0) :
    dominated (4*E+G) (remainder H) := by
  have he : remainder H = fun u => ∑ m, ∑ n, defect H (cell m n) (cell n m) u := by
    funext u
    simp only [defect_cell,sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum]
    unfold remainder part
    rw [← heat_mul H (u+u) (u+u)]
    simp only [trace,diag_apply,Matrix.mul_apply]
  rw [he]
  exact dominated.sum _ fun m => dominated.sum _ fun n => h.entry hh m n

end DirtyBH.Res
