module

public import DirtyBH.BlockedRow

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {f g : Vec I} {q : ℝ} {v : I → ℝ} {B : Basis (ham v μ J)}
    {i j : Conf I} {x : I}

def noneOn (I : Type) : Conf I := fun _ => false
def oneOn (x : I) : Conf I := Function.update (noneOn I) x true

def oneVec (w : I → ℝ) : Vec I :=
  fun m => if mass m = 1 then ∑ x, pop m x * w x else 0

@[simp] theorem charge_one (x : I) : mass (oneOn x) = 1 := by
  rw [mass,sum_eq_single_of_mem x (mem_univ _)]
  · simp [oneOn,pop]
  intro i _ hi
  simp [oneOn,pop,hi,noneOn]

omit [DecidableEq I] in
theorem one_sector (w : I → ℝ) : inSector (oneVec w) 1 := by
  intro m hm
  exact of_not_not fun he => hm (by simp [oneVec,he])

theorem one_entry (w : I → ℝ) (x : I) : oneVec w (oneOn x) = w x := by
  rw [oneVec,ite_eq_left (charge_one _),sum_eq_single_of_mem x (mem_univ _)]
  · simp [oneOn,pop]
  intro i _ hi
  simp [oneOn,pop,hi,noneOn]

theorem row_zero (f : Vec I) (x : I) : rowAt f (noneOn I) x = f (oneOn x) := by
  simp [rowAt,lower,oneOn,mulVec,dotProduct,noneOn]

theorem inSector.empty (h : inSector f 1) (m : Conf I) (hm : m ≠ noneOn I) :
    rowAt f m = 0 := by
  funext x
  change ∑ n, lower x m n * f n = 0
  refine sum_eq_zero fun n _ => ?_
  by_contra he
  have hn := mass_lower (left_ne_zero_of_mul he)
  have h' := h n (right_ne_zero_of_mul he)
  exact hm (mass_zero (by linarith))

theorem one_rows (w : I → ℝ) : rowAt (oneVec w) (noneOn I) = w :=
  funext fun x => (row_zero _ _).trans (one_entry w x)

omit [DecidableEq I] in
@[simp] theorem siteNorm_zero : siteNorm (0 : I → ℝ) = 0 := by simp [siteNorm]

omit [DecidableEq I] in
@[simp] theorem siteForm_zero (a : I → ℝ) (J : I → I → ℝ) :
    siteForm a J 0 = 0 := by simp [siteForm]

theorem one_norm (w : I → ℝ) : oneVec w ⬝ᵥ oneVec w = siteNorm w := by
  have h := (one_sector w).rows
  rw [one_mul,sum_eq_single_of_mem (noneOn I) (mem_univ _),one_rows] at h
  · exact h.symm
  intro m _ hm
  rw [(one_sector w).empty m hm,siteNorm_zero]

theorem First.variational (h : First B 1 i) (w : I → ℝ) :
    0 ≤ siteForm (detune v μ (B.e i)) J w := by
  have he := deficit_rows v μ J (B.e i) (oneVec w)
  rw [sum_eq_single_of_mem (noneOn I) (mem_univ _),one_rows,← sum_rows,
    (one_sector w).rows,one_mul] at he
  · rw [he]
    exact sub_nonneg.mpr (h.energy (one_sector w))
  intro m _ hm
  rw [(one_sector w).empty m hm,siteForm_zero]

end DirtyBH.Res
