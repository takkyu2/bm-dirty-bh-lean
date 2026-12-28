module

public import DirtyBH.Duhamel

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire


open scoped Matrix.Norms.Operator
open NormedSpace intervalIntegral

variable {α : Type} [Fintype α] [DecidableEq α]

theorem exp_shift (A : Sq α) (r : ℝ) :
    exp (r • (1 : Sq α) + A) = Real.exp r • exp A := by
  have h : Commute (r • (1 : Sq α)) A := (Commute.one_left A).smul_left r
  rw [Matrix.exp_add_of_commute _ _ h]
  have he := NormedSpace.map_exp (algebraMap ℝ (Sq α)) (continuous_algebraMap _ _) r
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at he
  erw [← he, Real.exp_eq_exp_ℝ, smul_mul_assoc,one_mul]

theorem exp_time_shift (A : Sq α) (r x : ℝ) :
    exp (x • (r • (1 : Sq α) + A)) = Real.exp (x*r) • exp (x • A) := by
  rw [smul_add,smul_smul,exp_shift]

theorem off_shift (A B : Sq α) (r x : ℝ) :
    offExp (x • (r • (1 : Sq α) + A)) (x • B) =
      Real.exp (x*r) • offExp (x • A) (x • B) := by
  have h : tri (r • (1 : Sq α) + A) B = r • (1 : Sq (α ⊕ α)) + tri A B := by
    rw [← fromBlocks_one,fromBlocks_smul]
    simp [tri,fromBlocks_add]
  unfold offExp
  rw [← tri_scale,h,exp_time_shift,tri_scale]
  rfl

variable {I : Type} [Fintype I] [DecidableEq I] {D : Finset I} {A B : Twin I}

theorem Apply.shifted {r : ℝ} (h : Apply D (r • (1 : Twin I) + A) B) {u : ℝ} (hu : 0 ≤ u) :
    Apply D (NormedSpace.exp (u • A)) (∫ x in (0:ℝ)..u, insertHeat A B u x) := by
  rw [← duhamel]
  have hp := Apply.scale (inv_nonneg.mpr (Real.exp_pos (u*r)).le) (Apply.exp (Apply.scale hu h))
  rw [exp_time_shift,off_shift,inv_smul_smul₀ (Real.exp_pos _).ne',
    inv_smul_smul₀ (Real.exp_pos _).ne'] at hp
  exact hp

end DirtyBH.Wire
