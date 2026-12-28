module

public import DirtyBH.Obstacle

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

/-- The height at the first vertex outside the comparison set is one. -/
def drain (J : I → I → ℝ) (D : Finset I) (i : I) :=
  ∑ j, if j ∈ D then 0 else edgeScale J i j

theorem drain_nn (J : I → I → ℝ) (D : Finset I) (i : I) : 0 ≤ drain J D i :=
  sum_nonneg fun _ _ => by split; exact le_rfl; exact edgeScale_nn ..

theorem frac_four {q : ℝ} (hq : 0 ≤ q) : frac q ^ 4 = q^3 := by
  rw [frac,← Real.rpow_natCast _ 4,← Real.rpow_mul hq,
    show (3/4:ℝ)*(4:ℕ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]

theorem frac_edge : 4*frac (1/850) ≤ 1/39 := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by norm_num)
  rw [mul_pow,frac_four (by norm_num)]
  norm_num

theorem frac_guard (h : ∀ j ∉ D, 1 ≤ w j) (hw : ∀ j, 0 ≤ w j) :
    chargeUp (edgeScale J) (drain J D) (fun j => if j ∈ D then w j else 0) x ≤
      (∑ j ∈ mates J x, w j)/39 := by
  unfold chargeUp drain
  have hh := frac_sum (I := I) (fun j => if j ∈ D then 0 else edgeScale J x j)
    (fun _ => by split; exact le_rfl; exact edgeScale_nn ..)
  refine (mul_le_mul_of_nonneg_left (add_le_add_left hh _) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [← sum_add_distrib,mul_sum,div_eq_mul_one_div,mates,sum_filter,sum_mul]
  refine sum_le_sum fun j _ => ?_
  by_cases he : J x j ≠ 0
  · by_cases hj : j ∈ D
    · simp only [hj,ite_true,frac_zero,zero_add,edgeScale,ite_eq_left he]
      rw [← mul_assoc,mul_comm (w j)]
      exact mul_le_mul_of_nonneg_right frac_edge (hw _)
    · simp only [hj,ite_false,edgeScale,ite_eq_left he,mul_zero,add_zero]
      exact frac_edge.trans (le_mul_of_one_le_left (by norm_num) (h j hj))
  · simp [he,edgeScale,frac_zero]

end DirtyBH.Barrier
