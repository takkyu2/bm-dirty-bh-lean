module

public import DirtyBH.CrossPT

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {i j : Conf I} {B : Basis H} {A D : Mat I} {E u : ℝ}

def occ (B : Basis H) (x : I) (i j : Conf I) := rotate B.U (hop x x) i j

theorem occ_comm (B : Basis H) (x : I) (i j : Conf I) : occ B x i j = occ B x j i := by
  change rotate _ _ _ _ = (rotate B.U (hop x x))ᵀ i j
  rw [← rotate_trans B.orth]
  simp [hop]

theorem mag_line (B : Basis H) (A : Mat I) (i : Conf I) :
    ∑ k, (rotate B.U A i k)^2 = rotate B.U (A*Aᵀ) i i := by
  rw [rotate_mul,rotate_trans B.orth,Matrix.mul_apply]
  simp [sq]

theorem source_in (B : Basis H) (x : I) (i : Conf I) :
    ∑ k, source B x k i ^ 2 = density B x i := by
  simpa only [rotate_trans B.orth,transpose_transpose,transpose_apply,density,hop,source]
    using mag_line B (lower x)ᵀ i

theorem source_out (B : Basis H) (x : I) (i : Conf I) :
    ∑ k, source B x i k ^ 2 = 1 - density B x i := by
  unfold source
  rw [mag_line,eq_sub_of_add_eq (anticom x)]
  simp [density,hop,rotate,Matrix.mul_sub,Matrix.sub_mul,mul_assoc]

theorem density_mem (B : Basis H) (x : I) (i : Conf I) :
    density B x i ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · rw [← source_in]
    exact sum_nonneg fun _ _ => sq_nonneg _
  · rw [← sub_nonneg,← source_out]
    exact sum_nonneg fun _ _ => sq_nonneg _

theorem occ_norm (B : Basis H) (x : I) (i : Conf I) :
    ∑ k, occ B x i k ^ 2 = density B x i := by
  have hx : hop x x * (hop x x)ᵀ = hop x x := by
    rw [hop,occupied,diagonal_transpose,diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun m => by unfold pop; split <;> simp)
  unfold occ
  rw [mag_line,hx]
  rfl

theorem Basis.hot_sum (B : Basis H) (A D : Mat I) (E u : ℝ) (i j : Conf I) :
    rotate B.U (A * hot0 H E u * Dᵀ) i j = ∑ k,
      rotate B.U A i k * rotate B.U D j k * Real.exp (-u*(B.e k-E)) := by
  have h : rotate B.U (hot0 H E u) = diagonal
      (fun i => Real.exp (-u*(B.e i-E))) := by simp [hot0_form B,rotate,mul_assoc]
  rw [rotate_mul,rotate_mul,h,rotate_trans B.orth,Matrix.mul_apply]
  exact sum_congr rfl fun k _ => by rw [mul_diagonal,transpose_apply,mul_right_comm]

theorem greens_sum (B : Basis H) (x : I) (E u : ℝ) (i : Conf I) :
    greens B (hot0 H E u) x i =
      ∑ k, source B x i k^2 * Real.exp (-u*(B.e k-E)) := by
  simp only [greens,B.hot_sum,sq,source]

theorem removal_sum (B : Basis H) (x : I) (E u : ℝ) (i : Conf I) :
    removeGreen B (hot0 H E u) x i =
      ∑ k, source B x k i^2 * Real.exp (-u*(B.e k-E)) := by
  simpa only [source,removeGreen,rotate_trans B.orth,transpose_transpose,transpose_apply,sq]
    using B.hot_sum (lower x)ᵀ (lower x)ᵀ E u i i

theorem qPlus_sum (B : Basis H) (x : I) (E u : ℝ) (i j : Conf I) :
    qPlus B (hot0 H E u) x i j =
      ∑ k, occ B x j k * source B x i k * Real.exp (-u*(B.e k-E)) :=
  B.hot_sum (hop x x) (lower x) E u j i

theorem qMinus_sum (B : Basis H) (x : I) (E u : ℝ) (i j : Conf I) :
    qMinus B (hot0 H E u) x i j =
      ∑ k, occ B x i k * source B x k j * Real.exp (-u*(B.e k-E)) := by
  have ht : (hop x x)ᵀ = hop x x := by simp [hop]
  simpa only [occ,source,qMinus,rotate_trans B.orth,ht,transpose_apply,mul_comm]
    using B.hot_sum (lower x)ᵀ (hop x x) E u j i

theorem source_charge (B : Basis H) (x : I) (h : source B x i j ≠ 0) :
    B.q j = B.q i + 1 := by
  linarith only [B.jump_rot (show jump (-1) (lower x) from bit_jump x false) h]

end DirtyBH.Res
