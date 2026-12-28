module

public import DirtyBH.Mixing
public import DirtyBH.Packing

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {K : Mat I}

/-- Real entries in two (possibly different) eigenbases. -/
def between (B : Basis H) (C : Basis K) (A : Mat I) :=
  (↑B.U⁻¹ : Mat I) * A * C.U.val

def overlap (B : Basis H) (C : Basis K) := (↑B.U⁻¹ : Mat I) * C.U.val

theorem Basis.left (B : Basis H) :
    (↑B.U⁻¹ : Mat I) * H = diagonal B.e * (↑B.U⁻¹ : Mat I) := by
  conv_lhs => rhs; rw [B.form]
  simp [mul_assoc]

theorem Basis.right (B : Basis H) :
    H * B.U.val = B.U.val * diagonal B.e := by
  conv_lhs => lhs; rw [B.form]
  simp [mul_assoc]

theorem overlap_trans (B : Basis H) (C : Basis K) :
    (overlap B C)ᵀ = overlap C B := by
  rw [overlap,overlap,B.orth,C.orth,transpose_mul,transpose_transpose]

theorem between_trans (B : Basis H) (C : Basis K) (A : Mat I) :
    (between B C A)ᵀ = between C B Aᵀ := by
  rw [between,between,B.orth,C.orth,transpose_mul,transpose_mul,transpose_transpose,mul_assoc]

theorem between_left (B : Basis H) (C : Basis K) (A : Mat I) :
    between B C A = rotate B.U A * overlap B C := by
  simp [between,rotate,overlap,mul_assoc]

theorem between_right (B : Basis H) (C : Basis K) (A : Mat I) :
    between B C A = overlap B C * rotate C.U A := by
  simp [between,rotate,overlap,mul_assoc]

theorem overlap_same (B : Basis H) : overlap B B = 1 := B.U.inv_val

theorem overlap_orth (B : Basis H) (C : Basis K) (i j : Conf I) :
    ∑ k, overlap B C k i * overlap B C k j = if i = j then 1 else 0 := by
  have h : (overlap B C)ᵀ * overlap B C = 1 := by
    rw [overlap_trans]; simp [overlap,mul_assoc]
  have he := congrArg (fun M : Mat I => M i j) h
  simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply] using he

theorem overlap_norm (B : Basis H) (C : Basis K) (i : Conf I) :
    ∑ k, (overlap B C k i)^2 = 1 := by simpa [sq] using overlap_orth B C i i

theorem overlap_charge (B : Basis H) (C : Basis K) {i j : Conf I}
    (h : overlap B C i j ≠ 0) : B.q i = C.q j := by
  rw [overlap,B.orth,Matrix.mul_apply] at h
  obtain ⟨m,_,hm⟩ := exists_ne_zero_of_sum_ne_zero h
  exact (B.sector m i (left_ne_zero_of_mul hm)).symm.trans (C.sector m j (right_ne_zero_of_mul hm))

theorem comparison (B : Basis H) (C : Basis K) (i j : Conf I) :
    (C.e j-B.e i)*overlap B C i j = between B C (K-H) i j := by
  have hd : between B C (K-H) =
      overlap B C * diagonal C.e - diagonal B.e * overlap B C := by
    rw [between,Matrix.mul_sub,Matrix.sub_mul,B.left,mul_assoc _ K,C.right,
      ← mul_assoc (↑B.U⁻¹ : Mat I),mul_assoc (diagonal _)]
    rfl
  rw [hd,Matrix.sub_apply,mul_diagonal,diagonal_mul]
  ring

theorem overlap_transform (B : Basis H) (C : Basis K) (A : Mat I) (i j : Conf I) :
    rotate C.U A i j = ∑ k, ∑ l, overlap B C k i * rotate B.U A k l * overlap B C l j := by
  have he : rotate C.U A = overlap C B * rotate B.U A * overlap B C := by
    simp [rotate,overlap,mul_assoc]
  rw [he,← overlap_trans B C,Matrix.mul_apply]
  simp only [Matrix.mul_apply,transpose_apply,Finset.sum_mul]
  exact sum_comm

theorem overlap_average (B : Basis H) (C : Basis K) (i : Conf I) :
    rotate C.U H i i = ∑ k, B.e k * (overlap B C k i)^2 := by
  have he : rotate C.U H = (overlap B C)ᵀ * diagonal B.e * overlap B C := by
    rw [overlap_trans,rotate,overlap,overlap]
    conv_lhs => lhs; rhs; rw [B.form]
    simp only [mul_assoc]
  rw [he,Matrix.mul_apply]
  exact sum_congr rfl fun k _ => by rw [mul_diagonal,transpose_apply]; ring

end DirtyBH.Res
