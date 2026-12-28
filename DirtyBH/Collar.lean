module

public import DirtyBH.Removal

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {v : I → ℝ} {B : Basis (ham v μ J)} {i : Conf I} {E d R : ℝ}

theorem removal_energy (B : Basis (ham v μ J)) (i : Conf I) (x : I) :
    let f := lower x *ᵥ B.ket i
    f ⬝ᵥ ham v μ J *ᵥ f =
      B.e i*density B x i - (v x-μ)*density B x i +
        ∑ y, J x y * rotate B.U (hop x y) i i := by
  have he : B.ket i ⬝ᵥ ((lower x)ᵀ * ham v μ J * lower x) *ᵥ B.ket i =
      (lower x *ᵥ B.ket i) ⬝ᵥ ham v μ J *ᵥ (lower x *ᵥ B.ket i) := by
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  have hh : rotate B.U (ham v μ J) = diagonal B.e := by
    rw [rotate,B.left]
    simp [mul_assoc]
  dsimp only
  rw [← he,← B.element,remove_identity]
  have hl (A C M : Mat I) :
      rotate B.U (A-C+M) = rotate B.U A - rotate B.U C + rotate B.U M :=
    by simp only [rotate,Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul]
  rw [hl,rotate_mul,hh,Matrix.add_apply,Matrix.sub_apply,mul_diagonal]
  simp only [density,rotate,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem lowered_norm (B : Basis H) (x : I) (i : Conf I) :
    (lower x *ᵥ B.ket i) ⬝ᵥ (lower x *ᵥ B.ket i) = density B x i := by
  rw [density,hop,B.element,← mulVec_mulVec,dotProduct_mulVec (B.ket i),vecMul_transpose]

theorem hop_size (B : Basis H) (i : Conf I) (x y : I) :
    |rotate B.U (hop x y) i i| ≤ Real.sqrt (density B x i)*Real.sqrt (density B y i) := by
  rw [hop,B.element,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  apply dot_limit _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · rw [Real.sq_sqrt (density_mem _ _ _).1,lowered_norm]
  · rw [Real.sq_sqrt (density_mem _ _ _).1,lowered_norm]

theorem collar_step {dist : I → I → ℕ} (g : Layout dist J t)
    (hE : ∀ k, E ≤ B.e k) (hr : 0 ≤ R) (ht : 0 < t)
    (x : I) (hx : B.e i - E + 8*t ≤ v x - μ)
    (hn : ∀ y, J x y ≠ 0 → Real.sqrt (density B y i) ≤ R) :
    Real.sqrt (density B x i) ≤ R/2 := by
  let m := Real.sqrt (density B x i)
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have he : m^2 = density B x i := Real.sq_sqrt (density_mem _ _ _).1
  have hf : (∑ y, J x y * rotate B.U (hop x y) i i) ≤ 4*t*(m*R) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (g.weight x) (mul_nonneg hm hr))
    rw [sum_mul]
    refine sum_le_sum fun y _ => ?_
    rw [g.symm y x]
    by_cases h : J x y = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((hop_size B i x y).trans
      (mul_le_mul_of_nonneg_left (hn y h) hm))) (g.nn _ _)
  have hl := bottom_ray B (lower x *ᵥ B.ket i) hE
  rw [lowered_norm,removal_energy] at hl
  rcases hm.eq_or_lt with hm'|hm'
  · exact hm'.ge.trans (div_nonneg hr (by norm_num))
  apply le_of_mul_le_mul_left _ (show 0 < 8*t*m by positivity)
  change 8*t*m*m ≤ _
  have hu := mul_le_mul_of_nonneg_right hx (density_mem B x i).1
  rw [← he] at hl hu
  linarith only [hl,hf,hu]

end DirtyBH.Res
