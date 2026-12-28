module

public import DirtyBH.DiagonalPlane

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {B : Basis H} {j k : Conf I} {F : Vec I} {p a d C x y z r : ℝ}

theorem plane_scalar (hp : |p| ≤ 1) (ha : |a| ≤ 1)
    (hr : 0 ≤ 1-(p^2+a^2)) (hd : 1-(p^2+a^2) ≤ d^2) (hn : 0 ≤ d) (hs : d ≤ 1)
    (hy : |y| ≤ C) (he : |y-(p^2*x+a^2*y+2*p*a*z)| ≤ 2*d*C) :
    p^2*|y-x| ≤ 2*|z| + 3*d*C := by
  have hc := (abs_nonneg _).trans hy
  have ht : |2*p*a*z| ≤ 2*|z| := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (mul_le_of_le_one_right (by positivity) ha).trans
      (mul_le_of_le_one_right (by norm_num) hp)
  have hu : |(1-(p^2+a^2))*y| ≤ d*C := by
    rw [abs_mul,abs_of_nonneg hr]
    exact mul_le_mul (hd.trans (by nlinarith)) hy (abs_nonneg _) (by linarith)
  rw [← abs_of_nonneg (sq_nonneg p),← abs_mul,abs_le]
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,(abs_le.mp ht).1,
    (abs_le.mp ht).2,(abs_le.mp he).1,(abs_le.mp he).2]

theorem plane_element (B : Basis H) (f F : Vec I) (j k : Conf I) :
    plane B j k f ⬝ᵥ diagonal F *ᵥ plane B j k f =
    mode B f j^2*rotate B.U (diagonal F) j j + mode B f k^2*rotate B.U (diagonal F) k k +
      2*mode B f j*mode B f k*rotate B.U (diagonal F) j k := by
  simp only [B.element,plane,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,diag_swap (B.ket k) (B.ket j)]
  ring

end DirtyBH.Res
