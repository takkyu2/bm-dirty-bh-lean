module

public import DirtyBH.Orientation

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {B : Basis H} {i j k : Conf I} {f g F : Vec I} {d C : ℝ}

theorem diag_size (hf : ∀ m, |F m| ≤ C) (g : Vec I) :
    (diagonal F *ᵥ g) ⬝ᵥ (diagonal F *ᵥ g) ≤ C^2 * (g ⬝ᵥ g) := by
  rw [dot_sq,dot_sq,mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [mulVec_diagonal,mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hf m).trans (le_abs_self _))) (sq_nonneg _)

theorem diag_bounded (hf : ∀ m, |F m| ≤ C) (hc : 0 ≤ C)
    {a b : ℝ} (hu : f ⬝ᵥ f ≤ a^2) (hv : g ⬝ᵥ g ≤ b^2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : |f ⬝ᵥ diagonal F *ᵥ g| ≤ a*(C*b) := by
  apply dot_limit hu _ ha (mul_nonneg hc hb)
  rw [mul_pow]
  exact (diag_size hf _).trans (mul_le_mul_of_nonneg_left hv (sq_nonneg _))

theorem diag_swap (f g F : Vec I) :
    f ⬝ᵥ diagonal F *ᵥ g = g ⬝ᵥ diagonal F *ᵥ f := by
  rw [dotProduct_mulVec,← mulVec_transpose,diagonal_transpose,dotProduct_comm]

theorem diag_change (hf : ∀ m, |F m| ≤ C) (hc : 0 ≤ C)
    (hu : f ⬝ᵥ f ≤ 1) (hv : g ⬝ᵥ g ≤ 1) (hd : 0 ≤ d) (hn : (f-g) ⬝ᵥ (f-g) ≤ d^2) :
    |f ⬝ᵥ diagonal F *ᵥ f - g ⬝ᵥ diagonal F *ᵥ g| ≤ 2*d*C := by
  have a := diag_bounded hf hc hn (b := 1) (by simpa using hu) hd zero_le_one
  have b := diag_bounded hf hc hn (b := 1) (by simpa using hv) hd zero_le_one
  rw [sub_dotProduct,diag_swap g f] at a
  rw [sub_dotProduct] at b
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp b).1,(abs_le.mp b).2]

theorem diag_abs (f F : Vec I) :
    absolute f ⬝ᵥ diagonal F *ᵥ absolute f = f ⬝ᵥ diagonal F *ᵥ f := by
  simp only [dotProduct,mulVec_diagonal,absolute]
  exact sum_congr rfl fun m _ => by rw [mul_left_comm,← sq,sq_abs,sq,mul_left_comm]

def plane (B : Basis H) (j k : Conf I) (f : Vec I) :=
  mode B f j • B.ket j + mode B f k • B.ket k

theorem plane_sq (B : Basis H) (hn : k ≠ j) (f : Vec I) :
    plane B j k f ⬝ᵥ plane B j k f = mode B f j^2 + mode B f k^2 := by
  simp [plane,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    B.orthogonal,hn,Ne.symm hn,sq]

theorem plane_err (B : Basis H) (hn : k ≠ j) (f : Vec I) :
    (f-plane B j k f) ⬝ᵥ (f-plane B j k f) = f ⬝ᵥ f - (mode B f j^2 + mode B f k^2) := by
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,plane_sq B hn,dotProduct_comm f (plane _ _ _ _)]
  simp only [plane,add_dotProduct,smul_dotProduct,smul_eq_mul,mode]
  ring

end DirtyBH.Res
