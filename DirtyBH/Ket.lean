module

public import DirtyBH.Transport

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

abbrev Vec (I : Type) := Conf I → ℝ

def Basis.ket (B : Basis H) (j : Conf I) : Vec I := B.U.val.col j

def inSector (v : Vec I) (q : ℝ) := ∀ m, v m ≠ 0 → mass m = q

def mode (B : Basis H) (v : Vec I) (j : Conf I) := B.ket j ⬝ᵥ v

variable {B : Basis H} {i j : Conf I} {f g : Vec I} {q : ℝ}

theorem dot_sq (f : Vec I) : f ⬝ᵥ f = ∑ m, f m^2 := by simp [dotProduct,sq]

theorem dot_nn (f : Vec I) : 0 ≤ f ⬝ᵥ f := by
  rw [dot_sq]; exact sum_nonneg fun _ _ => sq_nonneg _

theorem dot_cs (f g : Vec I) : (f ⬝ᵥ g)^2 ≤ (f ⬝ᵥ f)*(g ⬝ᵥ g) := by
  rw [dot_sq,dot_sq]; exact sum_mul_sq_le_sq_mul_sq univ f g

theorem dot_limit {a b : ℝ} (hf : f ⬝ᵥ f ≤ a^2) (hg : g ⬝ᵥ g ≤ b^2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : |f ⬝ᵥ g| ≤ a*b := by
  apply le_of_sq_le_sq _ (mul_nonneg ha hb)
  rw [sq_abs,mul_pow]
  exact (dot_cs f g).trans (mul_le_mul hf hg (dot_nn _) (sq_nonneg _))

theorem Basis.fixed (B : Basis H) (i : Conf I) : inSector (B.ket i) (B.q i) :=
  fun m h => B.sector m i h

theorem Basis.orthogonal (B : Basis H) (i j : Conf I) :
    B.ket i ⬝ᵥ B.ket j = if i = j then 1 else 0 := by
  have h := congrArg (fun A : Mat I => A i j) B.U.inv_val
  change ((↑B.U⁻¹ : Mat I)*B.U.val) i j = (1 : Mat I) i j at h
  rw [B.orth,Matrix.mul_apply,Matrix.one_apply] at h
  exact h

@[simp] theorem Basis.normal (B : Basis H) (i : Conf I) :
    B.ket i ⬝ᵥ B.ket i = 1 := by simp [B.orthogonal]

theorem Basis.eigen (B : Basis H) (i : Conf I) :
    H *ᵥ B.ket i = B.e i • B.ket i := by
  funext m
  have h := congrArg (fun A : Mat I => A m i) B.right
  rw [mul_diagonal,mul_comm] at h
  exact h

@[simp] theorem Basis.energy (B : Basis H) (i : Conf I) :
    B.ket i ⬝ᵥ H *ᵥ B.ket i = B.e i := by
  rw [B.eigen,dotProduct_smul,B.normal,smul_eq_mul,mul_one]

theorem Basis.element (B : Basis H) (A : Mat I) (i j : Conf I) :
    rotate B.U A i j = B.ket i ⬝ᵥ A *ᵥ B.ket j := by
  rw [rotate,mul_assoc,B.orth,Matrix.mul_apply]
  rfl

theorem mode_left (B : Basis H) (f : Vec I) : f ᵥ* B.U.val = mode B f := by
  funext i
  rw [mode,dotProduct_comm]
  rfl

theorem mode_right (B : Basis H) (f : Vec I) : (↑B.U⁻¹ : Mat I) *ᵥ f = mode B f := by
  rw [B.orth,mulVec_transpose,mode_left]

theorem parseval (B : Basis H) (f g : Vec I) :
    f ⬝ᵥ g = ∑ k, mode B f k * mode B g k := by
  change _ = mode B f ⬝ᵥ mode B g
  rw [← mode_left,← mode_right,← dotProduct_mulVec,mulVec_mulVec]
  simp

theorem mode_norm (B : Basis H) (f : Vec I) :
    ∑ k, mode B f k ^ 2 = f ⬝ᵥ f := by simpa [sq] using (parseval B f f).symm

theorem energy_sum (B : Basis H) (f : Vec I) :
    f ⬝ᵥ H *ᵥ f = ∑ k, B.e k * mode B f k ^ 2 := by
  conv_lhs => rhs; lhs; rw [B.form]
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,mode_left,mode_right,dotProduct]
  exact sum_congr rfl fun k _ => by rw [mulVec_diagonal]; ring

theorem mode_sector (hf : inSector f q) (hn : mode B f j ≠ 0) : B.q j = q := by
  obtain ⟨m,_,hm⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ m, B.ket j m * f m ≠ 0 from hn)
  exact ((B.fixed j) m (left_ne_zero_of_mul hm)).symm.trans (hf m (right_ne_zero_of_mul hm))

theorem mode_one (B : Basis H) (f : Vec I) (i : Conf I) :
    mode B f i ^ 2 ≤ f ⬝ᵥ f := by simpa [mode] using dot_cs (B.ket i) f

end DirtyBH.Res
