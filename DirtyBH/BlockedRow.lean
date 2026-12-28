module

public import DirtyBH.SiteRows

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

theorem blocked_row (f : Vec I) (x : I) (m : Conf I) (hx : m x = true) :
    rowAt f m x = 0 := by simp [rowAt,mulVec,dotProduct,lower,hx]

theorem blocked_matrix (x : I) :
    ∑ i, (lower i)ᵀ * hop x x * lower i = total I * hop x x - hop x x := by
  have h (i : I) : (lower i)ᵀ * hop x x * lower i =
      hop i i * hop x x - (if x = i then hop i x else 0) :=
    by rw [← local_cost i x x,sub_sub_cancel]
  simp only [h,sum_sub_distrib,← sum_mul,← total_eq]
  simp

theorem blocked_entry (f : Vec I) (x i : I) :
    ∑ m, pop m x*rowAt f m i^2 = f ⬝ᵥ ((lower i)ᵀ * hop x x * lower i) *ᵥ f := by
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,hop,occupied]
  simp only [rowAt,dotProduct,mulVec_diagonal]
  exact sum_congr rfl fun _ _ => by ring

theorem inSector.blocked (h : inSector f q) (x : I) :
    ∑ m, pop m x * siteNorm (rowAt f m) = (q-1)*(f ⬝ᵥ hop x x *ᵥ f) := by
  simp only [siteNorm,mul_sum]
  rw [sum_comm]
  simp only [blocked_entry,← dotProduct_sum,← sum_mulVec,blocked_matrix]
  rw [Matrix.sub_mulVec,dotProduct_sub,← mulVec_mulVec,dotProduct_mulVec,
    ← mulVec_transpose,show (total I)ᵀ = total I by rw [total,diagonal_transpose],
    h.number,smul_dotProduct,smul_eq_mul,sub_mul,one_mul]

theorem ket_rows (B : Basis H) (i : Conf I) :
    ∑ m, siteNorm (rowAt (B.ket i) m) = B.q i := by
  rw [(B.fixed i).rows,B.normal,mul_one]

theorem ket_deficit (B : Basis (ham v μ J)) (z : ℝ) (i : Conf I) :
    ∑ m, siteForm (detune v μ z) J (rowAt (B.ket i) m) = B.e i-z*B.q i := by
  rw [deficit_rows,B.energy,← sum_rows,ket_rows]

end DirtyBH.Res
