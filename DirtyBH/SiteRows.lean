module

public import DirtyBH.PathRamp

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

def rowAt (f : Vec I) (m : Conf I) : I → ℝ := fun x => (lower x *ᵥ f) m

def siteForm (a : I → ℝ) (J : I → I → ℝ) (w : I → ℝ) :=
  (∑ x, a x*w x^2) - ∑ x, ∑ y, J x y*w x*w y

def siteNorm (w : I → ℝ) := ∑ x, w x^2

def detune (v : I → ℝ) (μ z : ℝ) := fun x => v x-μ-z

theorem hop_form_rows (f : Vec I) (x y : I) :
    f ⬝ᵥ hop x y *ᵥ f = ∑ m, rowAt f m x * rowAt f m y := by
  rw [hop,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  rfl

theorem sum_rows (f : Vec I) : ∑ m, siteNorm (rowAt f m) = f ⬝ᵥ total I *ᵥ f := by
  rw [total_eq,sum_mulVec,dotProduct_sum]
  simp only [siteNorm,hop_form_rows,sq]
  rw [sum_comm]

theorem inSector.number (h : inSector f q) : total I *ᵥ f = q • f := by
  funext m
  rw [total,mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
  by_cases hh : f m = 0
  · simp [hh]
  rw [h m hh]

theorem inSector.rows (h : inSector f q) : ∑ m, siteNorm (rowAt f m) = q*(f ⬝ᵥ f) := by
  rw [sum_rows,h.number,dotProduct_smul,smul_eq_mul]

theorem diagE_eq (v : I → ℝ) (μ : ℝ) :
    diagonal (diagE v μ) = ∑ i, (v i-μ) • hop i i := by
  simp only [hop,occupied]
  ext m n
  rw [Matrix.sum_apply]
  by_cases h : m = n
  · subst n; simp [diagE]
  · simp [diagonal_apply_ne _ h]

theorem ham_rows (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (f : Vec I) :
    f ⬝ᵥ ham v μ J *ᵥ f = ∑ m, siteForm (detune v μ 0) J (rowAt f m) := by
  rw [ham,diagE_eq,Matrix.sub_mulVec,dotProduct_sub]
  simp only [sum_mulVec,dotProduct_sum,smul_mulVec,dotProduct_smul,smul_eq_mul,
    hop_form_rows,siteForm,detune,sub_zero,sq,mul_sum,sum_sub_distrib,mul_assoc]
  congr 1
  · rw [sum_comm]
  · rw [sum_comm (f := fun m x => ∑ y, J x y*(rowAt f m x * rowAt f m y))]
    exact sum_congr rfl fun _ _ => sum_comm

theorem deficit_rows (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (z : ℝ) (f : Vec I) :
    ∑ m, siteForm (detune v μ z) J (rowAt f m) =
      f ⬝ᵥ ham v μ J *ᵥ f - z*(f ⬝ᵥ total I *ᵥ f) := by
  rw [ham_rows,← sum_rows,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by
    simp only [siteForm,detune,siteNorm,sub_zero,sub_mul,sum_sub_distrib,mul_sum]
    ring

end DirtyBH.Res
