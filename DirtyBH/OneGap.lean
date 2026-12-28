module

public import DirtyBH.Anchored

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
variable {a : I → ℝ} {R z : ℝ}

theorem row_number_one (h : inSector f 1) (x : I) :
    f ⬝ᵥ hop x x *ᵥ f = f (oneOn x)^2 := by
  rw [hop_form_rows,sum_eq_single_of_mem (noneOn I) (mem_univ _),row_zero,sq]
  intro m _ hm
  rw [h.empty m hm]; simp

omit [DecidableEq I] in
theorem inSector.subscale (hf : inSector f q) (hg : inSector g q) (r : ℝ) :
    inSector (f-r • g) q := by
  intro m hm
  by_cases hf' : f m = 0
  · exact hg m (by intro hh; simp [hh,hf'] at hm)
  exact hf m hf'

theorem Anchored.one (h : Anchored (detune v μ z) J x R)
    (hf : inSector f 1) :
    f ⬝ᵥ f ≤ R*(f (oneOn x)^2 + (f ⬝ᵥ ham v μ J *ᵥ f - z*(f ⬝ᵥ f))) := by
  have hh := h.rows f
  rwa [deficit_rows,hf.number,one_smul,row_number_one hf] at hh

theorem Anchored.nonzero (h : Anchored (detune v μ (B.e i)) J x R)
    (hi : B.q i = 1) : B.ket i (oneOn x) ≠ 0 := by
  have h' := h.one (f := B.ket i) (by rw [← hi]; exact B.fixed _)
  intro he
  norm_num [he] at h'

theorem Anchored.next (h : Anchored (detune v μ (B.e i)) J x R)
    (hi : B.q i = 1) (hj : B.q j = 1) (hn : j ≠ i) :
    1 ≤ R*(B.e j-B.e i) := by
  let r := B.ket j (oneOn x)/B.ket i (oneOn x)
  let f := B.ket j - r • B.ket i
  have hf : inSector f 1 := inSector.subscale
    (show inSector (B.ket j) 1 by rw [← hj]; exact B.fixed _)
    (show inSector (B.ket i) 1 by rw [← hi]; exact B.fixed _) _
  have hx : f (oneOn x) = 0 := by
    change B.ket j (oneOn x) - r*B.ket i (oneOn x) = 0
    unfold r
    rw [div_mul_cancel₀ _ (h.nonzero hi),sub_self]
  have hu : f ⬝ᵥ f = 1 + r^2 := by
    simp [f,sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,B.orthogonal,hn,hn.symm]
    ring
  have he : f ⬝ᵥ ham v μ J *ᵥ f = B.e j + r^2*B.e i := by
    simp [f,Matrix.mulVec_sub,mulVec_smul,B.eigen,sub_dotProduct,dotProduct_sub,
      dotProduct_smul,smul_dotProduct,B.orthogonal,hn,hn.symm]
    ring
  have hh := h.one hf
  rw [hu,hx,he] at hh
  linarith only [hh,sq_nonneg r]

end DirtyBH.Res
