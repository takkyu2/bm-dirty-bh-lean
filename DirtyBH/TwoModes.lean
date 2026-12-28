module

public import DirtyBH.CrossBasis

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {B : Basis H} {i j : Conf I}

theorem Cross.mid (h : Cross B i j) (A D : Mat I) (k l : Conf I) :
    rotate B.U (A * B.bottom (B.e i) * D) k l =
      rotate B.U A k i * rotate B.U D i l + rotate B.U A k j * rotate B.U D j l := by
  classical
  have hp : rotate B.U (B.bottom (B.e i)) = diagonal
      (fun r => if B.e r = B.e i then (1:ℝ) else 0) := by simp [rotate,Basis.bottom,mul_assoc]
  rw [rotate_mul,rotate_mul,hp,Matrix.mul_apply,← sum_subset (subset_univ ({i,j} : Finset _))]
  · simp [h.ne,h.eq,mul_diagonal]
  · intro r _ hr
    have hh : B.e r ≠ B.e i := fun he => hr (by simpa using h.rest _ he)
    simp [hh,mul_diagonal]

theorem Cross.off (h : Cross B i j) {A : Mat I} (D : Mat I) (ha : jump (-1) A) :
    trace (B.bottom (B.e i) * A * B.bottom (B.e i) * D) =
      rotate B.U A i j * rotate B.U D j i := by
  rw [mul_assoc,mul_assoc,h.tr,← mul_assoc A,h.mid,h.mid]
  have hn (k) : rotate B.U A k k = 0 := by
    by_contra h'
    linarith only [B.jump_rot ha h']
  have he : rotate B.U A j i = 0 := by
    by_contra h'
    linarith only [B.jump_rot ha h',h.next]
  rw [hn,hn,he]
  ring

theorem Cross.diag (h : Cross B i j) {A : Mat I} (D : Mat I) (ha : jump 0 A) :
    trace (B.bottom (B.e i) * A * B.bottom (B.e i) * D) =
      rotate B.U A i i * rotate B.U D i i + rotate B.U A j j * rotate B.U D j j := by
  rw [mul_assoc,mul_assoc,h.tr,← mul_assoc A,h.mid,h.mid]
  have he : rotate B.U A i j = 0 := by
    by_contra h'
    linarith only [B.jump_rot ha h',h.next]
  have he' : rotate B.U A j i = 0 := by
    by_contra h'
    linarith only [B.jump_rot ha h',h.next]
  rw [he,he']
  ring

theorem hot0_jump {v : I → ℝ} {μ E u : ℝ} :
    jump 0 (hot0 (ham v μ J) E u) := by
  intro m n h
  rw [hot0,Matrix.smul_apply,smul_eq_mul] at h
  exact sub_eq_zero.mpr (heat_charge (right_ne_zero_of_mul h))

def source (B : Basis H) (x : I) (i j : Conf I) := rotate B.U (lower x) i j

def greens (B : Basis H) (T : Mat I) (x : I) (i : Conf I) :=
  rotate B.U (lower x * T * (lower x)ᵀ) i i
def density (B : Basis H) (x : I) (i : Conf I) := rotate B.U (hop x x) i i

end DirtyBH.Res
