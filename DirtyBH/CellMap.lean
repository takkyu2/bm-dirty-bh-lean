module

public import DirtyBH.RingsGap

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {n k m R A L : ℕ} {x : Patch n} {a : Bool} {τ : ℝ}

def cellRadius {n : ℕ} (x : Patch n) (A : ℕ) := ball (localD n) x (2*A)

def relativeSite {n : ℕ} (x : Patch n) (A : ℕ) (i : cellRadius x A) : Site :=
  i.val.val - x.val

theorem root_rad (x : Patch n) : localD n (root n) x = max x.val.1.natAbs x.val.2.natAbs := by
  simp [localD,Scale.sub,gridDist,root]

theorem origin_in (x : Patch n) (ha : 0 < A) : x ∈ cellRadius x A := by
  simp [cellRadius,mem_ball,localD,Scale.sub,gridDist,ha]

theorem relative_radius (x : Patch n) (i : cellRadius x A) :
    relativeSite x A i ∈ frame (k+1) ↔ localD n x i.val < k+1 := by
  rw [frame_mem]
  simp only [relativeSite,Prod.fst_sub,Prod.snd_sub,localD,Scale.sub,gridDist]
  omega

theorem cell_map (x : Patch n) (t : ℝ) (ha : k < A)
    (hx : localD n (root n) x+k < len n) :
    CoreMap (relativeSite x A) (Scale.sub (localJ t n) (cellRadius x A)) t
      ⟨x,origin_in x (by omega)⟩ k := by
  refine ⟨?_,?_,?_,?_⟩
  · exact fun i j h => Subtype.ext (Subtype.ext (sub_left_inj.mp h))
  · simp [relativeSite]
  · intro z hz
    rw [root_rad] at hx
    rw [frame_mem] at hz
    have hu : z+x.val ∈ frame (len n) := by
      rw [frame_mem]; simp only [Prod.fst_add,Prod.snd_add]; omega
    let y : Patch n := ⟨_,hu⟩
    have he : y ∈ cellRadius x A := by
      simp only [cellRadius,mem_ball,localD,Scale.sub,gridDist,y,Prod.fst_add,Prod.snd_add]
      omega
    exact ⟨⟨y,he⟩,by simp [relativeSite,y]⟩
  intro i j
  simp only [Scale.sub,localJ,gridBond,relativeSite,Prod.fst_sub,Prod.snd_sub,
    sub_sub_sub_cancel_right]

end DirtyBH.Res
