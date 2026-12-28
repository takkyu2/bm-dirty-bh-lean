module

public import DirtyBH.JumpLimit

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Jump

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Pressure Charge Spectral Res FacePin
variable {v : I → ℝ} {d : I → I → ℕ}

theorem patch_flip (hW : 0 < W) (ht : 0 < t) (hb : 0 ≤ β) (μ : ℝ) (n : ℕ) :
    boxM W t β n μ = 1-boxM W t β n (-μ) := by
  let _ := iid_prob (I := Patch n) hW
  have g := patch_g ht n
  let x := root n
  let f := Pressure.rho (localJ t n) β x
  have h (v : Patch n → ℝ) : f μ v = 1 - f (-μ) (-v) := by
    simpa only [f,Pressure.rho,equal_time] using Hole.density v μ g.nn g.symm g.diag hb x
  change (∫ v, f μ v ∂iid (Patch n) W) = 1 - ∫ v, f (-μ) v ∂iid (Patch n) W
  have hi : Integrable (fun v => f (-μ) (-v)) (iid (Patch n) W) :=
    iid_int hW ((green_ct (-μ) β g.nn hb x x).comp continuous_id.neg)
  simp_rw [h]
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    Hole.reflect hW (f (-μ))]

theorem cold_flip (hW : 0 < W) (ht : 0 < t) (μ : ℝ) (n : ℕ) :
    boxC W t n μ = 1 - boxC W t n (-μ) := by
  have g := patch_g ht n
  have h (u : ℝ) : Tendsto (fun β => boxM W t β n u) atTop (𝓝 (boxC W t n u)) :=
    m_limit hW g.nn g.symm (root n) u
  apply tendsto_nhds_unique (h μ)
  refine ((h (-μ)).const_sub 1).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with β hb
  exact (patch_flip hW ht hb μ n).symm

theorem filling_flip (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ) :
    filling W t μ = 1 - filling W t (-μ) := by
  have h (u : ℝ) := (boxC_bound hW ht ht' u).1
  apply tendsto_nhds_unique (h μ)
  exact ((h (-μ)).const_sub 1).congr fun n => (cold_flip hW ht μ n).symm

theorem kappa_flip (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (hm : |μ| < 2*W) :
    kappa W t μ = kappa W t (-μ) := by
  have hd := regular hW ht ht' (by rwa [abs_neg] : |-μ| < 2*W)
  have he : HasDerivAt (fun x => 1-filling W t (-x)) (kappa W t (-μ)) μ := by
    have h := (hd.comp μ (hasDerivAt_id' μ).neg).const_sub 1
    exact h.congr_deriv (by ring)
  rw [show (fun x => 1-filling W t (-x)) = filling W t from
    funext fun x => (filling_flip hW ht ht' x).symm] at he
  exact (regular hW ht ht' hm).unique he

theorem in_region (hW : 0 < W) (ht' : t ≤ W/850) (hl : -W-4*t < μ)
    (hr : μ < W+4*t) : |μ| < 2*W := by
  rw [abs_lt]; constructor <;> linarith

theorem positive (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (hl : -W-4*t < μ)
    (hr : μ < W+4*t) : 0 < kappa W t μ := by
  rcases le_total μ 0 with hm|hm
  · obtain ⟨τ,h⟩ := interior_exists ht ht' hm hl
    exact kappa_left h
  rw [kappa_flip hW ht ht' (in_region hW ht' hl hr)]
  obtain ⟨τ,h⟩ := interior_exists ht ht' (neg_nonpos.mpr hm) (by linarith only [hr])
  exact kappa_left h

end DirtyBH.Jump
