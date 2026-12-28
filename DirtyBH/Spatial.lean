module

public import DirtyBH.Crossing

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Charge

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



variable {L : ℕ} {σ u : ℝ}

def patchG (W t β σ μ : ℝ) (n : ℕ) :=
  integralG W (localJ t n) β σ (root n) μ

def bulkG (W t β σ μ : ℝ) := limUnder atTop (patchG W t β σ μ)

def meanG (W t β σ μ : ℝ) (L : ℕ) :=
  (∑ x : Torus L, integralG W (bond t) β σ x μ)/(L:ℝ)^2

theorem patch_step (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hu : 0 ≤ σ) (hb : σ ≤ β) (μ : ℝ) (n : ℕ) :
    |patchG W t β σ μ (n+1) - patchG W t β σ μ n| ≤ loss n := by
  have g := patch_g ht (n+1)
  have h := transport_at (σ := σ) (J' := localJ t n) hW g.nn (hu.trans hb)
    (extend_inj n) (extend_cover n) (fun _ _ => rfl) (root n)
  unfold patchG
  rw [← h]
  exact (trim_at_mean g hW ht hu hb n _ continuous_id
    (near_free hW ht ht' (hu.trans hb) μ n g (root (n+1)))).trans (error_loss n)

theorem patch_limit (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hu : 0 ≤ σ) (hb : σ ≤ β) (μ : ℝ) :
    Tendsto (patchG W t β σ μ) atTop (𝓝 (bulkG W t β σ μ)) :=
  (series (f := patchG W t β σ μ) zero_le_one
    (fun n => by rw [mul_one]; exact patch_step hW ht ht' hu hb μ n)).1

theorem torus_local (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hu : 0 ≤ σ) (hb : σ ≤ β) (μ : ℝ) (x : Torus L) {n : ℕ} (hl : 4 * len n < L) :
    |integralG W (bond t) β σ x μ - patchG W t β σ μ n| ≤ err n := by
  have g := torus (L := L) ht.le
  obtain ⟨e,he,hx,hr,hj⟩ := patch_embed (t := t) x hl
  have h := transport_at (σ := σ) hW g.nn (hu.trans hb) he hr hj (root n)
  rw [hx] at h
  rw [patchG,← h]
  exact trim_at_mean g hW ht hu hb n x continuous_id (near_free hW ht ht' (hu.trans hb) μ n g x)

theorem mean_patch (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hu : 0 ≤ σ) (hb : σ ≤ β) (μ : ℝ) {n : ℕ} (hl : 4 * len n < L) :
    |meanG W t β σ μ L - patchG W t β σ μ n| ≤ err n :=
  sum_bound (by omega : 0 < L) fun x => torus_local hW ht ht' hu hb μ x hl

theorem mean_limit (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hu : 0 ≤ σ) (hb : σ ≤ β) (μ : ℝ) :
    Tendsto (meanG W t β σ μ) atTop (𝓝 (bulkG W t β σ μ)) := by
  refine approx_tendsto (g := fun n _ => patchG W t β σ μ n) ?_
    (fun _ => tendsto_const_nhds) (patch_limit hW ht ht' hu hb μ)
  intro n
  filter_upwards [eventually_gt_atTop (4*len n)] with L hl
  exact (mean_patch hW ht ht' hu hb μ hl).trans ((error_loss n).trans (by linarith [loss_pos n]))

theorem patch_diff (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hu : 0 ≤ σ) (hb : σ ≤ β) (μ : ℝ) (n : ℕ) :
    |bulkG W t β σ μ - patchG W t β σ μ n| ≤ err n := by
  apply le_of_tendsto ((mean_limit hW ht ht' hu hb μ).sub_const (patchG W t β σ μ n)).abs
  filter_upwards [eventually_gt_atTop (4*len n)] with L hl
  exact mean_patch hW ht ht' hu hb μ hl

theorem volume_diff (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hu : 0 ≤ σ) (hb : σ ≤ β) (μ : ℝ) {n : ℕ} (hl : 4 * len n < L) :
    |meanG W t β σ μ L - bulkG W t β σ μ| ≤ 2 * err n := by
  rw [two_mul]
  refine (abs_sub_le _ (patchG W t β σ μ n) _).trans (add_le_add
    (mean_patch hW ht ht' hu hb μ hl) ?_)
  rw [abs_sub_comm]
  exact patch_diff hW ht ht' hu hb μ n

def rawSpatial (t β σ μ : ℝ) (ω : Site → ℝ) (L : ℕ) :=
  (∑ x, siteG (bond t) β σ x μ (window L ω))/(L:ℝ)^2

theorem spatial_limit (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hu : 0 ≤ σ) (hb : σ ≤ β) (μ : ℝ) :
    ∀ᵐ ω ∂quenched W, Tendsto (rawSpatial t β σ μ ω) atTop (𝓝 (bulkG W t β σ μ)) := by
  filter_upwards [aenoise hW ht ht' hu hb μ] with ω hω
  have h := hω.add (mean_limit hW ht ht' hu hb μ)
  rw [zero_add] at h
  refine h.congr fun L => ?_
  simp only [noise,fluct,meanG,sum_sub_distrib,sub_div,sub_add_cancel,rawSpatial]

end DirtyBH.Charge
