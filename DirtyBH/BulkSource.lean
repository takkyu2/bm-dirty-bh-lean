module

public import DirtyBH.Spatial

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Charge

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



variable {u : ℝ}

def time (β u : ℝ) (b : Bool) := if b then β-u else u

theorem time_range (hu : 0 ≤ u) (hb : u ≤ β) (b : Bool) :
    time β u b ∈ Set.Icc (0:ℝ) β := by
  unfold time; split <;> constructor <;> linarith

def insertion (H : Mat I) (u : ℝ) (b : Bool) (x : I) :=
  heat H (-u) * bit x b * heat H u * (bit x b)ᵀ

def groundG (H : Mat I) (u : ℝ) (b : Bool) (x : I) := ground H (insertion H u b x)

theorem groundG_limit (h : Hᵀ = H) (u : ℝ) (b : Bool) (x : I) :
    Tendsto (fun β => green H β (time β u b) x x) atTop (𝓝 (groundG H u b x)) := by
  refine (cooling h (insertion H u b x)).congr fun β => ?_
  rw [time,← obs_green,obs,corr,insertion,← mul_assoc,← mul_assoc,← mul_assoc,
    heat_mul,← sub_eq_add_neg]

def groundAvg (W : ℝ) (J : I → I → ℝ) (μ u : ℝ) (b : Bool) (x : I) :=
  ∫ v, groundG (ham v μ J) u b x ∂iid I W

theorem groundAvg_limit (hW : 0 < W) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (μ : ℝ) (hu : 0 ≤ u) (b : Bool) (x : I) :
    Tendsto (fun β => integralG W J β (time β u b) x μ) atTop
      (𝓝 (groundAvg W J μ u b x)) := by
  let _ := iid_prob (I := I) hW
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) ?_ ?_
    (integrable_const _) (ae_of_all _ fun v => groundG_limit (ham_symm v μ hs) u b x)
  · filter_upwards [eventually_ge_atTop u] with β hb
    exact (green_ct μ _ hJ (hu.trans hb) x x).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop u] with β hb
    refine ae_of_all _ fun v => ?_
    have ht := time_range hu hb b
    have h := green_range v μ hJ hs ht.1 ht.2 x x
    rw [siteG,Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2

def smallG (W t μ : ℝ) (b : Bool) (n : ℕ) (u : ℝ) :=
  groundAvg W (localJ t n) μ u b (root n)

def source (W t μ : ℝ) (b : Bool) (u : ℝ) :=
  limUnder atTop fun n => smallG W t μ b n u

theorem small_limit (hW : 0 < W) (ht : 0 < t)
    (μ : ℝ) (hu : 0 ≤ u) (b : Bool) (n : ℕ) :
    Tendsto (fun β => patchG W t β (time β u b) μ n) atTop (𝓝 (smallG W t μ b n u)) :=
  groundAvg_limit hW (patch_g ht n).nn (patch_g ht n).symm μ hu b (root n)

theorem small_step (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (hu : 0 ≤ u) (b : Bool) (n : ℕ) :
    |smallG W t μ b (n+1) u - smallG W t μ b n u| ≤ loss n := by
  apply le_of_tendsto ((small_limit hW ht μ hu b (n+1)).sub (small_limit hW ht μ hu b n)).abs
  filter_upwards [eventually_ge_atTop u] with β hb
  have hi := time_range hu hb b
  exact patch_step hW ht ht' hi.1 hi.2 μ n

theorem small_uniform (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (b : Bool) :
    TendstoUniformlyOn (smallG W t μ b) (source W t μ b) atTop (Set.Ici 0) :=
  series_uniform zero_le_one (fun n u hu => by
    rw [mul_one]; exact small_step hW ht ht' μ hu b n)

theorem source_limit (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (hu : 0 ≤ u) (b : Bool) :
    Tendsto (fun β => bulkG W t β (time β u b) μ) atTop (𝓝 (source W t μ b u)) := by
  refine approx_tendsto ?_ (small_limit hW ht μ hu b)
    ((small_uniform hW ht ht' μ b).tendsto_at hu)
  intro n
  filter_upwards [eventually_ge_atTop u] with β hb
  have hi := time_range hu hb b
  exact (patch_diff hW ht ht' hi.1 hi.2 μ n).trans ((error_loss n).trans (by linarith [loss_pos n]))

theorem volume_mean (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hb : 0 ≤ β) (μ : ℝ) {n L : ℕ} (hl : 4*len n < L) :
    |Mavg W t β μ L - density W t β μ| ≤ 2 * err n :=
  volume_diff hW ht ht' hb le_rfl μ hl

end DirtyBH.Charge
