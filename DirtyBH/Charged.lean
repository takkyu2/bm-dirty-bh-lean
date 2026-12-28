module

public import DirtyBH.Gap
public import DirtyBH.Modes
public import DirtyBH.Spectra

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Charge

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



open Spectral

theorem groundG_le (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) {u : ℝ} (hu : 0 ≤ u) (b : Bool) (x : I) :
    ‖groundG (ham v μ J) u b x‖ ≤ 1 := by
  apply le_of_tendsto (groundG_limit (ham_symm v μ hs) u b x).norm
  filter_upwards [eventually_ge_atTop u] with β hb
  have ht := time_range hu hb b
  have h := green_range v μ hJ hs ht.1 ht.2 x x
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

theorem groundG_meas (W μ u : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (b : Bool) (x : I) :
    AEStronglyMeasurable (fun v => groundG (ham v μ J) u b x) (iid I W) := by
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
    (f := fun n v => siteG J n (time n u b) x μ v)
    (fun n => (green_ct μ _ hJ (Nat.cast_nonneg n) x x).aestronglyMeasurable) ?_
  exact ae_of_all _ fun v => (groundG_limit (ham_symm v μ hs) u b x).comp
    tendsto_natCast_atTop_atTop

theorem groundAvg_pos (hW : 0 < W) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (b : Bool) (x : I) :
    Positive (fun u => groundAvg W J μ u b x) ∧
    ContinuousOn (fun u => groundAvg W J μ u b x) (Set.Ici 0) := by
  let _ := iid_prob (I := I) hW
  let F := fun u v => groundG (ham v μ J) u b x
  have h (v) := ground_modes (ham_symm v μ hs) b x
  constructor
  · refine pos_integral (f := fun v u => F u v) (fun u hu => ?_) (fun v => (h v).1)
    exact (integrable_const (1:ℝ)).mono' (groundG_meas W μ u hJ hs b x)
      (ae_of_all _ fun v => groundG_le v μ hJ hs hu b x)
  · intro u _
    refine continuousWithinAt_of_dominated (F := F)
      (Eventually.of_forall fun r => groundG_meas W μ r hJ hs b x) ?_
      (integrable_const (1:ℝ)) (ae_of_all _ fun v => (h v).2.continuousWithinAt)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ae_of_all _ fun v => groundG_le v μ hJ hs hr b x

theorem source_valid (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (b : Bool) :
    Positive (source W t μ b) ∧ ContinuousOn (source W t μ b) (Set.Ici 0) := by
  have h (n) := groundAvg_pos hW μ (patch_g ht n).nn (patch_g ht n).symm b (root n)
  have hl := small_uniform hW ht ht' μ b
  exact ⟨pos_limit (f := smallG W t μ b) (fun _ hu => hl.tendsto_at hu) (fun n => (h n).1),
    hl.continuousOn (Eventually.of_forall fun n => (h n).2).frequently⟩

theorem exists_spectrum (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (b : Bool) : ∃ A, chargedSpectrum W t μ b A := by
  obtain ⟨hp,hc⟩ := source_valid hW ht ht' μ b
  obtain ⟨A,hA,ha,hl⟩ := laplace_measure hp ((hc 0 le_rfl).mono Set.Ioi_subset_Ici_self)
  refine ⟨A,hA,ha,fun β u => bulkG W t β (time β u b) μ, fun u hu β hb => ?_,fun u hu => ?_⟩
  · have h := time_range hu hb b
    exact ae_iff.mp (spatial_limit hW ht ht' h.1 h.2 μ)
  · have hl' := source_limit hW ht ht' μ hu b
    rw [hl u hu] at hl'
    exact hl'

theorem spectrum_identity (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    {b : Bool} {A : Measure ℝ} (hA : chargedSpectrum W t μ b A) (u : ℝ) (hu : 0 ≤ u) :
    source W t μ b u = lap A u := by
  obtain ⟨_,_,c,hc,hl⟩ := hA
  apply tendsto_nhds_unique _ (hl u hu)
  refine (source_limit hW ht ht' μ hu b).congr' ?_
  filter_upwards [eventually_ge_atTop u] with β hb
  have h := time_range hu hb b
  let _ := quenched_prob hW
  obtain ⟨ω,h₁,h₂⟩ := ((spatial_limit hW ht ht' h.1 h.2 μ).and (ae_iff.mpr (hc u hu β hb))).exists
  exact tendsto_nhds_unique h₁ h₂

theorem gapless (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    {κ : ℝ} (hm : HasDerivAt (filling W t) κ μ) (hk : 0 < κ) {b : Bool} {A : Measure ℝ} (hA : chargedSpectrum W t μ b A)
    (d : ℝ) (hd : 0 < d) : 0 < A (Set.Ico 0 d) := by
  let _ := hA.1
  exact lap_mass hA.2.1 (spectrum_identity hW ht ht' hA) (no_exponential hW ht ht' hm hk b hd)

end DirtyBH.Charge
