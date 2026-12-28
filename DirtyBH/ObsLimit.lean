module

public import DirtyBH.ObsCut

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}

variable {n : ℕ} {i j l : Site} {u : ℝ}

theorem obs_ae (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (hu : 0 ≤ u) (hb : u ≤ β) (b : Bool) (i j l : Site) :
    ∀ᵐ ω ∂quenched W, ∀ n, 4 ≤ n ∧ Enough W t n → i ∈ frame (len n) → j ∈ frame (len n) →
      l ∈ frame (len n) → ∀ᶠ L in atTop,
      |spatial (globalObs t μ β u b i j l (window L ω)) -
        ∫ v, localObs t μ β u b i j l n v ∂iid (Patch (n+1)) W| ≤ 15 * eps n := by
  apply ae_all_iff.mpr
  intro n
  by_cases htst : Enough W t n
  case neg => exact Eventually.of_forall fun _ h => (htst h.2).elim
  have g := patch_g ht (n+1)
  have he := sample_patch hW (F := localObs t μ β u b i j l n)
    (sensor_ct μ u g.nn (hu.trans hb) b _ _ _ _)
    (fun v => sensor_le v μ g.nn g.symm hu hb b _ _ _ _) (eps_pos n)
  filter_upwards [he,few_faults hW ht ht' (hu.trans hb) μ n htst] with ω hω hv
  intro hn hi hj hl
  filter_upwards [hv,hω,eventually_gt_atTop (4*len (n+1))] with L hL h' hsize
  have hd := avg_diff hW ht ht' μ hu hb b hn.1 hi hj hl hsize _ hL
  exact (abs_sub_le _ (patchMean (localObs t μ β u b i j l n) (window L ω)) _).trans
    ((add_le_add hd h'.le).trans_eq (by ring))

theorem obs_limit (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (hu : 0 ≤ u) (hb : u ≤ β) (b : Bool) (i j l : Site) :
    ∀ᵐ ω ∂quenched W,
      Tendsto (fun L => spatial (globalObs t μ β u b i j l (window L ω)))
        atTop (𝓝 (bulkObs W t μ β u b i j l)) := by
  filter_upwards [obs_ae hW ht ht' μ hu hb b i j l] with ω hω
  refine (approx_exists (f := fun L => spatial (globalObs t μ β u b i j l (window L ω)))
    (b := fun n => ∫ v, localObs t μ β u b i j l n v ∂iid (Patch (n+1)) W) (eps_lim' 15) ?_).2
  filter_upwards [eventually_ge_atTop 41,large_frame i,large_frame j,large_frame l] with n hn hi hj hl
  exact hω n ⟨by omega,Or.inr hn⟩ hi hj hl

theorem obs_local_est (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (hu : 0 ≤ u) (hb : u ≤ β) (b : Bool) (hn : 4 ≤ n ∧ Enough W t n)
    (hi : i ∈ frame (len n)) (hj : j ∈ frame (len n)) (hl : l ∈ frame (len n)) :
    |bulkObs W t μ β u b i j l - ∫ v, localObs t μ β u b i j l n v ∂iid (Patch (n+1)) W| ≤
      15 * eps n := by
  let _ := quenched_prob hW
  obtain ⟨ω,h₁,h₂⟩ := ((obs_limit hW ht ht' μ hu hb b i j l).and
    (obs_ae hW ht ht' μ hu hb b i j l)).exists
  exact le_of_tendsto (h₁.sub_const _).abs (h₂ n hn hi hj hl)

def frozenObs (W t μ u : ℝ) (b : Bool) (i j l : Site) (n : ℕ) :=
  ∫ v, frozen b (ham v μ (localJ t (n+1))) u (placeAt _ i) (placeAt _ j) (root _) (placeAt _ l)
    ∂iid (Patch (n+1)) W

def zeroObs (W t μ u : ℝ) (b : Bool) (i j l : Site) :=
  limUnder atTop (frozenObs W t μ u b i j l)

theorem obs_cool (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (hu : 0 ≤ u) (b : Bool) (i j l : Site) :
    Tendsto (fun β => bulkObs W t μ β u b i j l) atTop (𝓝 (zeroObs W t μ u b i j l)) := by
  refine (approx_exists (f := fun β => bulkObs W t μ β u b i j l)
    (b := frozenObs W t μ u b i j l) (eps_lim' 16) ?_).2
  filter_upwards [eventually_ge_atTop 41,large_frame i,large_frame j,large_frame l] with n hn hi hj hl
  have g := patch_g ht (n+1)
  have hc : Tendsto (fun β => ∫ v, localObs t μ β u b i j l n v ∂iid (Patch (n+1)) W) atTop
      (𝓝 (frozenObs W t μ u b i j l n)) :=
    frozen_avg hW μ g.nn g.symm hu b _ _ _ _
  filter_upwards [eventually_ge_atTop u,Metric.tendsto_nhds.mp hc _ (eps_pos n)] with β hb h
  rw [Real.dist_eq] at h
  exact (abs_sub_le _ _ _).trans
    ((add_le_add (obs_local_est hW ht ht' μ hu hb b ⟨by omega,Or.inr hn⟩ hi hj hl) h.le).trans_eq (by ring))

theorem obs_est (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (hu : 0 ≤ u) (b : Bool) (hn : 4 ≤ n ∧ Enough W t n)
    (hi : i ∈ frame (len n)) (hj : j ∈ frame (len n)) (hl : l ∈ frame (len n)) :
    |zeroObs W t μ u b i j l - frozenObs W t μ u b i j l n| ≤ 15 * eps n := by
  have g := patch_g ht (n+1)
  have hc : Tendsto (fun β => ∫ v, localObs t μ β u b i j l n v ∂iid (Patch (n+1)) W) atTop
      (𝓝 (frozenObs W t μ u b i j l n)) :=
    frozen_avg hW μ g.nn g.symm hu b _ _ _ _
  apply le_of_tendsto ((obs_cool hW ht ht' μ hu b i j l).sub hc).abs
  filter_upwards [eventually_ge_atTop u] with β hb
  exact obs_local_est hW ht ht' μ hu hb b hn hi hj hl

end DirtyBH.Optics
