module

public import DirtyBH.GramMean

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Band

open HC Wire Scale Pressure Optics Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L k n : ℕ} {u r : ℝ} {R : Measure ℝ} {a : Bool}

variable {g : Packet k}

def observeBox (x : Torus L) (n : ℕ) (v : Torus L → ℝ) : Patch (n+1) → ℝ := v ∘ patchAt x

theorem observe_ct (x : Torus L) (n : ℕ) : Continuous (observeBox x n) :=
  continuous_pi fun _ => continuous_apply _

theorem cold_diff (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (hu : 0 ≤ u) (hn : 4 ≤ n ∧ Enough W t n) {i : Site} (hi : i ∈ frame (len n))
    (hL : 4*len (n+1) < L) (x : Torus L) :
    (∫ v, |frozen false (periodic t μ v) u (shift x i) (shift x i) x x -
      frozen false (ham (observeBox x n v) μ (localJ t (n+1))) u
      (placeAt _ i) (placeAt _ i) (root _) (root _)| ∂iid (Torus L) W) ≤ 12 * eps n := by
  have := iid_prob (I := Torus L) hW
  let G := torus (L := L) ht.le
  let G' := patch_g ht (n+1)
  let F (β : ℝ) (v : Torus L → ℝ) := globalObs t μ β u false i i 0 v x -
    localObs t μ β u false i i 0 n (observeBox x n v)
  have hz : (0:Site) ∈ frame (len n) := by simp [frame_mem,len_pos]
  have hc : ∀ᶠ β in atTop, Continuous (F β) := by
    filter_upwards [eventually_ge_atTop 0] with β hb
    exact (sensor_ct μ u G.nn hb false _ _ _ _).sub
      ((sensor_ct μ u G'.nn hb false _ _ _ _).comp (observe_ct x n))
  have ha : ∀ᶠ β in atTop, ∀ v, |F β v| ≤ 2 := by
    filter_upwards [eventually_ge_atTop u] with β hb v
    exact (abs_sub _ _).trans ((add_le_add
      (sensor_le v μ G.nn G.symm hu hb false _ _ _ _)
      (sensor_le (observeBox x n v) μ G'.nn G'.symm hu hb false _ _ _ _)).trans_eq (by norm_num))
  refine le_of_tendsto (abs_limit hc ha (fun v => ?_)) ?_
  · simp only [F,globalObs,localObs,Neutral.place_zero,shift_self]
    exact (sensor_cooling (ham_symm v μ G.symm) u false (shift x i) (shift x i) x x).sub
      (sensor_cooling (ham_symm (observeBox x n v) μ G'.symm) u false
        (placeAt _ i) (placeAt _ i) (root _) (root _))
  filter_upwards [eventually_ge_atTop u,hc,ha] with β hb hc' ha'
  exact (Scale.rare (by have := eps_pos n; positivity : 0 ≤ 10*eps n)
    (by norm_num : (0:ℝ) ≤ 2) (centred_prob G hW ht ht' (hu.trans hb) μ n hn.2 x)
    (iid_int hW hc'.abs) ha' (fun _ hv =>
      obs_diff hW ht ht' hu hb false hn.1 hi hi hz hL hv)).trans_eq (by ring)

def localGram (g : Packet k) (t μ : ℝ) (n : ℕ) (v : Patch (n+1) → ℝ) (i : Site) :=
  gram g (ham v μ (localJ t (n+1))) (root _) (placeAt _ i)

theorem gram_diff (hg : windowed g) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (hn : 4 ≤ n ∧ Enough W t n) {i : Site} (hi : i ∈ frame (len n))
    (hL : 4*len (n+1) < L) (x : Torus L) :
    (∫ v, |gram g (periodic t μ v) x (shift x i) -
      localGram g t μ n (observeBox x n v) i| ∂iid (Torus L) W) ≤ size g * (12*eps n) := by
  have := iid_prob (I := Torus L) hW
  let G := torus (L := L) ht.le
  let G' := patch_g ht (n+1)
  simp only [gram,localGram,← tone_sub]
  refine tone_abs_avg g (M := 2) ?_ ?_
    (fun j => cold_diff hW ht ht' μ (hg.1 j).le hn hi hL x)
  · exact fun j => (frozen_meas μ _ G.nn G.symm x (shift x i)).sub
      ((frozen_meas μ _ G'.nn G'.symm _ _).comp (observe_ct x n).measurable)
  · exact fun j v => (abs_sub _ _).trans ((add_le_add
      (frozen_abs v μ (hg.1 j).le G.nn G.symm _ _)
      (frozen_abs (observeBox x n v) μ (hg.1 j).le G'.nn G'.symm _ _)).trans_eq (by norm_num))

end DirtyBH.Band
