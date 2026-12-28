module

public import DirtyBH.PatchMean

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


open scoped Matrix.Norms.Operator
variable {u : ℝ}

def sensor (b : Bool) (H : Mat I) (β u : ℝ) (i j k l : I) :=
  if b then oneBody H β k l else link H β u i j k l

def frozen (b : Bool) (H : Mat I) (u : ℝ) (i j k l : I) :=
  if b then ground H (hop k l) else
    ground H (heat H (-u) * hop i j * heat H u * hop k l) -
      ground H (hop i j) * ground H (hop k l)

theorem link_green (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hu : 0 ≤ u) (hb : u ≤ β) (i j k l : I) :
    |link (ham v μ J) β u i j k l| ≤ green (ham v μ J) β u k j :=
  (link_bound v μ hJ hu hb i j k l).trans (mul_le_of_le_one_left
    (green_range v μ hJ hs hu hb k j).1
    (green_range v μ hJ hs (sub_nonneg.mpr hb) (by linarith : β-u ≤ β) i l).2)

theorem sensor_le (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hu : 0 ≤ u) (hb : u ≤ β) (b : Bool) (i j k l : I) :
    |sensor b (ham v μ J) β u i j k l| ≤ 1 := by
  unfold sensor; split
  · have h := green_range v μ hJ hs (hu.trans hb) le_rfl k l
    rw [equal_time,abs_of_nonneg h.1]; exact h.2
  · exact (link_green v μ hJ hs hu hb _ _ _ _).trans (green_range v μ hJ hs hu hb k j).2

theorem sensor_ct (μ u : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β)
    (b : Bool) (i j k l : I) :
    Continuous (fun v => sensor b (ham v μ J) β u i j k l) := by
  have hc (x y : I) : Continuous (fun v => oneBody (ham v μ J) β x y) := by
    simp_rw [equal_time]; exact green_ct μ β hJ hb x y
  cases b
  · apply Continuous.sub _ ((hc i j).mul (hc k l))
    apply Continuous.div _ ((part_ct β).comp (ham_ct μ J)) (fun v => (part_pos v μ hJ hb).ne')
    exact (((((heat_ct (β-u)).comp (ham_ct μ J)).mul continuous_const).mul
      ((heat_ct u).comp (ham_ct μ J))).mul continuous_const).matrix_trace
  · exact hc k l

theorem sensor_cooling (h : Hᵀ = H) (u : ℝ) (b : Bool) (i j k l : I) :
    Tendsto (fun β => sensor b H β u i j k l) atTop (𝓝 (frozen b H u i j k l)) := by
  cases b
  · have hh := (cooling h (heat H (-u) * hop i j * heat H u * hop k l)).sub
      ((cooling h (hop i j)).mul (cooling h (hop k l)))
    refine hh.congr fun β => ?_
    simp only [sensor,Bool.false_eq_true,↓reduceIte,link,paired,oneBody,
      ← mul_assoc,heat_mul,← sub_eq_add_neg]
  · exact cooling h (hop k l)

theorem frozen_avg (hW : 0 < W) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hu : 0 ≤ u) (b : Bool) (i j k l : I) :
    Tendsto (fun β => ∫ v, sensor b (ham v μ J) β u i j k l ∂iid I W)
      atTop (𝓝 (∫ v, frozen b (ham v μ J) u i j k l ∂iid I W)) := by
  let _ := iid_prob (I := I) hW
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) ?_ ?_
    (integrable_const _) (ae_of_all _ fun v => sensor_cooling (ham_symm v μ hs) u b i j k l)
  · filter_upwards [eventually_ge_atTop u] with β hb
    exact (sensor_ct μ u hJ (hu.trans hb) b i j k l).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop u] with β hb
    exact ae_of_all _ fun v => (Real.norm_eq_abs _).le.trans (sensor_le v μ hJ hs hu hb b i j k l)

def localObs (t μ β u : ℝ) (b : Bool) (i j l : Site) (n : ℕ) (v : Patch (n+1) → ℝ) :=
  sensor b (ham v μ (localJ t (n+1))) β u (placeAt _ i) (placeAt _ j) (root _) (placeAt _ l)

def globalObs (t μ β u : ℝ) (b : Bool) (i j l : Site) (v : Torus L → ℝ) (x : Torus L) :=
  sensor b (periodic t μ v) β u (shift x i) (shift x j) x (shift x l)

def bulkObs (W t μ β u : ℝ) (b : Bool) (i j l : Site) :=
  limUnder atTop fun n => ∫ v, localObs t μ β u b i j l n v ∂iid (Patch (n+1)) W

end DirtyBH.Optics
