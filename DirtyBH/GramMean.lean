module

public import DirtyBH.Gram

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

theorem abs_limit {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω]
    {A : Measure Ω} [IsFiniteMeasure A] {f : ℝ → Ω → ℝ} {F : Ω → ℝ} {M : ℝ}
    (hc : ∀ᶠ β in atTop, Continuous (f β)) (hb : ∀ᶠ β in atTop, ∀ v, |f β v| ≤ M)
    (hl : ∀ v, Tendsto (fun β => f β v) atTop (𝓝 (F v))) :
    Tendsto (fun β => ∫ v, |f β v| ∂A) atTop (𝓝 (∫ v, |F v| ∂A)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (hc.mono fun _ h => h.abs.aestronglyMeasurable) ?_ (integrable_const _)
    (Eventually.of_forall fun v => (hl v).abs)
  filter_upwards [hb] with β hβ
  exact Eventually.of_forall fun v => by rw [Real.norm_eq_abs,abs_abs]; exact hβ v


theorem frozen_meas (μ u : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (x y : I) :
    Measurable (fun v => frozen false (ham v μ J) u y y x x) := by
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) v =>
    sensor false (ham v μ J) n u y y x x) ?_ ?_
  · intro n
    exact (sensor_ct μ u hJ (Nat.cast_nonneg n) false _ _ _ _).measurable
  · exact tendsto_pi_nhds.mpr fun v => (sensor_cooling (ham_symm v μ hs) u
      false y y x x).comp tendsto_natCast_atTop_atTop

theorem frozen_abs (v : I → ℝ) (μ : ℝ) (hu : 0 ≤ u) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (x y : I) :
    |frozen false (ham v μ J) u y y x x| ≤ 1 := by
  apply le_of_tendsto (sensor_cooling (ham_symm v μ hs) u false y y x x).abs
  filter_upwards [eventually_ge_atTop u] with β hb
  exact sensor_le v μ hJ hs hu hb false y y x x

theorem gram_meas (g : Packet k) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (x y : I) :
    Measurable (fun v => gram g (ham v μ J) x y) := by
  unfold gram tones
  exact Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.mul (frozen_meas μ _ hJ hs _ _)

theorem gram_int (hg : windowed g) (hW : 0 < W) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (x y : I) :
    Integrable (fun v => gram g (ham v μ J) x y) (iid I W) := by
  have := iid_prob (I := I) hW
  refine (integrable_const (1:ℝ)).mono' (gram_meas g μ hJ hs x y).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs]
  exact gram_bound hg v μ hJ hs _ _

theorem frozen_out (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    {d : I → I → ℕ} (G : Layout d J t) (μ : ℝ) (hu : 0 ≤ u) (hn : Enough W t n) (x y : I) (hd : len n ≤ d x y) :
    (∫ v, |frozen false (ham v μ J) u y y x x| ∂iid I W) ≤ rate n + fail n := by
  have := iid_prob (I := I) hW
  let f (β : ℝ) (v : I → ℝ) := sensor false (ham v μ J) β u y y x x
  have hc : ∀ᶠ β in atTop, Continuous (f β) :=
    (eventually_ge_atTop 0).mono fun _ hb => sensor_ct μ u G.nn hb false _ _ _ _
  have ha : ∀ᶠ β in atTop, ∀ v, |f β v| ≤ 1 :=
    (eventually_ge_atTop u).mono fun _ hb v => sensor_le v μ G.nn G.symm hu hb _ _ _ _ _
  refine le_of_tendsto (abs_limit hc ha (fun v =>
    sensor_cooling (ham_symm v μ G.symm) u false y y x x)) ?_
  filter_upwards [eventually_ge_atTop u,hc] with β hb hc'
  exact (integral_mono (iid_int hW hc'.abs) (iid_int hW (green_ct μ u G.nn (hu.trans hb) x y))
    (fun v => link_green v μ G.nn G.symm hu hb y y x x)).trans
    (enough_green hW ht ht' hu hb μ hn G x y hd)

theorem tone_abs_avg {Ω : Type} [MeasurableSpace Ω] {A : Measure Ω} [IsFiniteMeasure A]
    (g : Packet k) {f : ℝ → Ω → ℝ} {M B : ℝ}
    (hc : ∀ i, Measurable (f (g i).2)) (ha : ∀ i v, |f (g i).2 v| ≤ M)
    (hb : ∀ i, (∫ v, |f (g i).2 v| ∂A) ≤ B) :
    (∫ v, |tones g (fun u => f u v)| ∂A) ≤ size g * B := by
  let F i v := (g i).1 * f (g i).2 v
  have hi (i) : Integrable (F i) A := by
    apply Integrable.const_mul
    refine (integrable_const M).mono' (hc i).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs]
    exact ha i v
  have hf := integrable_finsetSum univ (fun i _ => hi i)
  have hh := integral_mono hf.abs (integrable_finsetSum univ (fun i _ => (hi i).abs))
    (fun v => abs_sum_le_sum_abs (fun i => F i v) univ)
  refine hh.trans ?_
  rw [integral_finsetSum _ (fun i _ => (hi i).abs),size,sum_mul]
  refine sum_le_sum fun i _ => ?_
  simp only [F,abs_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)

theorem gram_out (hg : windowed g) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    {d : I → I → ℕ} (G : Layout d J t) (μ : ℝ) (hn : Enough W t n) (x y : I) (hd : len n ≤ d x y) :
    (∫ v, |gram g (ham v μ J) x y| ∂iid I W) ≤ size g * (rate n + fail n) := by
  have := iid_prob (I := I) hW
  exact tone_abs_avg g (f := fun u v => frozen false (ham v μ J) u y y x x)
    (fun _ => frozen_meas μ _ G.nn G.symm x y)
    (fun i v => frozen_abs v μ (hg.1 i).le G.nn G.symm x y)
    (fun i => frozen_out hW ht ht' G μ (hg.1 i).le hn x y hd)

end DirtyBH.Band
