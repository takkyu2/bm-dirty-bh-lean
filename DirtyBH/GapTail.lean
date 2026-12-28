module

public import DirtyBH.Isolation

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {G : ℝ}

theorem swing0_meas (μ G : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i) :
    Measurable (swing0 J μ G) := by
  refine measurable_of_tendsto_metrizable (f := fun n : ℕ => swing J μ n G)
    (fun n => (swing_ct μ G hJ (Nat.cast_nonneg n)).measurable) ?_
  exact tendsto_pi_nhds.mpr fun v => (swing_limit μ G hs v).comp tendsto_natCast_atTop_atTop

theorem swing0_tail (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hW : 0 < W) (hg : 0 < G) (hw : G ≤ W) :
    (iid I W).real {v | 1 ≤ swing0 J μ G v} ≤ (Fintype.card I:ℝ)^2 * (G/W) := by
  let _ := iid_prob (I := I) hW
  have hp (v : I → ℝ) : 0 ≤ swing0 J μ G v := by
    apply ge_of_tendsto (swing_limit μ G hs v)
    filter_upwards [eventually_ge_atTop 0] with β hb
    exact swing_nn μ hJ hb hg.le v
  have h (β : ℝ) (hb : 0 ≤ β) (v : I → ℝ) : ‖swing J μ β G v‖ ≤ (Fintype.card I:ℝ) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (swing_nn μ hJ hb hg.le v),swing]
    exact (sub_le_self _ (mean_range v _ hJ hb).1).trans (mean_range v _ hJ hb).2
  have hi : Integrable (swing0 J μ G) (iid I W) := by
    apply (integrable_const (Fintype.card I:ℝ)).mono' (swing0_meas μ G hJ hs).aestronglyMeasurable
    exact ae_of_all _ fun v => le_of_tendsto (swing_limit μ G hs v).norm
      ((eventually_ge_atTop 0).mono fun β hb => h _ hb v)
  have ht : Tendsto (fun β => ∫ v, swing J μ β G v ∂iid I W) atTop
      (𝓝 (∫ v, swing0 J μ G v ∂iid I W)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (Fintype.card I:ℝ))
      ?_ ?_ (integrable_const _) (ae_of_all _ (swing_limit μ G hs))
    · filter_upwards [eventually_ge_atTop 0] with β hb
      exact (swing_ct μ G hJ hb).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 0] with β hb
      exact ae_of_all _ (h β hb)
  have hh := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hp) hi 1
  rw [one_mul] at hh
  exact hh.trans (le_of_tendsto ht ((eventually_ge_atTop 0).mono fun β hb =>
    swing_expect μ hJ hb hW hg.le hw))

theorem finite_gap (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hW : 0 < W) (hg : 0 < G) (hw : G ≤ W) :
    (sample I W).real {v | ¬∃ (U : (Mat I)ˣ) (e : Conf I → ℝ) (i : Conf I),
      ↑U⁻¹ = (U.val)ᵀ ∧ ham v μ J = ↑U * diagonal e * ↑U⁻¹ ∧
      ∀ j, j ≠ i → e i + G ≤ e j} ≤ (Fintype.card I:ℝ)^2 * (G/W) := by
  let _ := iid_prob (I := I) hW
  let _ : IsProbabilityMeasure (sample I W) := iid_prob hW
  refine le_trans ?_ (swing0_tail μ hJ hs hW hg hw)
  refine measureReal_mono ?_
  intro v hv
  change 1 ≤ swing0 J μ G v
  refine le_of_not_gt fun he => ?_
  obtain ⟨B,i,hi,_⟩ := isolated hJ hs hg (v := v) (μ := μ) he
  exact hv ⟨B.U,B.e,i,B.orth,B.form,hi⟩

end DirtyBH.Res
