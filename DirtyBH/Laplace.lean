module

public import DirtyBH.FiniteMeasure

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Spectral

open scoped NNReal

def kernel (u E : ℝ) := Real.exp (-E*u)
def lap (A : Measure ℝ) (u : ℝ) := ∫ E, kernel u E ∂A

theorem ker_ct (u : ℝ) : Continuous (kernel u) := by unfold kernel; fun_prop

theorem ker_le {E u : ℝ} (he : 0 ≤ E) (hu : 0 ≤ u) : ‖kernel u E‖ ≤ 1 := by
  rw [kernel,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) hu

theorem lap_ct {A : Measure ℝ} [IsFiniteMeasure A] (ha : ∀ᵐ E ∂A, 0 ≤ E) :
    ContinuousWithinAt (lap A) (Set.Ioi 0) 0 := by
  refine continuousWithinAt_of_dominated (F := kernel) (bound := fun _ => (1:ℝ))
    (Eventually.of_forall fun u => (ker_ct u).aestronglyMeasurable) ?_
    (integrable_const _) (ae_of_all _ fun E => ?_)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact ha.mono fun E he => ker_le he (le_of_lt hu)
  · unfold kernel
    fun_prop

theorem laplace_measure {f : ℝ → ℝ} (h : Positive f)
    (hc : ContinuousWithinAt f (Set.Ioi 0) 0) :
    ∃ A : Measure ℝ, IsFiniteMeasure A ∧ (∀ᵐ E ∂A, 0 ≤ E) ∧ ∀ u, 0 ≤ u → f u = lap A u := by
  obtain ⟨B,hB,hf⟩ := unit_measure h
  let s := {y : K | 0 < y.val}
  let g := fun y : K => -Real.log y.val
  let A := (B.restrict s).map g
  have hg : Measurable g := by unfold g; fun_prop
  have hs : MeasurableSet s := measurableSet_lt measurable_const measurable_subtype_coe
  have ha : ∀ᵐ E ∂A, 0 ≤ E := by
    rw [ae_map_iff hg.aemeasurable measurableSet_Ici]
    exact ae_of_all _ fun y => neg_nonneg.mpr (Real.log_nonpos y.property.1 y.property.2)
  have hm (u : ℝ) (hu : 0 < u) : f u = lap A u := by
    let v : ℝ≥0 := ⟨u,hu.le⟩
    refine (hf v).trans ?_
    rw [lap,integral_map hg.aemeasurable (ker_ct u).aestronglyMeasurable,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s) (f := pw v) ?_]
    · refine setIntegral_congr_fun hs fun y hy => ?_
      change (y.val:ℝ) ^ u = Real.exp (- -Real.log y.val * u)
      rw [neg_neg,Real.rpow_def_of_pos hy]
    · intro y hy
      have hy' := le_antisymm (le_of_not_gt hy) y.property.1
      change (y.val:ℝ)^u = 0
      rw [hy',Real.zero_rpow hu.ne']
  refine ⟨A,inferInstance,ha,fun u hu => ?_⟩
  rcases hu.eq_or_lt with rfl|hu
  · exact tendsto_nhds_unique (hc.tendsto.congr' (eventually_mem_nhdsWithin.mono hm))
      (lap_ct ha).tendsto
  · exact hm u hu

theorem lap_mass {f : ℝ → ℝ} {A : Measure ℝ} [IsFiniteMeasure A] (ha : ∀ᵐ E ∂A, 0 ≤ E)
    (hf : ∀ u, 0 ≤ u → f u = lap A u) {d : ℝ}
    (hn : ∀ C, ¬∀ u, 0 ≤ u → f u ≤ C * Real.exp (-d*u)) : 0 < A (Set.Ico 0 d) := by
  by_contra! h
  have hd : ∀ᵐ E ∂A, E ∉ Set.Ico 0 d := by
    rw [ae_iff]
    simp only [not_not]
    exact nonpos_iff_eq_zero.mp h
  apply hn (A.real Set.univ)
  intro u hu
  rw [hf u hu,lap,← smul_eq_mul,← integral_const]
  have hi : Integrable (kernel u) A := (integrable_const (1:ℝ)).mono'
    (ker_ct u).aestronglyMeasurable (ha.mono fun E he => ker_le he hu)
  apply integral_mono_ae hi (integrable_const _)
  filter_upwards [ha,hd] with E he he'
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (le_of_not_gt (fun hh => he' ⟨he,hh⟩))) hu)

end DirtyBH.Spectral
