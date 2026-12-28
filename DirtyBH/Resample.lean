module

public import DirtyBH.Pinned

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Pressure

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}


theorem integrate_lock (hW : 0 < W) (i : I) {f : (I → ℝ) → ℝ} (hf : Continuous f) :
    (∫ v, f v ∂iid I W) =
      (∫ x in -W..W, ∫ v, f (lock i x v) ∂iid I W) / (2*W) := by
  let _ := flat_prob hW
  let _ := iid_prob (I := I) hW
  have hm := resample hW i
  let F := fun z : ℝ × (I → ℝ) => f (lock i z.1 z.2)
  have hi : Integrable F ((flat W).prod (iid I W)) :=
    hm.integrable_comp_of_integrable (iid_int hW hf)
  refine Eq.trans ?_ ((integral_prod F hi).trans ?_)
  · have h := integral_map (μ := (flat W).prod (iid I W)) hm.measurable.aemeasurable hf.aestronglyMeasurable
    rw [hm.map_eq] at h
    exact h
  · rw [flat,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity),
      intervalIntegral.integral_of_le (by linarith : -W ≤ W),integral_Icc_eq_integral_Ioc,
      smul_eq_mul,div_eq_mul_inv,mul_comm]

omit [DecidableEq I] in
theorem param_iid {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] (hW : 0 < W) {f : X → (I → ℝ) → ℝ}
    (hf : Continuous (Function.uncurry f)) : Continuous fun x => ∫ v, f x v ∂iid I W := by
  simp_rw [iid_integral hW]
  exact (continuous_parametric_integral_of_continuous hf isCompact_Icc).div_const _

open intervalIntegral

theorem move_integral (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) (a : ℝ) :
    HasDerivAt (fun h => ∫ r in (a-h)..a, f h r) (f 0 a) 0 := by
  let g := fun h r => f h (h*r+a)
  have hg : Continuous (Function.uncurry g) := hf.comp
    (show Continuous (fun z : ℝ × ℝ => (z.1,z.1*z.2+a)) by fun_prop)
  have hi : Continuous (fun h => ∫ r in (-1:ℝ)..0, g h r) :=
    continuous_parametric_intervalIntegral_of_continuous' hg _ _
  have he : (∫ r in (-1:ℝ)..0, g 0 r) = f 0 a := by simp [g]
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have ht := (hi.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [zero_add,sub_zero,integral_same,g,integral_comp_mul_add (f h) (show h ≠ 0 from hh),
    mul_neg_one,mul_zero,show -h + a = a - h by ring]

theorem span_deriv (W : ℝ) (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
    HasDerivAt (fun h => (∫ r in (-W)..W, f h (r-h)) - ∫ r in (-W)..W, f h r)
      (f 0 (-W) - f 0 W) 0 := by
  refine ((move_integral f hf (-W)).sub (move_integral f hf W)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun h => by
    have hc : Continuous (f h) := hf.comp (continuous_const.prodMk continuous_id)
    simp only [Pi.sub_apply]
    rw [intervalIntegral.integral_comp_sub_right (f h),integral_interval_sub_interval_comm
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

end DirtyBH.Pressure
