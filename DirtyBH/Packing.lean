module

public import DirtyBH.Spacing

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {D A : Set (I → ℝ)}

omit [DecidableEq I] in
theorem shift_le (hW : 0 < W) (A : Set (I → ℝ)) (a : I → ℝ) :
    iid I W ((fun v => v+a) ⁻¹' (A ∩ box I (-W) W)) ≤ iid I W A := by
  have hm : MeasurableSet (box I (-W) W) := measurableSet_Icc
  rw [iid_eq I hW,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul,
    Measure.restrict_apply' hm,Measure.restrict_apply' hm]
  apply mul_le_mul_right
  have hp := measurePreserving_add_right (volume : Measure (I → ℝ)) a
  let S := A ∩ box I (-W) W
  refine (measure_mono (Set.inter_subset_left.trans (Set.preimage_mono
    (subset_toMeasurable volume S)))).trans_eq ?_
  rw [hp.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
    measure_toMeasurable]

omit [DecidableEq I] in
/-- A realization may select its own translation from a finite set. We charge the
entire cardinality and need no measurable choice. -/
theorem packing {α : Type} [Fintype α] (hW : 0 < W) (t : α → I → ℝ)
    (h : ∀ v ∈ D, ∃ i, v + t i ∈ A ∩ box I (-W) W) :
    (iid I W).real D ≤ (Fintype.card α:ℝ) * (iid I W).real A := by
  let _ := iid_prob (I := I) hW
  let E := fun i => (fun v => v+t i) ⁻¹' (A ∩ box I (-W) W)
  have h' : D ⊆ ⋃ i, E i := fun v hv => Set.mem_iUnion.mpr (h v hv)
  refine (measureReal_mono h').trans ((measureReal_iUnion_fintype_le E).trans ?_)
  have hi (i) : (iid I W).real (E i) ≤ (iid I W).real A :=
    ENNReal.toReal_mono (measure_ne_top _ _) (shift_le hW A (t i))
  simpa using sum_le_sum (s := univ) (fun i _ => hi i)

omit [DecidableEq I] in
theorem packing_integral {α : Type} [Fintype α] (hW : 0 < W) (t : α → I → ℝ)
    {f : (I → ℝ) → ℝ} (hf : Integrable f (iid I W)) (hp : ∀ v, 0 ≤ f v)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ v ∈ D, ∃ i, c ≤ f (v+t i) ∧ v+t i ∈ box I (-W) W) :
    c * (iid I W).real D ≤ (Fintype.card α:ℝ) * ∫ v, f v ∂iid I W := by
  have hb := packing (A := {v | c ≤ f v}) hW t h
  have ha := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hp) hf c
  refine (mul_le_mul_of_nonneg_left hb hc).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

end DirtyBH.Res
