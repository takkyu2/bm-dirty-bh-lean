module

public import DirtyBH.Radial

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Barrier

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Real

variable {a : ℝ} {g : ℝ → ℝ}

/-- A decreasing tail can be bounded by keeping only the contribution
above a constant baseline on the unit interval. -/
theorem envelope (hW : 0 < W) (ha : 0 ≤ a) {C : ℝ}
    (hg : Measurable g) (hi : IntervalIntegrable g volume 0 1)
    (hp : ∀ r, 0 ≤ g r) (ht : ∀ r ∈ Set.Ioc (0:ℝ) 1, C ≤ g r)
    (ho : ∀ r ∉ Set.Ioc (0:ℝ) 1, g r ≤ C) :
    Integrable (fun v => g (level W μ v-a)) (flat W) ∧
    (∫ v, g (level W μ v-a) ∂flat W) ≤ ∫ r in (0:ℝ)..1, g r := by
  let _ := flat_prob hW
  let f := (Set.Ioc (0:ℝ) 1).indicator (fun r => g r-C)
  have h₁ : IntegrableOn g (Set.Ioc 0 1) := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    zero_le_one).mp hi
  have h₂ : IntegrableOn (fun _ : ℝ => C) (Set.Ioc 0 1) :=
    integrableOn_const (by simp)
  have hf : Integrable f := (h₁.sub h₂).integrable_indicator measurableSet_Ioc
  have hh : ∀ r, 0 ≤ f r := by
    intro r
    unfold f
    rw [Set.indicator]
    split
    · exact sub_nonneg.mpr (ht _ ‹_›)
    · exact le_rfl
  obtain ⟨h₃,h₄⟩ := radial (μ := μ) hW ha hf hh
    (fun r hr => Set.indicator_of_notMem (show r ∉ Set.Ioc (0:ℝ) 1 from fun he => hr.not_gt he.1) _)
  have hx (r : ℝ) : g r ≤ C+f r := by
    unfold f
    by_cases h : r ∈ Set.Ioc (0:ℝ) 1
    · rw [Set.indicator_of_mem h]; linarith
    rw [Set.indicator_of_notMem h,add_zero]
    exact ho r h
  have hm : Measurable (fun v => g (level W μ v-a)) := by unfold level; fun_prop
  have hy : Integrable (fun v => C+f (level W μ v-a)) (flat W) :=
    (integrable_const C).add h₃
  have hz := hy.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun r => by rw [Real.norm_eq_abs,abs_of_nonneg (hp _)]; exact hx _)
  refine ⟨hz,(integral_mono hz hy fun v => hx _).trans ?_⟩
  rw [integral_add (integrable_const _) h₃,integral_const,probReal_univ,one_smul]
  rw [intervalIntegral.integral_of_le zero_le_one]
  unfold f at h₄
  rw [integral_indicator measurableSet_Ioc,integral_sub h₁ h₂,setIntegral_const,
    Real.volume_real_Ioc] at h₄
  simp only [sub_zero,max_eq_left zero_le_one,one_smul] at h₄
  linarith

end DirtyBH.Barrier
