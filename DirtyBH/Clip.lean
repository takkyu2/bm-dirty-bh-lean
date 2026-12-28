module

public import DirtyBH.SolveMean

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
variable {a : ℝ}

/-- Clipped inverse, set to zero at a vanishing site energy. Such sites
are flagged separately by the first test. -/
def clip (a r : ℝ) := if 0 < r then 1/max r a else 0

theorem clip_nn (a r : ℝ) : 0 ≤ clip a r := by
  unfold clip
  split <;> positivity

theorem clip_pos (hr : 0 < t) : 0 < clip a t := by
  rw [clip,ite_eq_left hr]; positivity

@[fun_prop]
theorem clip_meas (a : ℝ) : Measurable (clip a) := by
  unfold clip
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

theorem clip_eq (_ha : 0 < a) :
    Set.EqOn (clip a) (fun r => 1/max r a) (Set.Ioc (0:ℝ) 1) := by
  intro r hr
  rw [clip,ite_eq_left hr.1]

theorem clip_int (ha : 0 < a) : IntervalIntegrable (clip a) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hc : Continuous (fun r : ℝ => 1/max r a) := by fun_prop (disch := intro r; positivity)
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (hc.intervalIntegrable 0 1)).congr_fun (clip_eq ha).symm measurableSet_Ioc

theorem clip_area (ha : 0 < a) (hb : a ≤ 1) :
    (∫ r in (0:ℝ)..1, clip a r) = 1+log (1/a) := by
  let f := fun r : ℝ => 1/max r a
  have hc : Continuous f := by unfold f; fun_prop (disch := intro r; positivity)
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc (clip_eq ha),
    ← intervalIntegral.integral_of_le zero_le_one]
  have h₁ : (∫ r in (0:ℝ)..a, f r) = 1 := by
    have h : Set.EqOn f (fun _ => 1/a) (Set.Ioc (0:ℝ) a) :=
      fun _ hr => by simp [f,max_eq_right hr.2]
    rw [intervalIntegral.integral_of_le ha.le,setIntegral_congr_fun measurableSet_Ioc h,
      ← intervalIntegral.integral_of_le ha.le,intervalIntegral.integral_const]
    simp [ha.ne']
  have h₂ : (∫ r in a..1, f r) = log (1/a) := by
    have h : Set.EqOn f (fun r => 1/r) (Set.Ioc a 1) :=
      fun _ hr => by simp [f,max_eq_left hr.1.le]
    rw [intervalIntegral.integral_of_le hb,setIntegral_congr_fun measurableSet_Ioc h,
      ← intervalIntegral.integral_of_le hb,integral_one_div (by
        rw [Set.uIcc_of_le hb]; exact fun e => ha.not_ge e.1)]
  exact (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)).symm.trans (congrArg₂ (· + ·) h₁ h₂)

theorem clip_mean (hW : 0 < W) (ha : 0 < a) (hb : a ≤ 1) :
    Integrable (fun v => clip a (level W μ v)) (flat W) ∧
    (∫ v, clip a (level W μ v) ∂flat W) ≤ 1 + log (1/a) := by
  rw [← clip_area ha hb]
  have h : ∀ r ∈ Set.Ioc (0:ℝ) 1, 1 ≤ clip a r := by
    intro r hr
    rw [clip_eq ha hr,le_div_iff₀ (by positivity),one_mul]
    exact max_le hr.2 hb
  have l : ∀ r ∉ Set.Ioc (0:ℝ) 1, clip a r ≤ 1 := by
    intro r hr
    unfold clip
    split
    · next h => exact div_le_self zero_le_one (le_max_of_le_left
        (le_of_not_ge fun hh => hr ⟨h,hh⟩))
    · exact zero_le_one
  simpa only [sub_zero] using envelope (μ := μ) hW le_rfl (clip_meas a) (clip_int ha)
    (clip_nn _) h l

end DirtyBH.Barrier
