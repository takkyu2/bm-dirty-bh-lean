module

public import DirtyBH.DynamicWard

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


open Spectral
variable {u : ℝ} {a : Bool} {ω : Site → ℝ}

theorem accel_converge (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (hb : 0 < β)
    (hw : dom W t μ β a ω) (hu : 0 < u) (hu' : u < β) :
    Tendsto (fun L => accel t μ β a (window L ω) u) atTop (𝓝 (bulkJ W t μ β u a)) := by
  obtain ⟨S,hS,A,hA,ha⟩ := therm_cluster ht hb hw
  have hc : Tendsto (fun L => current t μ β u a (window L ω)) atTop
      (𝓝 (bulkJ W t μ β u a)) := by
    rw [← therm_lap hW ht ht' hb hS hu hu']
    exact (ha _ (admissible_exp hu hu')).congr fun L => lines_lap ht hb.le (hA L) u
  have hz : Tendsto (fun L => accel t μ β a (window L ω) u - current t μ β u a (window L ω))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := coef t * 16)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    filter_upwards [hw.1,eventually_gt_atTop 0] with L hL hl
    rw [Real.norm_eq_abs]
    exact accel_bound ht hu.le hu'.le hL a hl
  simpa only [sub_add_cancel,zero_add] using hz.add hc

theorem ramp_limit {α : Type} {l : Filter α} [l.IsCountablyGenerated] (hu : 0 < u)
    {f : α → ℝ → ℝ} {F : ℝ → ℝ} (M : ℝ)
    (hm : ∀ᶠ n in l, AEStronglyMeasurable (f n) (volume.restrict (Set.Ioo 0 u)))
    (hb : ∀ᶠ n in l, ∀ s ∈ Set.Ioo 0 u, |f n s| ≤ M)
    (hf : ∀ s ∈ Set.Ioo 0 u, Tendsto (fun n => f n s) l (𝓝 (F s))) :
    Tendsto (fun n => ramp u (f n)) l (𝓝 (ramp u F)) := by
  simp only [ramp,intervalIntegral.integral_of_le hu.le,integral_Ioc_eq_integral_Ioo]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => u * M) ?_ ?_
    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) ?_
  · exact hm.mono fun n hn => (aestronglyMeasurable_const.sub aestronglyMeasurable_id).mul hn
  · filter_upwards [hb] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2.le)]
    exact mul_le_mul (sub_le_self _ hs.1.le) (hn s hs) (abs_nonneg _) hu.le
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact tendsto_const_nhds.mul (hf s hs)

theorem ramp_thermal (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hw : dom W t μ β a ω) (hu : 0 < u) (hu' : u ≤ β) :
    Tendsto (fun L => ramp u (accel t μ β a (window L ω))) atTop
      (𝓝 (ramp u fun s => bulkJ W t μ β s a)) := by
  refine ramp_limit hu (coef t*16+coef t)
    (Eventually.of_forall fun _ => (accel_ct _ _ _ _ _).aestronglyMeasurable) ?_
    (fun _ hs => accel_converge hW ht ht' (hu.trans_le hu') hw hs.1 (hs.2.trans_le hu'))
  filter_upwards [hw.1,eventually_ge_atTop 1] with L hL hl
  intro s hs
  have hb := hs.2.le.trans hu'
  have he := accel_bound ht hs.1.le hb hL a hl
  have e := abs_sub_le (accel t μ β a (window L ω) s) (current t μ β s a (window L ω)) 0
  simp only [sub_zero] at e
  exact e.trans (add_le_add
    (he.trans (div_le_self (by unfold coef shellCap; positivity) (by exact_mod_cast hl)))
    (current_bound ht hs.1.le hb hL a hl))

theorem lap_meas (A : Measure ℝ) [IsFiniteMeasure A] : StronglyMeasurable (lap A) := by
  exact StronglyMeasurable.integral_prod_right (ν := A) (f := kernel)
    (show Continuous (Function.uncurry kernel) by unfold Function.uncurry kernel; fun_prop).stronglyMeasurable

theorem ramp_cool (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (a : Bool) (hu : 0 < u) :
    Tendsto (fun β => ramp u fun s => bulkJ W t μ β s a) atTop
      (𝓝 (ramp u fun s => coldJ W t μ s a)) := by
  obtain ⟨S,hS⟩ := thermal_choices hW ht ht' μ a
  refine ramp_limit hu (coef t) ?_ ?_ (fun s hs => current_cool hW ht ht' μ hs.1.le a)
  · filter_upwards [eventually_gt_atTop u] with β hb
    have hs := hS β (hu.trans hb)
    have := finite_weight hs.1
    refine (lap_meas (S β)).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hh
    exact therm_lap hW ht ht' (hu.trans hb) hs hh.1 (hh.2.trans hb)
  · filter_upwards [eventually_gt_atTop u] with β hb
    exact fun s hs => bulk_bound hW ht ht' μ hs.1.le (hs.2.trans hb).le a

end DirtyBH.Optics
