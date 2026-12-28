module

public import DirtyBH.Lines
public import DirtyBH.Support

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


open Charge Spectral

variable {a : Bool} {u : ℝ} {S : Measure ℝ}
def dom (W t μ β : ℝ) (a : Bool) (ω : Site → ℝ) :=
  (∀ᶠ L in atTop, window L ω ∉ many t μ β L) ∧
  (∀ n, Tendsto (fun L => current t μ β (times β n) a (window L ω))
    atTop (𝓝 (bulkJ W t μ β (times β n) a)))

theorem dom_ae (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (hb : 0 < β) (a : Bool) : ∀ᵐ ω ∂quenched W, dom W t μ β a ω :=
  (rare hW ht ht' μ (fun _ => β) fun _ => hb.le).and (ae_all_iff.mpr fun n =>
    current_limit hW ht ht' μ ((half_pos hb).trans (times_mem hb n).1).le
      (times_mem hb n).2.le a)

theorem therm_cluster (ht : 0 < t) (hb : 0 < β) {ω : Site → ℝ}
    (hw : dom W t μ β a ω) :
    ∃ S, realizes β (fun u => bulkJ W t μ β u a) S ∧
      ∃ A : ℕ → Measure ℝ, (∀ L, currentLines t μ β a (window L ω) (A L)) ∧
        ∀ f, admissible β f → Tendsto (fun L => ∫ E, f E ∂A L) atTop (𝓝 (∫ E, f E ∂S)) := by
  choose A hA using fun L => lines_exist ht μ β a (window L ω)
  have h : ∀ᶠ L in atTop, Integrable (weight β) (A L) ∧
      (∫ E, weight β E ∂A L) ≤ 2 * coef t := by
    filter_upwards [hw.1,eventually_gt_atTop 0] with L hv hl
    exact ⟨lines_int (hA L) _,mass_lines ht hb.le (hA L) hv hl⟩
  obtain ⟨S,hS,hs⟩ := strip_converge (c := fun u => bulkJ W t μ β u a) hb h
    (fun n => (hw.2 n).congr fun L => (lines_lap ht hb.le (hA L) _).symm)
  exact ⟨S,hS,A,hA,hs⟩

theorem therm_lap (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (hb : 0 < β)
    (hS : realizes β (fun u => bulkJ W t μ β u a) S) (hu : 0 < u) (hu' : u < β) :
    lap S u = bulkJ W t μ β u a := by
  let _ := quenched_prob hW
  obtain ⟨ω,hw,hh⟩ := ((dom_ae hW ht ht' μ hb a).and
    (current_limit hW ht ht' μ hu.le hu'.le a)).exists
  obtain ⟨B,hB,A,hA,h⟩ := therm_cluster ht hb hw
  rw [realizes_unique hb hS hB]
  exact tendsto_nhds_unique (h _ (admissible_exp hu hu'))
    (hh.congr fun L => (lines_lap ht hb.le (hA L) _).symm)

theorem bulk_bound (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ β) (a : Bool) : |bulkJ W t μ β u a| ≤ coef t := by
  let _ := quenched_prob hW
  obtain ⟨ω,hv,hh⟩ := ((rare hW ht ht' μ (fun _ => β) fun _ => hu.trans hu').and
    (current_limit hW ht ht' μ hu hu' a)).exists
  apply le_of_tendsto hh.abs
  filter_upwards [hv,eventually_gt_atTop 0] with L hL hl
  exact current_bound ht hu hu' hL a hl

theorem thermal_mass (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (hb : 0 < β)
    (hS : realizes β (fun u => bulkJ W t μ β u a) S) (hu : 0 < u) (hu' : u < β) :
    (∫ E, weight u E ∂S) ≤ 2 * coef t := by
  have hi : Tendsto (lap S) (𝓝[>] 0) (𝓝 (lap S 0)) := by
    apply tendsto_integral_filter_of_dominated_convergence (weight β) _ _ hS.1
    · exact ae_of_all _ fun E => (show Continuous fun u => kernel u E by unfold kernel; fun_prop)
        |>.continuousWithinAt
    · exact Eventually.of_forall fun u => (ker_ct u).aestronglyMeasurable
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hb)]
      with r hr hr'
    exact ae_of_all _ fun E => by
      rw [Real.norm_eq_abs,abs_of_pos (show 0 < kernel r E from Real.exp_pos _)]
      exact exp_range (le_of_lt hr) hr'.le _
  have h (r : ℝ) (hr : 0 < r) (hr' : r < β) : lap S r ≤ coef t := by
    rw [therm_lap hW ht ht' hb hS hr hr']
    exact (le_abs_self _).trans (bulk_bound hW ht ht' μ hr.le hr'.le a)
  have h0 : lap S 0 ≤ coef t := by
    apply le_of_tendsto hi
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hb)]
      with r hr hr'
    exact h r hr hr'
  have he (E : ℝ) : weight u E = kernel 0 E + kernel u E := by simp [weight,kernel]
  simp_rw [he]
  rw [integral_add (exp_int hS.1 le_rfl hb.le) (exp_int hS.1 hu.le hu'.le),two_mul]
  exact add_le_add h0 (h u hu hu')

end DirtyBH.Optics
