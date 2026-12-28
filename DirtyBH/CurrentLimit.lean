module

public import DirtyBH.CurrentTail

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


variable {u : ℝ} {m : ℕ}

def cellMean (t μ β u : ℝ) (ω : Site → ℝ) (L : ℕ) (b : Bool) (i j k : Site) :=
  spatial (globalObs t μ β u b i j k (window L ω))

theorem cell_limit (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (hu : 0 ≤ u) (hb : u ≤ β) :
    ∀ᵐ ω ∂quenched W, ∀ b i j k,
      Tendsto (fun L => cellMean t μ β u ω L b i j k) atTop (𝓝 (bulkObs W t μ β u b i j k)) :=
  ae_all_iff.mpr fun b => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    ae_all_iff.mpr fun k => obs_limit hW ht ht' μ hu hb b i j k

theorem dia_limit (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (hb : 0 ≤ β) (a : Bool) :
    ∀ᵐ ω ∂quenched W, Tendsto (fun L => dia t μ β a (window L ω)) atTop
      (𝓝 (bulkDia W t μ β a)) := by
  filter_upwards [cell_limit hW ht ht' μ le_rfl hb] with ω hω
  refine (seeCT (f := cellMean t μ β 0 ω) hω t a 0).1.congr' ?_
  filter_upwards [eventually_gt_atTop 8] with L hl
  exact (dia_eq _ _ _ _ _ hl).symm

theorem dia_cool (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ) (a : Bool) :
    Tendsto (fun β => bulkDia W t μ β a) atTop (𝓝 (coldDia W t μ a)) :=
  (seeCT (f := fun β => bulkObs W t μ β 0) (obs_cool hW ht ht' μ le_rfl) t a 0).1

theorem current_limit (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (hu : 0 ≤ u) (hb : u ≤ β) (a : Bool) :
    ∀ᵐ ω ∂quenched W, Tendsto (fun L => current t μ β u a (window L ω)) atTop
      (𝓝 (bulkJ W t μ β u a)) := by
  filter_upwards [cell_limit hW ht ht' μ hu hb,
    rare hW ht ht' μ (fun _ => β) (fun _ => hu.trans hb)] with ω hω hv
  refine (approx_exists (f := fun L => current t μ β u a (window L ω))
    (b := fun m => seeCurrent t a m (bulkObs W t μ β u)) (loss_limit t 2) ?_).2
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hc := (seeCT (f := cellMean t μ β u ω) hω t a m).2
  filter_upwards [hv,eventually_gt_atTop (4*m),Metric.tendsto_nhds.mp hc _ (loss_pos ht hm)]
    with L hv' hl h
  rw [Real.dist_eq] at h
  exact (abs_sub_le _ _ _).trans
    ((add_le_add (current_err ht hu hb hv' a hl hm) h.le).trans_eq (two_mul _).symm)

theorem current_est (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (hu : 0 ≤ u) (hb : u ≤ β) (a : Bool) (hm : 2 ≤ m) :
    |bulkJ W t μ β u a - seeCurrent t a m (bulkObs W t μ β u)| ≤ loss t m := by
  let _ := quenched_prob hW
  obtain ⟨ω,hw,hω,hv⟩ := ((current_limit hW ht ht' μ hu hb a).and
    ((cell_limit hW ht ht' μ hu hb).and
    (rare hW ht ht' μ (fun _ => β) (fun _ => hu.trans hb)))).exists
  apply le_of_tendsto (hw.sub (seeCT (f := cellMean t μ β u ω) hω t a m).2).abs
  filter_upwards [hv,eventually_gt_atTop (4*m)] with L hv' hl
  exact current_err ht hu hb hv' a hl hm

theorem current_cool (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (hu : 0 ≤ u) (a : Bool) :
    Tendsto (fun β => bulkJ W t μ β u a) atTop (𝓝 (coldJ W t μ u a)) := by
  refine (approx_exists (f := fun β => bulkJ W t μ β u a)
    (b := fun m => seeCurrent t a m (zeroObs W t μ u)) (loss_limit t 2) ?_).2
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hc := (seeCT (f := fun β => bulkObs W t μ β u) (obs_cool hW ht ht' μ hu) t a m).2
  filter_upwards [eventually_ge_atTop u,Metric.tendsto_nhds.mp hc _ (loss_pos ht hm)] with β hb h
  rw [Real.dist_eq] at h
  exact (abs_sub_le _ _ _).trans
    ((add_le_add (current_est hW ht ht' μ hu hb a hm) h.le).trans_eq (two_mul _).symm)

end DirtyBH.Optics
