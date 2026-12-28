module

public import DirtyBH.Truncate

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

theorem pieceCT {α : Type} {l : Filter α} {f : α → Bool → Site → Site → Site → ℝ}
    {F : Bool → Site → Site → Site → ℝ}
    (hf : ∀ b i j k, Tendsto (fun x => f x b i j k) l (𝓝 (F b i j k)))
    (a : Bool) (m : ℕ) :
    Tendsto (fun x => piece a m (f x)) l (𝓝 (piece a m F)) :=
  (tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (hf false i i 0)).neg.div_const _

def bulkP (W t μ β u : ℝ) (a : Bool) :=
  limUnder atTop fun n => piece a (len n) (bulkObs W t μ β u)

def coldP (W t μ u : ℝ) (a : Bool) :=
  limUnder atTop fun n => piece a (len n) (zeroObs W t μ u)

theorem moment_err (ht : 0 < t) (hu : 0 ≤ u) (hb : u ≤ β) {ω : Site → ℝ}
    (hv : window L ω ∉ many t μ β L) (a : Bool) (hl : 2*len m < L) :
    |moment t μ β a (window L ω) u - piece a (len m) (cellMean t μ β u ω L)| ≤ errP m := by
  unfold cellMean
  rw [← trunc_piece _ _ _ _ _ _ hl]
  have h : m < len m := Nat.lt_pow_self (by decide : 1 < 16)
  exact truncate_tail ht hu hb hv a (by omega)

theorem moment_limit (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (hu : 0 ≤ u) (hb : u ≤ β) (a : Bool) :
    ∀ᵐ ω ∂quenched W, Tendsto (fun L => moment t μ β a (window L ω) u) atTop
      (𝓝 (bulkP W t μ β u a)) := by
  filter_upwards [cell_limit hW ht ht' μ hu hb,
    rare hW ht ht' μ (fun _ => β) (fun _ => hu.trans hb)] with ω hω hv
  refine (approx_exists (f := fun L => moment t μ β a (window L ω) u)
    (b := fun m => piece a (len m) (bulkObs W t μ β u)) (errP_lim 2) ?_).2
  filter_upwards [eventually_ge_atTop 2] with m _
  have hc := (pieceCT (f := cellMean t μ β u ω) hω a (len m))
  filter_upwards [hv,eventually_gt_atTop (2*len m),Metric.tendsto_nhds.mp hc _ (show 0 < errP m from by unfold errP shellCap; positivity)]
    with L hv' hl h
  rw [Real.dist_eq] at h
  exact (abs_sub_le _ _ _).trans
    ((add_le_add (moment_err ht hu hb hv' a hl) h.le).trans_eq (two_mul _).symm)

theorem moment_est (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (hu : 0 ≤ u) (hb : u ≤ β) (a : Bool) :
    |bulkP W t μ β u a - piece a (len m) (bulkObs W t μ β u)| ≤ errP m := by
  let _ := quenched_prob hW
  obtain ⟨ω,hw,hω,hv⟩ := ((moment_limit hW ht ht' μ hu hb a).and
    ((cell_limit hW ht ht' μ hu hb).and
    (rare hW ht ht' μ (fun _ => β) (fun _ => hu.trans hb)))).exists
  apply le_of_tendsto (hw.sub (pieceCT (f := cellMean t μ β u ω) hω a (len m))).abs
  filter_upwards [hv,eventually_gt_atTop (2*len m)] with L hv' hl
  exact moment_err ht hu hb hv' a hl

theorem moment_cool (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (hu : 0 ≤ u) (a : Bool) :
    Tendsto (fun n => piece a (len n) (zeroObs W t μ u)) atTop (𝓝 (coldP W t μ u a)) ∧
    Tendsto (fun β => bulkP W t μ β u a) atTop (𝓝 (coldP W t μ u a)) := by
  refine (approx_exists (f := fun β => bulkP W t μ β u a)
    (b := fun m => piece a (len m) (zeroObs W t μ u)) (errP_lim 2) ?_)
  filter_upwards [eventually_ge_atTop 2] with m _
  have hc := (pieceCT (f := fun β => bulkObs W t μ β u) (obs_cool hW ht ht' μ hu) a (len m))
  filter_upwards [eventually_ge_atTop u,Metric.tendsto_nhds.mp hc _ (show 0 < errP m from by unfold errP shellCap; positivity)] with β hb h
  rw [Real.dist_eq] at h
  exact (abs_sub_le _ _ _).trans
    ((add_le_add (moment_est hW ht ht' μ hu hb a) h.le).trans_eq (two_mul _).symm)

theorem thermal_ward (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (hu : 0 < u) (hb : u ≤ β) (a : Bool) :
    bulkP W t μ β u a - bulkP W t μ β 0 a =
      -u * bulkDia W t μ β a / 2 + ramp u (fun s => bulkJ W t μ β s a) := by
  let _ := quenched_prob hW
  obtain ⟨ω,hw,hd,he,hz⟩ := ((dom_ae hW ht ht' μ (hu.trans_le hb) a).and
    ((dia_limit hW ht ht' μ (hu.le.trans hb) a).and
      ((moment_limit hW ht ht' μ hu.le hb a).and
        (moment_limit hW ht ht' μ le_rfl (hu.le.trans hb) a)))).exists
  apply tendsto_nhds_unique (he.sub hz)
  refine (((hd.const_mul (-u)).div_const 2).add (ramp_thermal hW ht ht' hw hu hb)).congr ?_
  exact fun L => (taylor_ward ht μ β u a (window L ω)).symm

theorem cold_ward (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (hu : 0 < u) (a : Bool) :
    coldP W t μ u a - coldP W t μ 0 a =
      -u * coldDia W t μ a / 2 + ramp u (fun s => coldJ W t μ s a) := by
  apply tendsto_nhds_unique ((moment_cool hW ht ht' μ hu.le a).2.sub
    (moment_cool hW ht ht' μ le_rfl a).2)
  refine ((((dia_cool hW ht ht' μ a).const_mul (-u)).div_const 2).add
    (ramp_cool hW ht ht' μ a hu)).congr' ?_
  filter_upwards [eventually_ge_atTop u] with β hb
  exact (thermal_ward hW ht ht' μ hu hb a).symm

end DirtyBH.Optics
