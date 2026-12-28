module

public import DirtyBH.Kinetic
public import DirtyBH.Thermodynamics

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Pressure

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



variable {L : ℕ} {ω : Site → ℝ}

theorem occupation_eq (t β : ℝ) (ω : Site → ℝ) (L : ℕ) (μ : ℝ) :
    occupationL t β ω L μ = densityL t β ω L μ := by
  simp only [occupationL,densityL,sampleBody,equal_time,periodic,← sum_rho,rho]

theorem pressure_bound (ht : 0 < t) (hb : 0 < β) (hw : ∀ i, ω i ∈ Set.Icc (-W) W)
    (hl : 0 < L) (μ : ℝ) :
    |pressureL t β ω L μ| ≤ Real.exp (β*(μ+4*t+W))/β := by
  obtain ⟨hlow,hhigh⟩ := part_band (torus ht.le) hb.le (v := window L ω)
    (fun i => (hw (place i)).1) μ
  have hh := Real.log_le_log (zero_lt_one.trans_le hlow) hhigh
  rw [Real.log_pow,show Fintype.card (Torus L) = L^2 by simp [Torus,sq],Nat.cast_pow] at hh
  rw [pressureL,periodic,abs_of_nonneg (div_nonneg (div_nonneg (Real.log_nonneg hlow) hb.le)
    (sq_nonneg _)),div_right_comm,div_le_div_iff_of_pos_right hb,div_le_iff₀' (by positivity)]
  exact hh.trans (mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)) (sq_nonneg _))

theorem densityL_cont (ht : 0 < t) (hb : 0 ≤ β) (ω : Site → ℝ) (L : ℕ) :
    Continuous (densityL t β ω L) := by
  have h : Continuous (fun u => periodic t u (window L ω)) := by
    have he (u) : periodic t u (window L ω) =
        periodic t 0 (window L ω) - u • total (Torus L) := by
      simpa only [periodic,zero_add] using tilt_ham (window L ω) 0 u (bond t)
    rw [funext he]
    exact continuous_const.sub (continuous_id.smul continuous_const)
  exact (avg_ct (β := β) h mass (fun u =>
    part_pos (window L ω) u (torus ht.le).nn hb)).div_const _

theorem pressureL_deriv (ht : 0 < t) (hb : 0 < β) (ω : Site → ℝ) (L : ℕ) (μ : ℝ) :
    HasDerivAt (pressureL t β ω L) (densityL t β ω L μ) μ :=
  (phi_mu (window L ω) μ (torus ht.le).nn hb).div_const _

theorem integral_limit {α : Type} {l : Filter α} [l.IsCountablyGenerated]
    {F : α → ℝ → ℝ} {f : ℝ → ℝ}
    (hc : ∀ᶠ a in l, Continuous (F a)) (hb : ∀ᶠ a in l, ∀ x, F a x ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ x, Tendsto (fun a => F a x) l (𝓝 (f x))) (u v : ℝ) :
    Tendsto (fun a => ∫ x in u..v, F a x) l (𝓝 (∫ x in u..v, f x)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_
    ?_ intervalIntegrable_const (ae_of_all _ fun x _ => h x)
  · exact hc.mono fun a ha => ha.aestronglyMeasurable
  · filter_upwards [hb] with a ha
    refine ae_of_all _ fun x _ => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (ha x).1]
    exact (ha x).2

theorem pressure_changes (ht : 0 < t) (hb : 0 < β)
    (hd : ∀ μ, Tendsto (fun L => densityL t β ω L μ) atTop (𝓝 (density W t β μ)))
    (a b : ℝ) :
    Tendsto (fun L => pressureL t β ω L b - pressureL t β ω L a) atTop
      (𝓝 (∫ u in a..b, density W t β u)) := by
  refine (integral_limit (F := densityL t β ω) (Eventually.of_forall (densityL_cont ht hb.le ω))
    (Eventually.of_forall (densityL_bound ht hb.le ω)) hd a b).congr fun L => ?_
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => pressureL_deriv ht hb ω L u) ((densityL_cont ht hb.le ω L).intervalIntegrable _ _)

def bottom (W t β : ℝ) (n : ℕ) := Real.log (β * loss n) / β - W - 4*t
def finiteP (W t β μ : ℝ) := limUnder atTop fun n => ∫ u in bottom W t β n..μ, density W t β u

theorem at_bottom (ht : 0 < t) (hb : 0 < β) (hw : ∀ i, ω i ∈ Set.Icc (-W) W)
    (hl : 0 < L) (n : ℕ) :
    |pressureL t β ω L (bottom W t β n)| ≤ loss n := by
  refine (pressure_bound ht hb hw hl _).trans_eq ?_
  rw [bottom,sub_add_cancel,sub_add_cancel,mul_div_cancel₀ _ hb.ne',
    Real.exp_log (mul_pos hb (loss_pos _)),mul_div_cancel_left₀ _ hb.ne']


theorem pressure_limit (ht : 0 < t) (hb : 0 < β) (hw : ∀ i, ω i ∈ Set.Icc (-W) W)
    (hd : ∀ μ, Tendsto (fun L => densityL t β ω L μ) atTop (𝓝 (density W t β μ))) (μ : ℝ) :
    Tendsto (fun L => pressureL t β ω L μ) atTop (𝓝 (finiteP W t β μ)) := by
  let g := fun n L => pressureL t β ω L μ - pressureL t β ω L (bottom W t β n)
  let a := fun n => ∫ u in bottom W t β n..μ, density W t β u
  have hg (n) : Tendsto (g n) atTop (𝓝 (a n)) := pressure_changes ht hb hd _ _
  have ha (n) : |a (n+1) - a n| ≤ loss n * 2 := by
    apply le_of_tendsto ((hg (n+1)).sub (hg n)).abs
    filter_upwards [eventually_gt_atTop 0] with L hl
    change |g (n+1) L - g n L| ≤ _
    unfold g
    rw [sub_sub_sub_cancel_left]
    exact (abs_sub _ _).trans ((add_le_add (at_bottom ht hb hw hl n)
      (at_bottom ht hb hw hl (n+1))).trans (by rw [loss_succ]; linarith [loss_pos n]))
  refine approx_tendsto ?_ hg (series (by norm_num) ha).1
  intro n
  filter_upwards [eventually_gt_atTop 0] with L hl
  unfold g
  rw [sub_sub_cancel]
  exact (at_bottom ht hb hw hl n).trans (by linarith [loss_pos n])

theorem pressure_ae (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (hb : 0 < β) :
    ∀ᵐ ω ∂quenched W, ∀ μ,
    Tendsto (fun L => pressureL t β ω L μ) atTop (𝓝 (finiteP W t β μ)) ∧
    Tendsto (fun L => occupationL t β ω L μ) atTop (𝓝 (density W t β μ)) := by
  filter_upwards [env_full hW,density_all hW ht ht' hb.le] with ω hw hd μ
  exact ⟨pressure_limit ht hb hw hd μ,by simp only [occupation_eq]; exact hd μ⟩

theorem pressure_int (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (hb : 0 < β) (μ : ℝ) :
    finiteP W t β μ = finiteP W t β (-W-4*t) +
      ∫ u in (-W-4*t)..μ, density W t β u := by
  let _ := quenched_prob hW
  obtain ⟨ω,hw,hd⟩ := ((env_full hW).and (density_all hW ht ht' hb.le)).exists
  have h := pressure_limit ht hb hw hd
  have he := tendsto_nhds_unique ((h μ).sub (h (-W-4*t))) (pressure_changes ht hb hd _ _)
  linarith

theorem primitive_deriv {F f : ℝ → ℝ} {a c : ℝ} (hc : Continuous f)
    (h : ∀ u, F u = c + ∫ x in a..u, f x) (μ : ℝ) :
    HasDerivAt F (f μ) μ := by
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a μ (μ := volume))
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rw [funext h]
  exact hd.const_add c

theorem finiteP_deriv (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (hb : 0 < β) (μ : ℝ) :
    HasDerivAt (finiteP W t β) (density W t β μ) μ :=
  primitive_deriv (density_cont hW ht ht' hb.le) (pressure_int hW ht ht' hb) μ

theorem vacuum_cooling (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) :
    Tendsto (fun β => finiteP W t β (-W-4*t)) atTop (𝓝 0) := by
  let _ := quenched_prob hW
  apply squeeze_zero_norm' _ (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with β hb
  obtain ⟨ω,hw,hd⟩ := ((env_full hW).and (density_all hW ht ht' hb.le)).exists
  rw [Real.norm_eq_abs]
  apply le_of_tendsto (pressure_limit ht hb hw hd (-W-4*t)).abs
  filter_upwards [eventually_gt_atTop 0] with L hl
  refine (pressure_bound ht hb hw hl _).trans_eq ?_
  rw [sub_add_cancel,neg_add_cancel,mul_zero,Real.exp_zero]
  rfl

def bulkP (W t μ : ℝ) := ∫ u in (-W-4*t)..μ, filling W t u

theorem finiteP_cooling (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ) :
    Tendsto (fun β => finiteP W t β μ) atTop (𝓝 (bulkP W t μ)) := by
  have hi := integral_limit (F := density W t)
    ((eventually_ge_atTop 0).mono (fun _ hb => density_cont hW ht ht' hb))
    ((eventually_ge_atTop 0).mono (fun _ hb => density_unit hW ht ht' hb))
    (density_cooling hW ht ht') (-W-4*t) μ
  have h := (vacuum_cooling hW ht ht').add hi
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hb
  exact (pressure_int hW ht ht' hb μ).symm

theorem bulkP_deriv (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ) :
    HasDerivAt (bulkP W t) (filling W t μ) μ :=
  primitive_deriv (a := -W-4*t) (c := 0) (filling_cont hW ht ht') (fun _ => (zero_add _).symm) μ

theorem temperature_order (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) :
    thermodynamic W t (bulkP W t) (filling W t) :=
  ⟨finiteP W t,density W t,fun _ hb => pressure_ae hW ht ht' hb,
    fun _ hb => finiteP_deriv hW ht ht' hb,fun μ =>
      ⟨finiteP_cooling hW ht ht' μ,density_cooling hW ht ht' μ⟩⟩

end DirtyBH.Pressure
