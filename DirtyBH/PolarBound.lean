module

public import DirtyBH.Polarization

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


variable {u : ℝ} {a : Bool} {v : Torus L → ℝ} {R : Measure ℝ}

def pCap : ℝ := (4+2*shellCap)/2

theorem moment_bound (ht : 0 < t) (hu : 0 ≤ u) (hb : u ≤ β) (hv : v ∉ many t μ β L)
    (a : Bool) (hl : 0 < L) : |moment t μ β a v u| ≤ pCap := by
  let H := periodic t μ v
  have hd (k i : Torus L) :
      |metricSq a k i * link H β u i i k k| ≤ weighted H β u k i := by
    have g := torus (L := L) ht.le
    rw [abs_mul,metricSq,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
      ((dir_le a i k).trans (le_add_of_nonneg_right zero_le_one)) _)
      (link_green v μ g.nn g.symm hu hb _ _ _ _) (abs_nonneg _) (by positivity)
  rw [moment,abs_div,abs_neg,abs_of_pos (by positivity : (0:ℝ) < 2 * (L:ℝ)^2),
    div_le_iff₀ (by positivity)]
  unfold localDensity
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hd k i)).trans ?_)
  exact (weight_total ht hu hb hv).trans_eq (by unfold pCap; ring)

theorem cold_bound (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (hu : 0 ≤ u) (a : Bool) : |coldP W t μ u a| ≤ pCap := by
  let _ := quenched_prob hW
  apply le_of_tendsto (moment_cool hW ht ht' μ hu a).2.abs
  filter_upwards [eventually_ge_atTop u] with β hb
  obtain ⟨ω,he,hv⟩ := ((moment_limit hW ht ht' μ hu hb a).and
    (rare hW ht ht' μ (fun _ => β) (fun _ => hu.trans hb))).exists
  apply le_of_tendsto he.abs
  filter_upwards [hv,eventually_gt_atTop 0] with L hv' hl
  exact moment_bound ht hu hb hv' a hl

open Spectral

theorem transport_ward {K : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) (hu : 0 < u) :
    coldP W t μ u a - coldP W t μ 0 a =
      -u * K / 2 + ramp u (lap R) := by
  obtain ⟨rfl',hc⟩ := identified hW ht ht' h
  rw [cold_ward hW ht ht' μ hu a,rfl']
  congr 1
  simp only [ramp,intervalIntegral.integral_of_le hu.le,integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs => by rw [hc s hs.1]

theorem finite_lim {α : Type} [MeasurableSpace α] {A : Measure α} {M : ℝ}
    {f : ℝ → α → ℝ} {F : α → ℝ} (hm : AEStronglyMeasurable F A)
    (hi : ∀ u > 0, Integrable (f u) A)
    (hn : ∀ u > 0, 0 ≤ᵐ[A] f u)
    (hb : ∀ᶠ u in atTop, (∫ x, f u x ∂A) ≤ M)
    (hl : ∀ᵐ x ∂A, Tendsto (fun u => f u x) atTop (𝓝 (F x))) :
    Integrable F A := by
  have hn' : 0 ≤ᵐ[A] F := by
    filter_upwards [hl,ae_all_iff.mpr (fun n : ℕ => hn ((n:ℝ)+1) (by positivity))] with x hx h
    exact ge_of_tendsto (hx.comp (tendsto_atTop_mono
      (f := fun n : ℕ => (n:ℝ)) (g := fun n => (n:ℝ)+1)
      (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)) (Eventually.of_forall h)
  let r (n : ℕ) := (n:ℝ)+1
  have hr (n) : 0 < r n := by unfold r; positivity
  have ht : Tendsto r atTop atTop := tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
    (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have h (n : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (f (r n) x)) A :=
    (hi _ (hr n)).aemeasurable.ennreal_ofReal
  refine ⟨hm,(hasFiniteIntegral_iff_ofReal hn').mpr ?_⟩
  have he : (∫⁻ x, ENNReal.ofReal (F x) ∂A) =
      ∫⁻ x, liminf (fun n => ENNReal.ofReal (f (r n) x)) atTop ∂A :=
    lintegral_congr_ae (hl.mono fun _ hx => (ENNReal.tendsto_ofReal (hx.comp ht)).liminf_eq.symm)
  rw [he]
  refine lt_of_le_of_lt ((lintegral_liminf_le' h).trans ?_) (ENNReal.ofReal_lt_top (r := M))
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  filter_upwards [ht.eventually hb] with n hu
  rw [← ofReal_integral_eq_lintegral_ofReal (hi _ (hr n)) (hn _ (hr n))]
  exact ENNReal.ofReal_le_ofReal hu

end DirtyBH.Optics
