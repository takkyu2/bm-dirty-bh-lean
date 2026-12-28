module

public import DirtyBH.Arch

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
variable {u E K : ℝ} {R : Measure ℝ} {a : Bool}

def triangle (u E : ℝ) := arch u E / u

theorem triangle_integral (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) (hu : 0 < u) :
    ∫ E, triangle u E ∂R = K/2 + (coldP W t μ u a - coldP W t μ 0 a) / u := by
  have := h.1
  have hw := transport_ward hW ht ht' h hu
  rw [(ramp_formula h.2.1 hu.le).2] at hw
  unfold triangle
  rw [integral_div,hw]
  field_simp
  ring

theorem triangle_int [IsFiniteMeasure R] (h : ∀ᵐ E ∂R, 0 ≤ E) (hu : 0 < u) :
    Integrable (triangle u) R := (ramp_formula h hu.le).1.div_const _

theorem triangle_lim (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) :
    Tendsto (fun u => ∫ E, triangle u E ∂R) atTop (𝓝 (K/2)) := by
  have hd : Tendsto (fun u => (coldP W t μ u a - coldP W t μ 0 a) / u) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := pCap+pCap)).div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop 0] with u hu
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hu]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add
      (cold_bound hW ht ht' μ hu.le a) (cold_bound hW ht ht' μ le_rfl a))) hu.le
  have e := hd.const_add (K/2)
  rw [add_zero] at e
  exact e.congr' ((eventually_gt_atTop 0).mono fun _ hu =>
    (triangle_integral hW ht ht' h hu).symm)

theorem support_positive (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) : ∀ᵐ E ∂R, 0 < E := by
  have := h.1
  have hb := (triangle_lim hW ht ht' h).eventually (gt_mem_nhds (lt_add_one _))
  have hz : R.real {0} = 0 := by
    by_contra hn
    have hp : 0 < R.real {0} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
    have hi : Tendsto (fun u : ℝ => R.real {0} * (u / 2)) atTop atTop :=
      Tendsto.const_mul_atTop hp (tendsto_id.atTop_div_const (by norm_num))
    obtain ⟨u,hu,hh,hb'⟩ := ((eventually_gt_atTop 0).and
      ((hi.eventually (eventually_gt_atTop (K/2+1))).and hb)).exists
    apply (not_le.mpr (hb'.trans hh))
    change R.real {0} • (u/2) ≤ _
    rw [← setIntegral_const]
    have he : ∀ E ∈ ({0} : Set ℝ), u/2 = triangle u E := by
      rintro _ rfl
      rw [triangle,arch_zero]
      field_simp
    rw [setIntegral_congr_fun (measurableSet_singleton _) he]
    exact setIntegral_le_integral (triangle_int h.2.1 hu)
      (ae_of_all _ fun E => div_nonneg (arch_nn hu.le E) hu.le)
  have he : ∀ᵐ E ∂R, E ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz
  exact (h.2.1.and he).mono fun _ hE => hE.1.lt_of_ne hE.2.symm

theorem exp_decay (hE : 0 < E) : Tendsto (fun u => kernel u E) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hE))

theorem triangle_point (hE : 0 < E) : Tendsto (fun u => triangle u E) atTop (𝓝 E⁻¹) := by
  have h := (((tendsto_const_nhds (x := (1:ℝ))).sub (exp_decay hE)).div_const (E^2)).div_atTop
    (tendsto_id : Tendsto (fun u : ℝ => u) atTop atTop)
  have h' := (tendsto_const_nhds (x := E⁻¹)).sub h
  rw [sub_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [triangle,arch_eq hE,id_eq]
  field_simp

theorem triangle_bound (hu : 0 < u) (hE : 0 < E) :
    |triangle u E| ≤ E⁻¹ := by
  rw [triangle,abs_of_nonneg (div_nonneg (arch_nn hu.le _) hu.le),arch_eq hE,
    div_le_iff₀ hu]
  have hl := ker_le hE.le hu.le
  rw [Real.norm_eq_abs] at hl
  exact (sub_le_self _ (div_nonneg (sub_nonneg.mpr
    ((le_abs_self _).trans hl)) (sq_nonneg _))).trans_eq (by ring)


theorem drude_sum (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) :
    Integrable (fun E => E⁻¹) R ∧ K = 2 * ∫ E, E⁻¹ ∂R := by
  have := h.1
  have hl := triangle_lim hW ht ht' h
  have hp := support_positive hW ht ht' h
  have hf : ∀ᵐ E ∂R, Tendsto (fun u => triangle u E) atTop (𝓝 E⁻¹) :=
    hp.mono fun _ he => triangle_point he
  have ha : Integrable (fun E => E⁻¹) R := finite_lim (f := triangle)
    (by fun_prop) (fun _ => triangle_int h.2.1) (fun _ hu => ae_of_all _ fun E =>
      div_nonneg (arch_nn hu.le E) hu.le)
    (hl.eventually (ge_mem_nhds (lt_add_one _))) hf
  refine ⟨ha,?_⟩
  have hh : K/2 = ∫ E, E⁻¹ ∂R := by
    apply tendsto_nhds_unique hl
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ ha hf
    · exact (eventually_gt_atTop 0).mono fun _ hu => (triangle_int h.2.1 hu).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with u hu
      exact hp.mono fun _ he => (Real.norm_eq_abs _).le.trans (triangle_bound hu he)
  linarith

end DirtyBH.Optics
