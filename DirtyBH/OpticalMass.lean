module

public import DirtyBH.ConductiveWeight
public import DirtyBH.Window

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}

open Spectral Neutral
variable {u E K ν r : ℝ} {R : Measure ℝ} {a : Bool}


theorem optical_eq (hp : ∀ᵐ E ∂R, 0 < E) {S : Set ℝ} (hs : MeasurableSet S) :
    (optical R).real S = ∫ E in S, Real.pi/E ∂R := by
  rw [measureReal_def,optical,withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae ((ae_restrict_of_ae hp).mono
    fun E he => div_nonneg Real.pi_pos.le he.le)
    (by apply Measurable.aestronglyMeasurable; fun_prop)).symm

theorem optical_int (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) : Integrable (fun E => Real.pi/E) R := by
  simp_rw [div_eq_mul_inv]
  exact (drude_sum hW ht ht' h).1.const_mul _

theorem optical_total (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) : IsFiniteMeasure (optical R) ∧
    (optical R).real Set.univ = Real.pi * K / 2 := by
  have hp := support_positive hW ht ht' h
  constructor
  · refine ⟨?_⟩
    rw [optical,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (optical_int hW ht ht' h)
        (hp.mono fun E he => div_nonneg Real.pi_pos.le he.le)]
    exact ENNReal.ofReal_lt_top
  · rw [optical_eq hp MeasurableSet.univ,setIntegral_univ,(drude_sum hW ht ht' h).2]
    simp_rw [div_eq_mul_inv]
    rw [integral_const_mul]
    ring

theorem optical_kernel (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) (ν : ℝ) :
    matsubara K R ν =
      2/Real.pi * ∫ E, ν^2/(E^2+ν^2) ∂optical R := by
  rw [optical,integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),(matsubara_eq hW ht ht' h ν).2,
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [support_positive hW ht ht' h] with E he
  rw [ENNReal.toReal_ofReal (div_nonneg Real.pi_pos.le he.le),smul_eq_mul,absorb]
  have : 0 < Real.pi := Real.pi_pos
  have : 0 < E^2 + ν^2 := by positivity
  field_simp


theorem cumulative_est (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) {B : ℝ} (hb : 0 < B) (hr : 0 < r) :
    (optical R).real (Set.Ioc 0 (B*r)) ≤
      (Real.pi * B * Real.exp B) * r * coldP W t μ r⁻¹ a := by
  have hp := support_positive hW ht ht' h
  have hu : 0 < r⁻¹ := by positivity
  have hi := weight_int hW ht ht' h hu.le
  let C := (Real.pi * B * Real.exp B) * r
  have hc : 0 < C := by unfold C; positivity
  have hh : ∀ E ∈ Set.Ioc (0:ℝ) (B*r), Real.pi/E ≤ C * decayWeight r⁻¹ E := by
    intro E he
    have he₁ : 0 < E := he.1
    have he₂ : E/r ≤ B := (div_le_iff₀ hr).mpr he.2
    have he₃ : 1 ≤ Real.exp B * kernel r⁻¹ E := by
      rw [kernel,← Real.exp_add,Real.one_le_exp_iff]
      rw [div_eq_mul_inv] at he₂
      linarith
    have hh := he.2.trans (le_mul_of_one_le_right (mul_pos hb hr).le he₃)
    unfold C decayWeight
    field_simp
    rw [one_div]
    linarith only [hh]
  rw [optical_eq hp measurableSet_Ioc,← weight_integral hW ht ht' h hu,← integral_const_mul]
  exact (setIntegral_mono_on (optical_int hW ht ht' h).integrableOn
    (hi.const_mul C).integrableOn measurableSet_Ioc hh).trans
    (setIntegral_le_integral (hi.const_mul C) (Eventually.of_forall fun E =>
      mul_nonneg hc.le (div_nonneg (Real.exp_pos _).le (sq_nonneg _))))

theorem cumulative_log (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) {B : ℝ} (hb : 0 < B) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (optical R).real (Set.Ioc 0 (B*r)) ≤
      (Real.pi * B * Real.exp B * logPrice W) * r^3 * (Real.log r⁻¹)^41 := by
  filter_upwards [self_mem_nhdsWithin,tendsto_inv_nhdsGT_zero.eventually
    (log_decay hW ht ht' μ a)] with r hr hd
  change 0 < r at hr
  refine (cumulative_est hW ht ht' h hb hr).trans ((mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans hd) (by positivity)).trans_eq ?_)
  simp only [div_eq_mul_inv,← inv_pow,inv_inv]
  ring


theorem cumulative_power (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) {B δ : ℝ} (hb : 0 < B) (hd : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (optical R).real (Set.Ioc 0 (B*r)) ≤ r^(3-δ) := by
  have hd' : 0 < δ/2 := by positivity
  let C := Real.pi * B * Real.exp B
  have hl := tendsto_rpow_atTop hd'
  filter_upwards [self_mem_nhdsWithin,tendsto_inv_nhdsGT_zero.eventually
    (power_decay hW ht ht' μ a hd'),tendsto_inv_nhdsGT_zero.eventually
    (hl.eventually (eventually_ge_atTop (C * logPrice W)))] with r hr h₁ h₂
  change 0 < r at hr
  have hx : 0 < C := by unfold C; positivity
  calc
    _ ≤ C*r*coldP W t μ r⁻¹ a := cumulative_est hW ht ht' h hb hr
    _ ≤ C*r*(logPrice W*(r⁻¹)^(δ/2-2)) := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans h₁) (by positivity)
    _ = (C * logPrice W)*r*(r⁻¹)^(δ/2-2) := by ring
    _ ≤ (r⁻¹)^(δ/2)*r*(r⁻¹)^(δ/2-2) := by gcongr
    _ = _ := by
      rw [mul_right_comm,← Real.rpow_add (by positivity),Real.inv_rpow hr.le,
        ← Real.rpow_neg hr.le,← Real.rpow_add_one hr.ne']
      congr 1
      ring

theorem band_upper (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) {x y δ : ℝ} (hx : 0 < x) (hy : x < y) (hd : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), band W x y R r ≤ r^(3-δ) := by
  have := (optical_total hW ht ht' h).1
  filter_upwards [self_mem_nhdsWithin,cumulative_power hW ht ht' h
    (mul_pos (hx.trans hy) hW) hd] with r hr hu
  change 0 < r at hr
  exact (measureReal_mono (fun E (hE : E ∈ Set.Ioo (x*W*r) (y*W*r)) =>
    show E ∈ Set.Ioc (0:ℝ) (y*W*r) from ⟨lt_trans (by positivity) hE.1,hE.2.le⟩)).trans hu

end DirtyBH.Optics
