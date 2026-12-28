module

public import DirtyBH.PolarBound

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
variable {u E K : ℝ} {R : Measure ℝ}

def arch (u E : ℝ) := ∫ s in (0:ℝ)..u, (u-s) * kernel s E

theorem arch_zero (u : ℝ) : arch u 0 = u^2/2 := by
  simp only [arch,kernel,neg_zero,zero_mul,Real.exp_zero,mul_one]
  rw [intervalIntegral.integral_sub (intervalIntegrable_const) (by exact continuous_id.intervalIntegrable _ _),
    integral_id,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem arch_eq (hE : 0 < E) (u : ℝ) :
    arch u E = u / E - (1 - kernel u E) / E^2 := by
  let F (s : ℝ) := kernel s E * ((s-u)/E + 1/E^2)
  have h (s : ℝ) : HasDerivAt F ((u-s)*kernel s E) s := by
    have he := ((hasDerivAt_id' s).const_mul (-E)).exp
    have hh := ((((hasDerivAt_id' s).sub_const u).div_const E).add_const (1/E^2))
    refine (he.mul hh).congr_deriv ?_
    unfold kernel
    field_simp
    ring
  rw [arch,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    ((show Continuous fun s => (u-s)*kernel s E by unfold kernel; fun_prop).intervalIntegrable 0 u)]
  have h0 : kernel 0 E = 1 := by simp [kernel]
  unfold F
  rw [h0]
  field_simp
  ring

theorem arch_nn (hu : 0 ≤ u) (E : ℝ) : 0 ≤ arch u E := by
  rw [arch,intervalIntegral.integral_of_le hu]
  exact setIntegral_nonneg measurableSet_Ioc fun s hs =>
    mul_nonneg (sub_nonneg.mpr hs.2) (Real.exp_pos _).le

theorem ramp_formula [IsFiniteMeasure R] (hR : ∀ᵐ E ∂R, 0 ≤ E) (hu : 0 ≤ u) :
    Integrable (arch u) R ∧ ramp u (lap R) = ∫ E, arch u E ∂R := by
  let f (s E : ℝ) := (u-s)*kernel s E
  let P := volume.restrict (Set.Ioc 0 u)
  have : IsFiniteMeasure P := ⟨by
    unfold P; rw [Measure.restrict_apply_univ,Real.volume_Ioc]; finiteness⟩
  have hi : Integrable (Function.uncurry f) (P.prod R) := by
    refine (integrable_const u).mono' (show Continuous (Function.uncurry f) by
      unfold f Function.uncurry kernel; fun_prop).aestronglyMeasurable ?_
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      filter_upwards [hR] with E hE
      change ‖(u-s)*kernel s E‖ ≤ _
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2)]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr hs.2) (ker_le hE hs.1.le)).trans
        (sub_le_self _ hs.1.le)
    · unfold Function.uncurry f kernel
      exact measurableSet_le (by fun_prop) measurable_const
  have he : arch u = fun E => ∫ s, f s E ∂P := by
    funext E
    rw [arch,intervalIntegral.integral_of_le hu]
  rw [he,← integral_integral_swap hi,ramp,intervalIntegral.integral_of_le hu]
  refine ⟨hi.integral_prod_right,?_⟩
  simp only [f,P,lap,integral_const_mul]

end DirtyBH.Optics
