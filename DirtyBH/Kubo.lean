module

public import DirtyBH.PhaseVar

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


open scoped Matrix.Norms.Operator
open NormedSpace
variable {α : Type} [Fintype α] [DecidableEq α]

def ctrR (B : CMat α) : CMat α →L[ℝ] ℂ where
  toFun M := trace (M * B)
  map_add' M N := by rw [add_mul,trace_add]
  map_smul' c M := by rw [smul_mul_assoc,trace_smul]; rfl
  cont := (continuous_id.mul continuous_const).matrix_trace

theorem trace_sand (A B : CMat α) :
    trace ((∫ u in (0:ℝ)..1, sand A B A u) * B) =
      ∫ u in (0:ℝ)..1, trace (sand A B A u * B) :=
  ((ctrR B).intervalIntegral_comp_comm ((sand_ct A B A).intervalIntegrable 0 1
    (μ := volume))).symm

def imag (β : ℝ) (R : Mat I) := ((β:ℂ)*Complex.I) • complexify R

theorem imag_square (H R : Mat I) (β u : ℝ) :
    trace (sand ((-β) • complexify H) (imag β R) ((-β) • complexify H) u * (imag β R)) =
      (-(β:ℂ)^2) * ((trace (heat H (β-β*u) * R * heat H (β*u) * R):ℝ):ℂ) := by
  have h : ((β:ℂ)*Complex.I) * (β*Complex.I) = -(β:ℂ)^2 := by
    rw [mul_mul_mul_comm,Complex.I_mul_I]
    ring
  rw [sand,smul_smul,smul_smul,show (1-u) * -β = -(β-β*u) by ring,
    show u * -β = -(β*u) by ring,cx_heat,cx_heat]
  simp only [imag,mul_smul_comm,smul_mul_assoc,trace_smul,smul_eq_mul,← mul_assoc,h,
    ← map_mul,cx_trace]

theorem integrated_square (H R : Mat I) (hb : 0 < β) :
    trace ((∫ u in (0:ℝ)..1, sand ((-β) • complexify H) (imag β R) ((-β) • complexify H) u)
      * imag β R) =
      ((-β * ∫ u in (0:ℝ)..β, trace (heat H (β-u) * R * heat H u * R) : ℝ):ℂ) := by
  rw [trace_sand]
  simp_rw [imag_square]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,
    intervalIntegral.integral_comp_mul_left
      (fun u => trace (heat H (β-u) * R * heat H u * R)) hb.ne',
    mul_zero,mul_one,smul_eq_mul]
  push_cast
  field_simp

def z (H : Mat I) (β : ℝ) (J A : I → I → ℝ) (r : ℝ) :=
  (trace (exp ((-β) • phased H J A r))).re

def zp (H : Mat I) (β : ℝ) (J A : I → I → ℝ) (r : ℝ) :=
  (trace (exp ((-β) • phased H J A r) * ((-β) • phaseD J A r))).re

theorem z_d (H : Mat I) (β : ℝ) (J A : I → I → ℝ) (r : ℝ) :
    HasDerivAt (z H β J A) (zp H β J A r) r :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (trace_deriv ((phaseD_at H J A r).const_smul (-β)))

theorem z_zero (H : Mat I) (β : ℝ) (J A : I → I → ℝ) : z H β J A 0 = part H β := by
  rw [z,phase_zero,cx_heat,cx_trace,Complex.ofReal_re,part]

theorem velocity (J A : I → I → ℝ) (β : ℝ) : (-β) • phaseD J A 0 = imag β (flow J A) := by
  rw [phaseD_zero,← smul_assoc,Complex.real_smul,Complex.ofReal_neg,neg_mul_neg,imag]

theorem zp_zero (H : Mat I) (β : ℝ) (J A : I → I → ℝ) : zp H β J A 0 = 0 := by
  rw [zp,phase_zero,velocity,cx_heat,imag,mul_smul_comm,trace_smul,← map_mul,cx_trace,smul_eq_mul]
  simp


theorem z_second (H : Mat I) (J A : I → I → ℝ) (hb : 0 < β) :
    HasDerivAt (zp H β J A)
      (-β * (trace (heat H β * flow J (A*A)) +
        ∫ u in (0:ℝ)..β, trace (heat H (β-u) * flow J A * heat H u * flow J A))) 0 := by
  let X := fun r => (-β) • phased H J A r
  let D := fun r => (-β) • phaseD J A r
  have hd : HasDerivAt X (D 0) 0 := (phaseD_at H J A 0).const_smul (-β)
  have hdd : HasDerivAt D ((-β) • complexify (flow J (A*A))) 0 := (phaseDD J A).const_smul (-β)
  have ha := (exp_deriv hd).mul hdd
  have he := Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (ctr.hasFDerivAt.comp_hasDerivAt _ ha)
  refine he.congr_deriv ?_
  change (trace ((∫ u in (0:ℝ)..1, sand (X 0) (D 0) (X 0) u) * D 0 +
    exp (X 0) * ((-β) • complexify (flow J (A*A))))).re = _
  simp only [D,X,phase_zero,velocity,trace_add,integrated_square H _ hb,
    cx_heat,mul_smul_comm,trace_smul,← map_mul,cx_trace,Complex.add_re,Complex.ofReal_re,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_im]
  ring

theorem static_identity (H : Mat I) (J A : I → I → ℝ) (hb : 0 < β) (hp : 0 < part H β) :
    HasDerivAt (deriv (freePhase H J A β)) (static H β J A A) 0 := by
  have hz : z H β J A 0 ≠ 0 := by rw [z_zero]; exact hp.ne'
  have he : (fun r => -(zp H β J A r / z H β J A r) / β) =ᶠ[𝓝 0]
      deriv (freePhase H J A β) := by
    filter_upwards [(z_d H β J A 0).continuousAt.eventually_ne hz] with r hr
    exact (((z_d H β J A r).log hr).neg.div_const β).deriv.symm
  have hd := (((z_second H J A hb).div (z_d H β J A 0) hz).neg.div_const β)
  refine (hd.congr_of_eventuallyEq he.symm).congr_deriv ?_
  rw [zp_zero,z_zero,static,contact]
  simp only [paired,intervalIntegral.integral_div]
  field_simp
  ring

end DirtyBH.Optics
