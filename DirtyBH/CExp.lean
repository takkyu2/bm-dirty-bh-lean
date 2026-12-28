module

public import DirtyBH.Charged

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure

open scoped Matrix.Norms.Operator
open NormedSpace
variable {α : Type} [Fintype α] [DecidableEq α]

abbrev CMat (α : Type) := Matrix α α ℂ

theorem cexp_cont (A : CMat α) : Continuous (fun x : ℝ => exp (x • A)) := by
  exact exp_continuous.comp (show Continuous (fun x : ℝ => x • A) by fun_prop)

def sand (A B M : CMat α) (u : ℝ) := exp ((1-u) • A) * B * exp (u • M)

theorem sand_ct (A B M : CMat α) : Continuous (sand A B M) :=
  (((cexp_cont A).comp (continuous_const.sub continuous_id)).mul continuous_const).mul (cexp_cont M)

theorem sand_diff (A M : CMat α) (u : ℝ) :
    HasDerivAt (fun v : ℝ => exp ((1-v) • A) * exp (v • M)) (sand A (M-A) M u) u := by
  have hl := (hasDerivAt_exp_smul_const A (1-u)).scomp u ((hasDerivAt_id' u).const_sub 1)
  have hr := hasDerivAt_exp_smul_const' M u
  convert hl.mul hr using 1
  all_goals try rfl
  simp only [sand,Function.comp_apply,neg_one_smul,neg_mul,Matrix.mul_assoc,
    Matrix.sub_mul,Matrix.mul_sub,neg_add_eq_sub]
  rfl


theorem exp_delta (A M : CMat α) (c : ℝ) :
    c • (exp M - exp A) = ∫ u in (0:ℝ)..1, sand A (c • (M-A)) M u := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => sand_diff A M u) ((sand_ct _ _ _).intervalIntegrable 0 1)
  simp only [sub_self,sub_zero,zero_smul,one_smul,exp_zero,mul_one,one_mul] at he
  rw [← he,← intervalIntegral.integral_smul]
  simp [sand]

theorem exp_deriv {F : ℝ → CMat α} {x : ℝ} {B : CMat α} (h : HasDerivAt F B x) :
    HasDerivAt (fun r => exp (F r)) (∫ u in (0:ℝ)..1, sand (F x) B (F x) u) x := by
  let f := fun (p : CMat α × CMat α) => sand (F x) p.1 p.2
  have hc : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f sand
    exact (((cexp_cont (F x)).comp (continuous_const.sub continuous_snd)).mul
      continuous_fst.fst).mul (exp_continuous.comp (by fun_prop))
  have hi : Continuous fun p => ∫ u in (0:ℝ)..1, f p u :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc _ _
  have hf : Tendsto (fun r => F (x+r)) (𝓝[≠] 0) (𝓝 (F x)) := by
    apply h.continuousAt.tendsto.comp
    have hr : Tendsto (fun r : ℝ => r) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hr.const_add x
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have ht := (hi.tendsto (B,F x)).comp ((hasDerivAt_iff_tendsto_slope_zero.mp h).prodMk_nhds hf)
  exact ht.congr fun r => (exp_delta (F x) (F (x+r)) r⁻¹).symm

def ctr : CMat α →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (traceLinearMap α ℝ ℂ)

theorem ctr_sand (A B : CMat α) :
    ctr (∫ u in (0:ℝ)..1, sand A B A u) = trace (exp A * B) := by
  have he (u : ℝ) : ctr (sand A B A u) = trace (exp A * B) := by
    change trace (exp ((1-u) • A) * B * exp (u • A)) = _
    rw [trace_mul_cycle,← Matrix.exp_add_of_commute _ _
      (((Commute.refl A).smul_left _).smul_right _),← add_smul,
      show u + (1-u) = 1 by ring,one_smul]
  erw [← (ctr (α := α)).intervalIntegral_comp_comm ((sand_ct A B A).intervalIntegrable 0 1 (μ := volume))]
  change (∫ u in (0:ℝ)..1, ctr (sand A B A u)) = _
  simp_rw [he]
  simp


theorem trace_deriv {F : ℝ → CMat α} {x : ℝ} {B : CMat α} (h : HasDerivAt F B x) :
    HasDerivAt (fun r => trace (exp (F r))) (trace (exp (F x) * B)) x := by
  rw [← ctr_sand]
  exact ctr.hasFDerivAt.comp_hasDerivAt _ (exp_deriv h)

end DirtyBH.Optics
